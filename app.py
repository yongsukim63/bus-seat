"""버스 좌석 배치 서버: 웹페이지를 제공하고 회원과 좌석 데이터를 SQL DB에 저장한다."""
import gzip
import hashlib
import json
import os
import re
import secrets
import sys
import threading
import time
import urllib.request
from pathlib import Path
from urllib.parse import urlencode

from flask import Flask, abort, g, jsonify, redirect, request, send_from_directory, session as login_session
from sqlalchemy import (
    Boolean, ForeignKey, Integer, String, UniqueConstraint, create_engine, delete, func, inspect, select, text, update,
)
from sqlalchemy.exc import IntegrityError
from sqlalchemy.orm import DeclarativeBase, Mapped, Session, mapped_column
from werkzeug.security import check_password_hash, generate_password_hash

BASE_DIR = Path(__file__).resolve().parent
DATABASE_URL = os.environ.get("DATABASE_URL") or f"sqlite:///{(BASE_DIR / 'bus_seat.db').as_posix()}"

SEAT_COUNTS = (28, 31, 44, 45)  # 좌석 배치는 index.html의 BUS_TYPES와 맞춘다
DEFAULT_SEAT_COUNT = 31
MAX_PASSENGERS = 200
MAX_TITLE = 100
MAX_NAME = 50
MAX_NICKNAME = 20
MAX_STOP = 20   # 탑승지 이름 길이
MAX_STOPS = 20  # 산행별 탑승지 수
MIN_PASSWORD, MAX_PASSWORD = 8, 128
MAX_TABS = 20  # 한 브라우저에서 로그인을 따로 기억하는 탭 수
LOGIN_LIMIT, LOGIN_WINDOW = 5, 300  # 300초 안에 5번 틀리면 로그인을 막는다
ADMIN, LEADER, MEMBER = "admin", "leader", "member"  # 관리자, 산행대장, 일반회원
ROLES = (ADMIN, LEADER, MEMBER)

# 네이버 로그인. 네이버 개발자센터에서 발급·등록한 값이며, 모두 비어 있으면 이 기능을 쓰지 않는다
NAVER_CLIENT_ID = os.environ.get("NAVER_CLIENT_ID", "")
NAVER_CLIENT_SECRET = os.environ.get("NAVER_CLIENT_SECRET", "")
NAVER_CALLBACK_URL = os.environ.get("NAVER_CALLBACK_URL", "")  # 예: https://주소/naver/callback
NAVER_ENABLED = bool(NAVER_CLIENT_ID and NAVER_CLIENT_SECRET and NAVER_CALLBACK_URL)
if not NAVER_ENABLED and (NAVER_CLIENT_ID or NAVER_CLIENT_SECRET or NAVER_CALLBACK_URL):
    raise RuntimeError("NAVER_CLIENT_ID, NAVER_CLIENT_SECRET, NAVER_CALLBACK_URL을 모두 지정하세요.")
NAVER_ONLY_SIGNUP = os.environ.get("NAVER_ONLY_SIGNUP") == "1"  # 네이버로만 가입할 수 있게 한다. 로그인은 그대로다
if NAVER_ONLY_SIGNUP and not NAVER_ENABLED:
    raise RuntimeError("NAVER_ONLY_SIGNUP=1을 쓰려면 네이버 로그인을 먼저 설정하세요.")
NAVER_WINDOW = 600  # 네이버 로그인과 이어지는 가입·연결을 마쳐야 하는 시간(초)
NO_PASSWORD = "naver:"  # 네이버로만 로그인하는 회원의 password_hash 앞부분. 어떤 비밀번호와도 맞지 않는다


class Base(DeclarativeBase):
    pass


class Member(Base):
    __tablename__ = "members"
    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    nickname: Mapped[str] = mapped_column(String(MAX_NICKNAME), unique=True)
    password_hash: Mapped[str] = mapped_column(String(255))  # 관리자가 비밀번호를 삭제하면 빈 문자열
    phone: Mapped[str] = mapped_column(String(11))  # 숫자만 저장
    role: Mapped[str] = mapped_column(String(10), default=MEMBER)
    naver_id: Mapped[str | None] = mapped_column(String(100), unique=True)  # 네이버가 주는 식별값(아이디가 아님)


class Trip(Base):
    __tablename__ = "trips"
    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    title: Mapped[str] = mapped_column(String(MAX_TITLE), unique=True)
    leader: Mapped[str] = mapped_column(String(MAX_NAME))
    seat_count: Mapped[int] = mapped_column(Integer, default=DEFAULT_SEAT_COUNT)
    stops: Mapped[str | None] = mapped_column(String(500))  # 탑승지 목록, 쉼표로 구분

    @property
    def stop_list(self):
        return self.stops.split(",") if self.stops else []


class Passenger(Base):
    __tablename__ = "passengers"
    __table_args__ = (
        UniqueConstraint("trip_id", "position"),
        UniqueConstraint("trip_id", "seat_num"),
    )
    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    trip_id: Mapped[int] = mapped_column(ForeignKey("trips.id"))
    position: Mapped[int] = mapped_column(Integer)
    name: Mapped[str] = mapped_column(String(MAX_NAME))
    seat_num: Mapped[int | None] = mapped_column(Integer)
    confirmed: Mapped[bool] = mapped_column(Boolean, default=False)


engine = create_engine(DATABASE_URL, pool_pre_ping=True)
Base.metadata.create_all(engine)


def add_missing_columns():
    """이전 버전의 DB에 없는 열을 추가한다. 기존 산행은 31인승, 탑승지 목록 없음이 된다."""
    columns = {
        "seat_count": f"INTEGER NOT NULL DEFAULT {DEFAULT_SEAT_COUNT}",
        "stops": "VARCHAR(500)",
    }
    existing = {c["name"] for c in inspect(engine).get_columns("trips")}
    member_columns = {c["name"] for c in inspect(engine).get_columns("members")}
    with engine.begin() as conn:
        if "naver_id" not in member_columns:
            conn.execute(text("ALTER TABLE members ADD COLUMN naver_id VARCHAR(100)"))
            conn.execute(text("CREATE UNIQUE INDEX uq_members_naver_id ON members (naver_id)"))
        for name, definition in columns.items():
            if name not in existing:
                conn.execute(text(f"ALTER TABLE trips ADD COLUMN {name} {definition}"))


add_missing_columns()


def nickname_of(name):
    """탑승자 이름 '닉네임/탑승지'에서 닉네임"""
    return name.split("/")[0].strip()


def has_stop(name):
    return bool(name.partition("/")[2].strip())


def put_leaders_first():
    """명단에 있는 산행대장은 항상 1번이다. 이전 버전에서 만든 산행의 명단을 여기에 맞춘다."""
    with Session(engine) as session, session.begin():
        for trip in session.scalars(select(Trip)).all():
            rows = [
                {"name": p.name, "seat_num": p.seat_num, "confirmed": p.confirmed}
                for p in session.scalars(
                    select(Passenger).where(Passenger.trip_id == trip.id).order_by(Passenger.position))
            ]
            leader = nickname_of(trip.leader)
            index = next((i for i, r in enumerate(rows) if nickname_of(r["name"]) == leader), None)
            if not index:  # 명단에 없거나 이미 1번
                continue
            first = rows.pop(index)
            session.execute(delete(Passenger).where(Passenger.trip_id == trip.id))
            session.add_all(
                Passenger(trip_id=trip.id, position=i, **r) for i, r in enumerate([first, *rows]))


put_leaders_first()


def load_secret_key():
    """로그인 쿠키 서명 키. 환경 변수가 없으면 파일에 만들어 두고 재사용한다."""
    if key := os.environ.get("SECRET_KEY"):
        return key
    path = BASE_DIR / ".secret_key"
    try:
        with open(path, "x", encoding="ascii") as f:
            f.write(secrets.token_hex(32))
    except FileExistsError:
        pass
    key = path.read_text(encoding="ascii").strip()
    if not key:
        raise RuntimeError(f"{path} 파일이 비어 있습니다. 파일을 지우고 다시 실행하세요.")
    return key


app = Flask(__name__, static_folder=None)
app.config.update(
    SECRET_KEY=load_secret_key(),
    MAX_CONTENT_LENGTH=256 * 1024,
    SESSION_COOKIE_SAMESITE="Lax",
)
PUBLIC_ENDPOINTS = {"index", "logo", "signup", "login", "set_password", "logout", "get_me",
                    "naver_status", "naver_start", "naver_callback"}


def session_check(member):
    """로그인 쿠키가 이 회원의 것인지 확인하는 값.

    SQLite는 삭제된 회원의 id를 새 회원에게 다시 줄 수 있어서 id만으로는 구분할 수 없다."""
    return hashlib.sha256(member.password_hash.encode()).hexdigest()[:16]


# 로그인 쿠키는 브라우저의 모든 탭이 함께 쓴다. 한 탭에서 다른 회원으로 로그인해도 다른 탭의 로그인이
# 바뀌지 않도록, 탭마다(X-Tab 헤더) 누구로 로그인했는지 쿠키의 "tabs"에 따로 기록한다.
# member_id와 check는 마지막 로그인이며, 새로 연 탭은 이 로그인을 이어받는다(get_me).
def tab_id():
    tab = request.headers.get("X-Tab", "")
    return tab if re.fullmatch(r"[0-9a-f]{16}", tab) else None


def remember_tab(login, tab=None):
    """이 탭의 로그인 [회원 id, check]을 기록한다. None이면 로그아웃한 탭이다."""
    if tab := tab or tab_id():
        tabs = {k: v for k, v in login_session.get("tabs", {}).items() if k != tab}
        tabs[tab] = login
        login_session["tabs"] = dict(list(tabs.items())[-MAX_TABS:])


def last_login():
    if "member_id" in login_session:
        return [login_session["member_id"], login_session.get("check")]
    return None


def start_login(member, tab=None):
    login_session["member_id"] = member.id
    login_session["check"] = session_check(member)
    remember_tab(last_login(), tab)


def end_login():
    """이 탭만 로그아웃한다. 다른 탭에서 다른 회원으로 한 로그인은 그대로 둔다."""
    tab, last = tab_id(), last_login()
    mine = login_session.get("tabs", {}).get(tab) if tab else last
    if last and (mine is None or mine[0] == last[0]):
        login_session.pop("member_id")
        login_session.pop("check", None)
    remember_tab(None)


@app.before_request
def load_member():
    g.member = None
    tab, tabs = tab_id(), login_session.get("tabs", {})
    if tab in tabs:
        login = tabs[tab]
    elif tab and request.endpoint != "get_me":
        login = None  # 화면을 다시 불러와 누구로 로그인했는지부터 맞춘다
    else:
        login = last_login()
    if login:
        with Session(engine) as session:
            member = session.get(Member, login[0])
        # X-Member: 화면에 표시된 회원. 실제 로그인과 다르면 다른 회원의 권한으로 처리하지 않는다
        shown = request.headers.get("X-Member")
        if member and login[1] == session_check(member) and shown in (None, str(member.id)):
            g.member = member
            if tab and tab not in tabs:
                remember_tab(login)
    if g.member is None and request.endpoint and request.endpoint not in PUBLIC_ENDPOINTS:
        abort(401)


def text_field(value, limit):
    if not isinstance(value, str) or not value.strip() or len(value.strip()) > limit:
        abort(400)
    return value.strip()


def stops_field(value):
    """탑승지 목록을 검사해 DB에 저장할 문자열로 바꾼다."""
    if not isinstance(value, list) or len(value) > MAX_STOPS:
        abort(400)
    stops = [text_field(stop, MAX_STOP) for stop in value]
    if len(set(stops)) != len(stops) or any("/" in s or "," in s for s in stops):
        abort(400)
    return ",".join(stops) or None


def trip_title():
    return text_field(request.args.get("trip"), MAX_TITLE)


def json_object():
    data = request.get_json()
    if not isinstance(data, dict):
        abort(400)
    return data


def find_trip(session, title, lock=False):
    query = select(Trip).where(Trip.title == title)
    return session.scalar(query.with_for_update() if lock else query)


def can_manage(trip):
    """탑승자 추가·삭제와 산행 취소 권한: 관리자 또는 그 산행의 산행대장"""
    return g.member.role == ADMIN or (g.member.role == LEADER and g.member.nickname == trip.leader)


def meta_json(session, trip):
    if trip is None:
        return jsonify(None)
    # 같은 닉네임으로 가입만 한 일반회원의 번호가 대장 번호로 나가지 않도록 등급도 확인한다
    leader_phone = session.scalar(
        select(Member.phone).where(Member.nickname == trip.leader, Member.role.in_((ADMIN, LEADER)))
    )
    return jsonify({"leader": trip.leader, "leaderPhone": leader_phone, "trip": trip.title, "seatCount": trip.seat_count, "stops": trip.stop_list,
                    "canManage": can_manage(trip)})


page_cache = {}  # index.html의 수정 시각 -> 압축한 내용. 파일을 고치면 새로 만든다


@app.get("/")
def index():
    """느린 연결에서도 빨리 열리도록 압축해 보낸다. 바뀌지 않았으면 다시 보내지 않는다(304)."""
    if not request.accept_encodings["gzip"]:
        response = send_from_directory(BASE_DIR, "index.html")
    else:
        path = BASE_DIR / "index.html"
        modified = path.stat().st_mtime_ns
        body = page_cache.get(modified)
        if body is None:
            body = gzip.compress(path.read_bytes(), mtime=0)
            page_cache.clear()
            page_cache[modified] = body
        response = app.response_class(body, mimetype="text/html")
        response.headers["Content-Encoding"] = "gzip"
        response.headers["Cache-Control"] = "no-cache"
        response.add_etag()
        response.make_conditional(request)
    response.vary.add("Accept-Encoding")
    return response


@app.get("/logo.jpg")
def logo():
    return send_from_directory(BASE_DIR, "logo.jpg", max_age=7 * 24 * 3600)


def member_json(member):
    return {"id": member.id, "nickname": member.nickname, "phone": member.phone, "role": member.role,
            "naver": member.naver_id is not None, "hasPassword": has_password(member)}


def has_password(member):
    return bool(member.password_hash) and not member.password_hash.startswith(NO_PASSWORD)


def no_password():
    """비밀번호 없이 네이버로만 로그인하는 회원의 password_hash.

    빈 문자열로 두면 전화번호를 아는 사람이 비밀번호를 정할 수 있으므로(set_password) 임의의 값을 넣는다."""
    return NO_PASSWORD + secrets.token_hex(16)


def password_field(value):
    if not isinstance(value, str) or not MIN_PASSWORD <= len(value) <= MAX_PASSWORD:
        abort(400)
    return value


def phone_field(value):
    """휴대전화 번호를 검사해 숫자만 남긴다."""
    if not isinstance(value, str):
        abort(400)
    phone = re.sub(r"[\s-]", "", value)
    if not re.fullmatch(r"01[0-9]{8,9}", phone):
        abort(400)
    return phone


@app.get("/api/me")
def get_me():
    return jsonify(member_json(g.member) if g.member else None)


@app.post("/api/signup")
def signup():
    """누구나 가입할 수 있고, 등급은 항상 일반회원으로 시작한다.

    네이버로 로그인한 뒤 가입하면(naver) 비밀번호를 정하지 않는다."""
    data = json_object()
    nickname = text_field(data.get("nickname"), MAX_NICKNAME)
    if "/" in nickname:  # '/'는 닉네임/탑승지 구분자
        abort(400)
    phone = phone_field(data.get("phone"))
    if data.get("naver") is True:
        naver_id, password_hash = pending_naver()["id"], no_password()
    elif NAVER_ONLY_SIGNUP:
        abort(403)
    else:
        naver_id, password_hash = None, generate_password_hash(password_field(data.get("password")))
    member = Member(
        nickname=nickname, phone=phone, role=MEMBER, password_hash=password_hash, naver_id=naver_id,
    )
    with Session(engine) as session:
        session.add(member)
        try:
            session.commit()
        except IntegrityError:  # 이미 있는 닉네임
            abort(409)
        if naver_id:
            login_session.pop("naver_new", None)
        start_login(member)
        return jsonify(member_json(member)), 201


login_attempts = {}  # 회원 id(없는 회원은 닉네임) -> 최근 시도 시각들. 서버를 다시 시작하면 초기화된다
login_lock = threading.Lock()


def limit_login(key):
    """비밀번호를 확인하기 전에 시도를 기록해, 동시에 여러 번 보내도 제한을 넘을 수 없게 한다."""
    now = time.monotonic()
    with login_lock:
        for k in [k for k, times in login_attempts.items() if now - times[-1] >= LOGIN_WINDOW]:
            del login_attempts[k]
        times = [t for t in login_attempts.get(key, []) if now - t < LOGIN_WINDOW]
        if len(times) >= LOGIN_LIMIT:
            abort(429)
        login_attempts[key] = [*times, now]


@app.post("/api/login")
def login():
    data = json_object()
    nickname, password = data.get("nickname"), data.get("password")
    if not isinstance(nickname, str) or not isinstance(password, str) or len(password) > MAX_PASSWORD:
        abort(400)
    nickname = nickname.strip()
    if len(nickname) > MAX_NICKNAME:
        abort(401)
    with Session(engine) as session:
        member = session.scalar(select(Member).where(Member.nickname == nickname))
    if member and not member.password_hash:  # 비밀번호가 삭제됨: 새로 설정해야 한다 (set_password)
        abort(409)
    key = member.id if member else nickname
    limit_login(key)
    if member is None or not check_password_hash(member.password_hash, password):
        abort(401)
    with login_lock:
        login_attempts.pop(key, None)
    start_login(member)
    return jsonify(member_json(member))


@app.post("/api/password")
def set_password():
    """관리자가 비밀번호를 삭제한 회원이 새 비밀번호를 정하고 로그인한다.

    닉네임만 아는 다른 사람이 계정을 가로채지 못하도록 가입한 전화번호를 확인한다."""
    data = json_object()
    nickname = text_field(data.get("nickname"), MAX_NICKNAME)
    phone = phone_field(data.get("phone"))
    password_hash = generate_password_hash(password_field(data.get("password")))
    with Session(engine) as session:
        member = session.scalar(select(Member).where(Member.nickname == nickname).with_for_update())
        if member is None or member.password_hash:
            abort(409)
        limit_login(member.id)
        if phone != member.phone:
            abort(403)
        # 동시에 두 번 설정해도 한 번만 성공한다
        changed = session.execute(
            update(Member).where(Member.id == member.id, Member.password_hash == "")
            .values(password_hash=password_hash)).rowcount
        if not changed:
            abort(409)
        session.commit()
        with login_lock:
            login_attempts.pop(member.id, None)
        start_login(member)
        return jsonify(member_json(member))


# 네이버 로그인 순서: naver_start -> 네이버 화면 -> naver_callback.
# 연결된 회원이 있으면 바로 로그인한다. 없으면 네이버 식별값을 쿠키의 "naver_new"에 잠시 두고,
# 화면에서 새로 가입하거나(signup) 로그인한 회원에 연결한다(naver_link).
def pending_naver():
    new = login_session.get("naver_new")
    if not new or time.time() - new["at"] > NAVER_WINDOW:
        abort(410)
    return new


@app.get("/api/naver")
def naver_status():
    """네이버 로그인을 쓸 수 있는지와, 가입이나 연결을 기다리는 네이버 별명"""
    new = login_session.get("naver_new")
    waiting = new and time.time() - new["at"] <= NAVER_WINDOW
    return jsonify({"enabled": NAVER_ENABLED, "onlySignup": NAVER_ONLY_SIGNUP,
                    "nickname": new["nickname"] if waiting else None})


@app.post("/api/naver/start")
def naver_start():
    """네이버 로그인 화면의 주소를 만든다. 네이버에서 돌아왔을 때 이어 갈 탭과 산행을 기억한다."""
    if not NAVER_ENABLED:
        abort(404)
    trip = json_object().get("trip")
    if trip is not None:
        trip = text_field(trip, MAX_TITLE)
    state = secrets.token_urlsafe(24)
    login_session.pop("naver_new", None)
    login_session["naver"] = {"state": state, "tab": tab_id(), "trip": trip, "at": time.time(),
                              "member": g.member.id if g.member else None}
    return jsonify({"url": "https://nid.naver.com/oauth2.0/authorize?" + urlencode({
        "response_type": "code", "client_id": NAVER_CLIENT_ID,
        "redirect_uri": NAVER_CALLBACK_URL, "state": state})})


def naver_json(naver_request):
    with urllib.request.urlopen(naver_request, timeout=10) as response:
        return json.load(response)


def naver_profile(code, state):
    """네이버가 준 일회용 code로 회원의 식별값과 별명을 받는다. 접근 토큰은 저장하지 않는다."""
    token = naver_json(urllib.request.Request("https://nid.naver.com/oauth2.0/token", data=urlencode({
        "grant_type": "authorization_code", "client_id": NAVER_CLIENT_ID,
        "client_secret": NAVER_CLIENT_SECRET, "code": code, "state": state}).encode()))
    if "access_token" not in token:  # 실패해도 200으로 응답할 수 있다
        raise ValueError(f"토큰 발급 실패: {token.get('error')}")
    profile = naver_json(urllib.request.Request(
        "https://openapi.naver.com/v1/nid/me", headers={"Authorization": f"Bearer {token['access_token']}"}))
    if profile.get("resultcode") != "00":
        raise ValueError(f"프로필 조회 실패: {profile.get('resultcode')}")
    naver_id, nickname = profile["response"]["id"], profile["response"].get("nickname") or ""
    if not isinstance(naver_id, str) or not 0 < len(naver_id) <= 100:
        raise ValueError("식별값이 올바르지 않음")
    return naver_id, nickname.replace("/", "").strip()[:MAX_NICKNAME]


@app.get("/naver/callback")
def naver_callback():
    started = login_session.pop("naver", None)

    def back(result=None):
        params = {"trip": started and started["trip"], "naver": result}
        query = urlencode({k: v for k, v in params.items() if v})
        return redirect("/?" + query if query else "/")

    # state가 다르면 이 브라우저에서 시작한 로그인이 아니다
    if (not NAVER_ENABLED or not started or time.time() - started["at"] > NAVER_WINDOW
            or not secrets.compare_digest(request.args.get("state", "").encode(), started["state"].encode())):
        return back("expired")
    code = request.args.get("code")
    if not code:  # 네이버 화면에서 취소하거나 동의하지 않음
        return back("cancel")
    try:
        naver_id, nickname = naver_profile(code, started["state"])
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
        app.logger.warning("네이버 로그인 실패: %s", e)
        return back("error")
    with Session(engine) as session:
        member = session.scalar(select(Member).where(Member.naver_id == naver_id))
        if member is None:
            login_session["naver_new"] = {"id": naver_id, "nickname": nickname, "at": time.time()}
            return back("new")
        if started["member"] is not None:  # 로그인한 회원이 연결하려 했는데 이미 연결된 네이버 계정
            return back(None if started["member"] == member.id else "used")
        if not member.password_hash:  # 비밀번호가 삭제된 회원: 전화번호로 새로 정할 필요가 없어졌다
            member.password_hash = no_password()
            session.commit()
        start_login(member, started["tab"])
    return back()


@app.post("/api/naver/link")
def naver_link():
    """로그인한 회원에 방금 로그인한 네이버 계정을 연결한다."""
    naver_id = pending_naver()["id"]
    with Session(engine) as session:
        try:
            changed = session.execute(
                update(Member).where(Member.id == g.member.id, Member.naver_id.is_(None))
                .values(naver_id=naver_id)).rowcount
            session.commit()
        except IntegrityError:  # 다른 회원에 연결된 네이버 계정
            abort(409)
    if not changed:
        abort(409)
    login_session.pop("naver_new", None)
    return "", 204


@app.delete("/api/naver/link")
def naver_unlink():
    """네이버 연결을 끊는다. 비밀번호가 없으면 로그인할 방법이 없어지므로 끊을 수 없다."""
    if not has_password(g.member):
        abort(409)
    with Session(engine) as session, session.begin():
        session.execute(update(Member).where(Member.id == g.member.id).values(naver_id=None))
    return "", 204


@app.post("/api/logout")
def logout():
    end_login()
    return "", 204


@app.get("/api/members")
def get_members():
    if g.member.role != ADMIN:
        abort(403)
    with Session(engine) as session:
        members = session.scalars(select(Member).order_by(Member.nickname))
        return jsonify([{"id": m.id, "nickname": m.nickname, "role": m.role,
                         "hasPassword": bool(m.password_hash)} for m in members])


@app.put("/api/members/<int:member_id>/role")
def put_role(member_id):
    # 관리자가 한 명도 남지 않는 일을 막기 위해 자기 등급은 바꿀 수 없다
    if g.member.role != ADMIN or member_id == g.member.id:
        abort(403)
    role = json_object().get("role")
    if role not in ROLES:
        abort(400)
    with Session(engine) as session, session.begin():
        member = session.get(Member, member_id)
        if member is None:
            abort(404)
        if role == ADMIN and not member.password_hash:  # 비밀번호 없는 관리자를 만들지 않는다
            abort(409)
        member.role = role
    return "", 204


@app.delete("/api/members/<int:member_id>/password")
def delete_password(member_id):
    """회원의 비밀번호를 지운다. 로그인이 모두 풀리고, 다음 로그인 때 새로 정한다."""
    if g.member.role != ADMIN:
        abort(403)
    with Session(engine) as session, session.begin():
        member = session.get(Member, member_id, with_for_update=True)
        if member is None:
            abort(404)
        if member.role == ADMIN:  # 관리자 권한을 빼앗기지 않도록 관리자의 비밀번호는 지울 수 없다
            abort(403)
        member.password_hash = ""
    with login_lock:
        login_attempts.pop(member_id, None)
    return "", 204


def remove_from_trip(session, trip, nickname):
    """산행 명단에서 이 닉네임을 지우고 좌석을 취소한다. 명단에 없었으면 False. seat_lock을 잡고 호출한다."""
    rows = trip_passengers(session, trip)
    kept = [p for p in rows if nickname_of(p.name) != nickname]
    if len(kept) == len(rows):
        return False
    for p in rows:
        if p not in kept:
            session.delete(p)
    session.flush()
    for i, p in enumerate(kept):  # 순번이 겹치지 않도록 앞에서부터 당긴다
        p.position = i
        session.flush()
    return True


def remove_member(session, member):
    """회원 계정을 지우고 모든 산행에서 좌석을 취소한다(명단에서도 삭제). seat_lock을 잡고 호출한다.

    만든 산행은 다른 탑승자가 있으므로 그대로 둔다."""
    for trip in session.scalars(select(Trip).order_by(Trip.id).with_for_update()).all():
        remove_from_trip(session, trip, member.nickname)
    session.delete(member)


@app.delete("/api/me")
def withdraw():
    """회원 탈퇴. 본인 확인을 위해 비밀번호를 다시 받는다(네이버로만 로그인하는 회원 제외). 되돌릴 수 없다."""
    password = json_object().get("password")
    if has_password(g.member):
        if not isinstance(password, str) or len(password) > MAX_PASSWORD:
            abort(400)
        limit_login(g.member.id)
        if not check_password_hash(g.member.password_hash, password):
            abort(403)
        with login_lock:
            login_attempts.pop(g.member.id, None)
    with seat_lock, Session(engine) as session, session.begin():
        member = session.get(Member, g.member.id)
        if member is None:
            abort(401)
        # 관리자가 한 명도 남지 않는 일을 막는다
        if member.role == ADMIN and session.scalar(
                select(func.count(Member.id)).where(Member.role == ADMIN)) == 1:
            abort(409)
        remove_member(session, member)
    end_login()
    return "", 204


@app.delete("/api/members/<int:member_id>")
def delete_member(member_id):
    """관리자가 회원을 삭제한다. 탈퇴와 똑같이 처리하며 되돌릴 수 없다."""
    # 관리자가 한 명도 남지 않는 일을 막기 위해 자기 계정은 삭제할 수 없다
    if g.member.role != ADMIN or member_id == g.member.id:
        abort(403)
    with seat_lock, Session(engine) as session, session.begin():
        member = session.get(Member, member_id)
        if member is None:
            abort(404)
        remove_member(session, member)
    return "", 204


@app.get("/api/trips")
def get_trips():
    """관리할 수 있는 산행 목록. 관리자는 전체, 산행대장은 자기 산행만."""
    if g.member.role not in (ADMIN, LEADER):
        abort(403)
    query = (select(Trip, func.count(Passenger.id))
             .outerjoin(Passenger, Passenger.trip_id == Trip.id)
             .group_by(Trip.id).order_by(Trip.id.desc()))
    if g.member.role == LEADER:
        query = query.where(Trip.leader == g.member.nickname)
    with Session(engine) as session:
        rows = session.execute(query).all()
        return jsonify([{"trip": t.title, "leader": t.leader, "seatCount": t.seat_count, "passengers": n}
                        for t, n in rows])


@app.get("/api/open-trips")
def get_open_trips():
    """입장할 산행을 고르는 목록. 로그인한 회원이면 모든 산행을 볼 수 있다."""
    with Session(engine) as session:
        rows = session.execute(
            select(Trip, func.count(Passenger.seat_num))
            .outerjoin(Passenger, Passenger.trip_id == Trip.id)
            .group_by(Trip.id).order_by(Trip.id.desc())
        ).all()
        return jsonify([{"trip": t.title, "leader": t.leader, "seatCount": t.seat_count, "seated": n}
                        for t, n in rows])


@app.delete("/api/trips")
def delete_trip():
    """산행과 탑승자 명단을 지운다. 되돌릴 수 없다. 관리자와 그 산행의 산행대장만 할 수 있다."""
    if g.member.role not in (ADMIN, LEADER):
        abort(403)
    title = trip_title()
    with seat_lock, Session(engine) as session, session.begin():
        trip = find_trip(session, title, lock=True)
        if trip is None:
            abort(404)
        if not can_manage(trip):
            abort(403)
        session.execute(delete(Passenger).where(Passenger.trip_id == trip.id))
        session.delete(trip)
    return "", 204


@app.get("/api/meta")
def get_meta():
    with Session(engine) as session:
        return meta_json(session, find_trip(session, trip_title()))


@app.put("/api/meta")
def create_meta():
    """산행을 새로 만든다. 만든 사람이 산행대장이 된다.

    산행대장도 탑승지와 좌석을 정해야(put_my_seat) 탑승자로 등록된다. 이미 있으면 바꾸지 않고 기존 정보를 돌려준다."""
    if g.member.role not in (ADMIN, LEADER):
        abort(403)
    title = trip_title()
    data = json_object()
    seat_count = data.get("seatCount", DEFAULT_SEAT_COUNT)
    stops = stops_field(data.get("stops", []))
    if type(seat_count) is not int or seat_count not in SEAT_COUNTS:
        abort(400)
    with Session(engine) as session:
        trip = find_trip(session, title)
        if trip is None:
            trip = Trip(title=title, leader=g.member.nickname, seat_count=seat_count,
                        stops=stops)
            session.add(trip)
            try:
                session.commit()
            except IntegrityError:  # 다른 사람이 동시에 같은 산행을 만든 경우
                session.rollback()
                trip = find_trip(session, title)
        return meta_json(session, trip)


seat_lock = threading.Lock()  # 명단 확인과 저장 사이에 다른 요청이 끼어들지 못하게 한다


def seats_rev(rows):
    """명단의 현재 상태를 나타내는 값. 오래된 화면에서 온 저장을 가려내는 데 쓴다."""
    state = [[p.name, p.seat_num, p.confirmed] for p in rows]
    return hashlib.sha256(json.dumps(state).encode()).hexdigest()[:16]


def trip_passengers(session, trip):
    return session.scalars(
        select(Passenger).where(Passenger.trip_id == trip.id).order_by(Passenger.position)
    ).all()


@app.put("/api/stops")
def put_stops():
    """탑승지 목록과 순서를 바꾼다. 이미 정해진 탑승자의 탑승지는 그대로 둔다."""
    title = trip_title()
    stops = stops_field(json_object().get("stops"))
    with seat_lock, Session(engine) as session, session.begin():
        trip = find_trip(session, title, lock=True)
        if trip is None:
            abort(404)
        if not can_manage(trip):
            abort(403)
        trip.stops = stops
    return "", 204


@app.put("/api/my-stop")
def put_my_stop():
    """명단에 있는 회원 본인의 탑승지를 목록에 있는 다른 탑승지로 바꾼다."""
    title = trip_title()
    stop = json_object().get("stop")
    with seat_lock, Session(engine) as session, session.begin():
        trip = find_trip(session, title, lock=True)
        if trip is None:
            abort(404)
        if stop not in trip.stop_list:
            abort(400)
        mine = next((p for p in trip_passengers(session, trip)
                     if nickname_of(p.name) == g.member.nickname), None)
        if mine is None:
            abort(409)
        mine.name = f"{g.member.nickname}/{stop}"
    return "", 204


@app.get("/api/seats")
def get_seats():
    with Session(engine) as session:
        trip = find_trip(session, trip_title())
        if trip is None:
            return jsonify(None)
        rows = trip_passengers(session, trip)
        names = [{"name": p.name, "seatNum": p.seat_num, "confirmed": p.confirmed} for p in rows]
        nicknames = [nickname_of(p.name) for p in rows]
        if can_manage(trip):
            # 탑승자의 전화번호는 이 산행의 산행대장과 관리자에게만 보낸다. 회원이 아니면 None
            phones = dict(session.execute(
                select(Member.nickname, Member.phone).where(Member.nickname.in_(nicknames))
            ).all())
            for item, nickname in zip(names, nicknames):
                item["phone"] = phones.get(nickname)
        return jsonify({
            "names": names,
            "rev": seats_rev(rows),
            "stops": trip.stop_list,
            "seatMap": {str(p.seat_num): i for i, p in enumerate(rows) if p.seat_num is not None},
        })


@app.put("/api/seats")
def put_seats():
    """탑승자 명단 전체를 교체한다. 좌석표(seatMap)는 명단에서 계산하므로 저장하지 않는다."""
    title = trip_title()
    data = json_object()
    names = data.get("names")
    if not isinstance(names, list) or len(names) > MAX_PASSENGERS:
        abort(400)
    passengers, used = [], set()
    for i, item in enumerate(names):
        if not isinstance(item, dict):
            abort(400)
        seat = item.get("seatNum")
        if seat is not None:
            if type(seat) is not int or seat < 1 or seat in used:
                abort(400)
            used.add(seat)
        passengers.append({
            "position": i,
            "name": text_field(item.get("name"), MAX_NAME),
            "seat_num": seat,
            "confirmed": item.get("confirmed") is True,
        })
    with seat_lock, Session(engine) as session, session.begin():
        trip = find_trip(session, title, lock=True)
        if trip is None:
            abort(404)
        if used and max(used) > trip.seat_count:
            abort(400)
        rows = trip_passengers(session, trip)
        if data.get("rev") != seats_rev(rows):  # 화면을 연 뒤 다른 사람이 명단을 바꿈
            abort(409)
        if trip.stops:
            # 탑승지를 정해야 좌석을 지정할 수 있다. 이전에 지정된 좌석은 그대로 둔다
            kept = {(p.name, p.seat_num) for p in rows}
            if any(p["seat_num"] and not has_stop(p["name"]) and (p["name"], p["seat_num"]) not in kept
                   for p in passengers):
                abort(400)
        # 산행대장이 명단에 있으면 항상 1번이다
        if any(nickname_of(p["name"]) == nickname_of(trip.leader) for p in passengers[1:]):
            abort(409)
        if not can_manage(trip):
            # 탑승자 명단은 바꿀 수 없고 좌석만 지정할 수 있다
            if [p["name"] for p in passengers] != [p.name for p in rows]:
                abort(409)
        session.execute(delete(Passenger).where(Passenger.trip_id == trip.id))
        saved = [Passenger(trip_id=trip.id, **p) for p in passengers]
        rev = seats_rev(saved)
        session.add_all(saved)
    return "", 204, {"X-Seats-Rev": rev}


@app.put("/api/my-seat")
def put_my_seat():
    """로그인한 회원 본인의 좌석을 지정하거나 바꾼다. 명단에 없으면 맨 뒤에 추가한다.

    명단에 추가하려면 탑승지가 꼭 있어야 한다. 산행대장은 맨 앞(1번)에 추가한다.

    탑승지 목록이 있는 산행이면 stop은 목록 중 하나여야 하고, 이미 명단에 있으면 탑승지도 바꾼다.
    """
    title = trip_title()
    data = json_object()
    seat, stop = data.get("seatNum"), data.get("stop", "")
    if type(seat) is not int or not isinstance(stop, str):
        abort(400)
    stop = stop.strip()
    if "/" in stop or len(stop) > MAX_STOP:
        abort(400)
    with seat_lock, Session(engine) as session:
        if session.get(Member, g.member.id) is None:  # 요청을 처리하는 사이에 탈퇴함
            abort(401)
        trip = find_trip(session, title, lock=True)
        if trip is None:
            abort(404)
        if not 1 <= seat <= trip.seat_count:
            abort(400)
        if trip.stops and stop not in trip.stop_list:
            abort(400)
        rows = trip_passengers(session, trip)
        mine = next((p for p in rows if nickname_of(p.name) == g.member.nickname), None)
        if any(p.seat_num == seat and p is not mine for p in rows):
            abort(409)
        if mine is None:
            if len(rows) >= MAX_PASSENGERS:
                abort(409)
            if not stop:
                abort(400)
            position = len(rows)
            if g.member.nickname == nickname_of(trip.leader):
                position = 0
                for p in reversed(rows):  # 순번이 겹치지 않도록 뒤에서부터 한 칸씩 민다
                    p.position += 1
                    session.flush()
            mine = Passenger(trip_id=trip.id, position=position, name=f"{g.member.nickname}/{stop}")
            session.add(mine)
        elif trip.stops:
            mine.name = f"{g.member.nickname}/{stop}"
        mine.seat_num, mine.confirmed = seat, True
        session.commit()
    return "", 204


@app.delete("/api/my-seat")
def cancel_my_seat():
    """로그인한 회원 본인의 산행 참석을 취소한다. 좌석이 비고 명단에서도 빠진다."""
    title = trip_title()
    with seat_lock, Session(engine) as session, session.begin():
        trip = find_trip(session, title, lock=True)
        if trip is None or not remove_from_trip(session, trip, g.member.nickname):
            abort(404)
    return "", 204


def set_admin(nickname):
    with Session(engine) as session, session.begin():
        member = session.scalar(select(Member).where(Member.nickname == nickname))
        if member is None:
            sys.exit(f"'{nickname}' 회원이 없습니다. 웹에서 먼저 가입하세요.")
        if not member.password_hash:
            sys.exit(f"'{nickname}' 회원은 비밀번호가 없습니다. 웹에서 먼저 비밀번호를 설정하세요.")
        member.role = ADMIN
    print(f"'{nickname}' 회원을 관리자로 지정했습니다.")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        if len(sys.argv) != 3 or sys.argv[1] != "set-admin":
            sys.exit("사용법: python app.py [set-admin 닉네임]")
        set_admin(sys.argv[2])
        sys.exit()

    from waitress import serve

    host = os.environ.get("HOST", "127.0.0.1")
    port = int(os.environ.get("PORT", "8000"))
    print(f"http://{host}:{port} 에서 실행 중 (종료: Ctrl+C)", flush=True)
    serve(app, host=host, port=port)
