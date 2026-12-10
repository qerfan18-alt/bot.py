import os, random, logging, sqlite3, time, asyncio, json, html, re, hashlib, tempfile, zipfile, shutil, threading
from datetime import datetime
from pathlib import Path
from contextlib import contextmanager
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import (Application, CommandHandler, CallbackQueryHandler, MessageHandler,
                          ContextTypes, TypeHandler, ApplicationHandlerStop, filters)

BOT_TOKEN = os.getenv('BOT_TOKEN', '').strip()
# Absolute path next to the script — more reliable on Android/Pydroid than a relative CWD path.
_VOLUME_ROOT = os.getenv('RAILWAY_VOLUME_MOUNT_PATH', '').strip()
_SCRIPT_DB_DEFAULT = Path(__file__).resolve().parent / 'dragon_realm.sqlite3'
_VOLUME_DB_DEFAULT = (Path(_VOLUME_ROOT) / 'dragon_realm.sqlite3') if _VOLUME_ROOT else None
if os.getenv('DB_PATH', '').strip():
    DB_PATH = os.getenv('DB_PATH', '').strip()
elif _VOLUME_DB_DEFAULT and _VOLUME_DB_DEFAULT.exists():
    DB_PATH = str(_VOLUME_DB_DEFAULT)
elif _VOLUME_DB_DEFAULT and _SCRIPT_DB_DEFAULT.exists():
    # First deployment on a mounted Railway volume: copy the existing SQLite database
    # through SQLite's backup API (includes committed WAL content) before switching paths.
    try:
        _VOLUME_DB_DEFAULT.parent.mkdir(parents=True, exist_ok=True)
        _src_db=sqlite3.connect(str(_SCRIPT_DB_DEFAULT), timeout=60)
        _dst_db=sqlite3.connect(str(_VOLUME_DB_DEFAULT), timeout=60)
        try: _src_db.backup(_dst_db)
        finally: _dst_db.close(); _src_db.close()
        DB_PATH = str(_VOLUME_DB_DEFAULT)
    except Exception:
        DB_PATH = str(_SCRIPT_DB_DEFAULT)
else:
    DB_PATH = str(_VOLUME_DB_DEFAULT or _SCRIPT_DB_DEFAULT)
OWNER_ID = 6360579233
OWNER_IDS = {int(x) for x in os.getenv('OWNER_IDS', str(OWNER_ID)).replace(';', ',').split(',') if x.strip().isdigit()}
ASSET_DIR = Path(__file__).parent / 'assets'
ATTACK_COOLDOWN = 10
EXPLORE_SECONDS = 11
MAX_GROUP_BROADCAST = 500
PVP_RESPAWN_SECONDS = 5 * 60
EXPLORE_COSTS = {'normal': 500, 'epic': 700, 'legendary': 1000}

# ===== REMAINING FEATURES BLOCK (helpers) =====

def ensure_ring_state(uid):
    """Separate ring energy that refills over 12 hours up to capacity."""
    now = int(time.time())
    with db() as c:
        row = c.execute('SELECT ring_energy, ring_capacity, ring_updated FROM players WHERE user_id=?', (uid,)).fetchone()
        # columns may not exist yet on very old DB; migration adds them
        try:
            energy = int(row['ring_energy'] if row and 'ring_energy' in row.keys() else 2000)
            cap = int(row['ring_capacity'] if row and 'ring_capacity' in row.keys() else 2000)
            updated = int(row['ring_updated'] if row and 'ring_updated' in row.keys() else now)
        except Exception:
            energy, cap, updated = 2000, 2000, now
        if cap < 2000:
            cap = 2000
        # refill linearly over 12h
        elapsed = max(0, now - updated)
        if energy < cap and elapsed > 0:
            gain = int(cap * elapsed / (12 * 3600))
            if gain > 0:
                energy = min(cap, energy + gain)
                # Advance only the time represented by the granted energy. This
                # preserves fractional refill progress instead of resetting the clock.
                updated = min(now, updated + int(gain * (12 * 3600) / max(1, cap)))
                if energy >= cap:
                    updated = now
                try:
                    c.execute('UPDATE players SET ring_energy=?, ring_updated=? WHERE user_id=?', (energy, updated, uid))
                except Exception:
                    pass
        return energy, cap, updated


def ring_upgrade_cost(level):
    # Steeper curve: 10, 14, 20, 28, 39, ...
    level = max(0, int(level))
    cost = 10
    for i in range(level):
        cost = max(cost + 4, int(cost * 1.35) + 1)
    return cost


def ring_capacity_cost(cap):
    # coins cost, grows with capacity
    steps = max(0, (int(cap) - 2000) // 300)
    return 10000 + steps * 5000


def normalize_user_integer(value):
    """Normalize Persian/Arabic digits and common grouping separators for money inputs."""
    text = str(value or '').strip()
    trans = str.maketrans('\u06f0\u06f1\u06f2\u06f3\u06f4\u06f5\u06f6\u06f7\u06f8\u06f9\u0660\u0661\u0662\u0663\u0664\u0665\u0666\u0667\u0668\u0669', '01234567890123456789')
    text = text.translate(trans)
    # Accept common thousands separators and ordinary spacing, but reject signs/decimals.
    for sep in (',', '٬', '،', ' ', '\u00a0'):
        text = text.replace(sep, '')
    if not text or not text.isascii() or not text.isdigit():
        raise ValueError('not an integer')
    return int(text)


def explore_cooldown_seconds(tier):
    # Owner-configurable cooldown hours; 0 = no cooldown
    key = f'explore_cd_hours_{tier}'
    raw = get_setting(key)
    if raw is not None:
        try:
            hours = float(raw)
            if hours <= 0:
                return 0
            return int(hours * 3600)
        except Exception:
            pass
    return {'normal': 0, 'epic': 1 * 3600, 'legendary': 2 * 3600}.get(tier, 0)


def explore_cost(tier):
    raw = get_setting(f'explore_cost_{tier}')
    if raw is not None:
        try:
            return max(0, int(float(raw)))
        except Exception:
            pass
    return EXPLORE_COSTS.get(tier, 500)



def shop_item_price(item, default):
    raw = get_setting(f'shop_price_{item}')
    if raw is not None:
        try:
            return max(0, int(float(raw)))
        except Exception:
            pass
    return int(default)


def shop_item_label(item, default):
    raw = get_setting(f'shop_label_{item}')
    return (raw or default)[:60]



def egg_sell_max_for_rarity(rarity):
    """Max coin roll for selling an egg of this rarity (0..max inclusive)."""
    key = {
        'common': 'egg_sell_max_common',
        'rare': 'egg_sell_max_rare',
        'epic': 'egg_sell_max_epic',
        'legendary': 'egg_sell_max_legendary',
    }.get((rarity or 'common').strip().lower(), 'egg_sell_max_common')
    defaults = {
        'egg_sell_max_common': 100,
        'egg_sell_max_rare': 200,
        'egg_sell_max_epic': 300,
        'egg_sell_max_legendary': 500,
    }
    raw = get_setting(key)
    if raw is not None:
        try:
            return max(0, int(float(raw)))
        except Exception:
            pass
    return int(defaults.get(key, 100))


def roll_egg_sell_price(rarity):
    mx = egg_sell_max_for_rarity(rarity)
    if mx <= 0:
        return 0
    return random.randint(0, mx)


def dragon_upgrade_params(dragon_key):
    """Return (max_level, upgrade_max_cost) for a dragon species."""
    max_level = 2000
    upgrade_max = 0  # 0 => legacy formula
    with db() as c:
        row = c.execute('SELECT max_level, upgrade_max_cost FROM custom_dragons WHERE dragon_key=?', (dragon_key,)).fetchone()
        if row:
            try:
                max_level = max(1, int(row['max_level'] or 2000))
            except Exception:
                max_level = 2000
            try:
                upgrade_max = max(0, int(row['upgrade_max_cost'] or 0))
            except Exception:
                upgrade_max = 0
    # Global override from owner panel if set and species has no custom max cost
    gmax = get_setting('upgrade_global_max_cost')
    if upgrade_max <= 0 and gmax is not None:
        try:
            upgrade_max = max(0, int(float(gmax)))
        except Exception:
            pass
    return max_level, upgrade_max


def calc_upgrade_cost(level, dragon_key=None):
    """Cost to go from current level to level+1."""
    level = max(1, int(level))
    max_level, upgrade_max = dragon_upgrade_params(dragon_key) if dragon_key else (2000, 0)
    if upgrade_max > 0:
        # rises with level, reaches upgrade_max near max_level
        if max_level <= 1:
            return int(upgrade_max)
        # linear: at level 1 ~ upgrade_max/max_level, at max_level = upgrade_max
        cost = int(round(upgrade_max * level / max_level))
        return max(1, min(int(upgrade_max), cost))
    # legacy global formula (owner can still change base via settings)
    base = 250
    per = 50
    raw_b = get_setting('upgrade_base_cost')
    raw_p = get_setting('upgrade_per_level')
    if raw_b is not None:
        try: base = max(0, int(float(raw_b)))
        except Exception: pass
    if raw_p is not None:
        try: per = max(0, int(float(raw_p)))
        except Exception: pass
    return int(base + level * per)


def stage_for_level(level, current_stage='baby'):
    """Always: >=5 baby, >=10 adult."""
    level = int(level)
    if level >= 10:
        return 'adult'
    if level >= 5:
        return 'baby'
    # below 5 keep baby if already hatched, else egg shouldn't upgrade
    if current_stage == 'adult':
        return 'adult'
    return 'baby'


def get_explore_cooldown(uid, tier):
    if explore_cooldown_seconds(tier) <= 0:
        return 0
    with db() as c:
        row = c.execute('SELECT value FROM settings WHERE key=?', (f'explore_cd_{uid}_{tier}',)).fetchone()
    return int(row['value']) if row else 0


def set_explore_cooldown(uid, tier):
    secs = explore_cooldown_seconds(tier)
    if secs <= 0:
        return 0
    until = int(time.time()) + secs
    with db() as c:
        c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',
                  (f'explore_cd_{uid}_{tier}', str(until)))
    return until


def peace_active(a, b):
    now = int(time.time())
    with db() as c:
        row = c.execute(
            '''SELECT * FROM peaces WHERE ((user_a=? AND user_b=?) OR (user_a=? AND user_b=?))
               AND active=1 AND expires_at>? ORDER BY id DESC LIMIT 1''',
            (a, b, b, a, now)
        ).fetchone()
    return row


def squad_daily_extract(level):
    return min(2000, 200 + max(0, int(level) - 1) * 100)



# Quiet mode: suppress all library chatter so the bot starts immediately with a clean terminal.
logging.basicConfig(level=logging.CRITICAL, handlers=[logging.NullHandler()])
for _logger_name in ('httpx', 'httpcore', 'telegram', 'telegram.ext', 'telegram.ext.Application', 'asyncio', 'apscheduler'):
    logging.getLogger(_logger_name).setLevel(logging.CRITICAL)
    logging.getLogger(_logger_name).propagate = False
log = logging.getLogger('dragon-realm')
log.setLevel(logging.CRITICAL)
log.propagate = False

DRAGONS = {}  # No built-in dragons: the owner creates every species.

CHARACTER_TYPES = {
 '1': 'فرمانده', '2': 'جادوگر', '3': 'شکارچی'
}

# Titles unlock gradually as the dragon's level increases.
DRAGON_TITLES = [
    (3, 'اژدهاسوار'), (8, 'وایکینگ'), (15, 'شکارچی اژدها'), (25, 'نگهبان آتش'),
    (40, 'سلطان خاکستر'), (60, 'فرمانروای بال‌ها'), (85, 'شوالیه اژدها'),
    (115, 'آذرخش سرخ'), (150, 'پادشاه نبرد'), (200, 'سایه‌افکن'),
    (270, 'فرمانده آسمان'), (350, 'اژدهای جاودان'), (450, 'ویرانگر قلعه‌ها'),
    (570, 'سلطان طوفان'), (710, 'نگهبان جهان'), (870, 'فرمانروای آذر'),
    (1050, 'تایتان اژدها'), (1250, 'افسانه زنده'), (1500, 'خدای آسمان‌ها'),
    (2000, 'خدای جنگ'),
]

def random_dragon_key(exclude_keys=None, prefer_weak=True):
    # Starter discovery favours common/weak species; legendary remains rare. Respect stock limits.
    pool=[]
    species={}
    exclude=set(exclude_keys or [])
    try:
        with db() as c:
            for row in c.execute('SELECT dragon_key,rarity,active,power,hp,stock,stock_remaining,exclusive FROM custom_dragons').fetchall():
                if not row['active']:
                    continue
                if row['dragon_key'] in exclude:
                    continue
                try:
                    if int(row['exclusive'] or 0) == 1:
                        continue  # exclusive dragons never appear in explore
                except Exception:
                    pass
                stock_rem = row['stock_remaining'] if 'stock_remaining' in row.keys() else -1
                if stock_rem is not None and int(stock_rem) == 0:
                    continue  # sold out
                species[row['dragon_key']]={'rarity':row['rarity'],'power':int(row['power'] or 100),'hp':int(row['hp'] or 500)}
            for row in c.execute('SELECT dragon_key,name,power,hp FROM fusion_templates WHERE active=1').fetchall():
                if row['dragon_key'] in exclude:
                    continue
                species[row['dragon_key']]={'rarity':'Fusion','power':int(row['power'] or 100),'hp':int(row['hp'] or 500)}
    except Exception:
        pass
    for key,d in species.items():
        rarity=d.get('rarity','Common')
        weight={'Common':55,'Rare':28,'Epic':12,'Legendary':2,'Fusion':1}.get(rarity,1)
        # weaker dragons more common
        if prefer_weak:
            power=max(1,int(d.get('power',100)))
            if power < 150: weight = int(weight * 1.4)
            elif power > 400: weight = max(1, int(weight * 0.5))
        pool.extend([key]*max(1,weight))
    return random.choice(pool) if pool else None

def player_slot_count(uid):
    with db() as c:
        row=c.execute('SELECT slots FROM player_slots WHERE user_id=?',(uid,)).fetchone()
        if not row:
            c.execute('INSERT OR IGNORE INTO player_slots(user_id,slots) VALUES(?,4)',(uid,))
            return 4
        return max(4, int(row['slots'] or 4))

def player_dragon_count(uid):
    with db() as c:
        n=c.execute("SELECT COUNT(*) n FROM dragon_owned WHERE user_id=?",(uid,)).fetchone()['n']
        eggs=c.execute("SELECT COUNT(*) n FROM user_eggs WHERE user_id=? AND hatched=0",(uid,)).fetchone()['n']
        return int(n)+int(eggs)

def slot_buy_cost(current_slots):
    # increasing cost; soft cap 15
    base=1000
    extra=max(0, int(current_slots)-4)
    return base + extra * 1500

def consume_dragon_stock(key):
    with db() as c:
        row=c.execute('SELECT stock,stock_remaining FROM custom_dragons WHERE dragon_key=?',(key,)).fetchone()
        if not row:
            return
        rem = row['stock_remaining'] if 'stock_remaining' in row.keys() else -1
        if rem is None or int(rem) < 0:
            return  # unlimited
        if int(rem) > 0:
            c.execute('UPDATE custom_dragons SET stock_remaining=stock_remaining-1 WHERE dragon_key=?',(key,))

def unlocked_title(level):
    result = None
    for required, title in DRAGON_TITLES:
        if int(level or 1) >= required:
            result = (required, title)
        else:
            break
    return result

def title_progress(level):
    level = int(level or 1)
    current = unlocked_title(level)
    next_item = next(((req, name) for req, name in DRAGON_TITLES if req > level), None)
    if not next_item:
        return current, None, 100, '█' * 12
    start = current[0] if current else 1
    target, name = next_item
    pct = max(0, min(100, int((level - start) * 100 / max(1, target - start))))
    filled = pct * 12 // 100
    return current, next_item, pct, '█' * filled + '░' * (12 - filled)

def title_text(level):
    item = unlocked_title(level)
    return item[1] if item else 'بی‌لقب'

def get_dragon_dialogue(dragon_key):
    raw = get_setting('dragon_dialogues_' + str(dragon_key or ''))
    if raw:
        try:
            lines = [x.strip() for x in json.loads(raw) if str(x).strip()]
            if lines:
                return random.choice(lines)
        except Exception:
            pass
    return random.choice(['اژدهات حسابی ترکوند!' , 'بیا ببینیم چند مرده حلاجیم!' , 'هنوز کارمون تموم نشده!' ])

def add_dragon_xp(uid, amount):
    """Award dragon XP and convert it into gradual levels without resetting player data."""
    amount = max(0, int(amount))
    if not amount:
        return
    with db() as c:
        row = c.execute('SELECT level,xp FROM players WHERE user_id=?', (uid,)).fetchone()
        if not row:
            return
        level = max(1, int(row['level'] or 1))
        xp = max(0, int(row['xp'] or 0)) + amount
        if level >= 2000:
            xp = 0
        else:
            while xp >= max(100, level * 100):
                xp -= max(100, level * 100)
                level = min(2000, level + 1)
                if level >= 2000:
                    xp = 0
                    break
        c.execute('UPDATE players SET level=?,xp=? WHERE user_id=?', (level, xp, uid))
        c.execute('UPDATE dragon_owned SET level=?,xp=? WHERE user_id=? AND is_active=1',(level,xp,uid))

async def warn_zero_energy_once(bot, uid, energy):
    if int(energy)>0: return
    key=f'energy_zero_warned_{int(uid)}'
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        row=c.execute('SELECT value FROM settings WHERE key=?',(key,)).fetchone()
        if row and row['value']=='1': return
        c.execute("INSERT INTO settings(key,value) VALUES(?,'1') ON CONFLICT(key) DO UPDATE SET value='1'",(key,))
    try: await bot.send_message(int(uid),'اژدهات از خستگی میمیره ها بزار یکم استراحت کنه')
    except Exception as exc: log.warning('Could not send zero-energy notice to %s: %s',uid,exc)

async def award_levels_with_title_notice(bot, uid, amount, chat_id, reply_to_message_id=None):
    amount=max(0,int(amount))
    if amount<=0: return 0
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        row=c.execute('SELECT level,display_name,username FROM players WHERE user_id=?',(int(uid),)).fetchone()
        if not row: return 0
        old_level=max(1,int(row['level'] or 1))
        new_level=min(2000,old_level+amount)
        c.execute('UPDATE players SET level=? WHERE user_id=?',(new_level,int(uid)))
        c.execute('UPDATE dragon_owned SET level=? WHERE user_id=? AND is_active=1',(new_level,int(uid)))
        player_name=row['display_name'] or row['username'] or str(uid)
    old_title=unlocked_title(old_level); new_title=unlocked_title(new_level)
    reply_kwargs={'chat_id':chat_id,'text':'','parse_mode':'HTML'}
    if reply_to_message_id: reply_kwargs['reply_to_message_id']=int(reply_to_message_id)
    if new_title and (not old_title or new_title[0]>old_title[0]):
        reply_kwargs['text']=f'<b>{html.escape(str(player_name))} لقب جدیدت باز شد [{html.escape(new_title[1])}]</b>'
        try: await bot.send_message(**reply_kwargs)
        except Exception as exc: log.warning('Title unlock reply failed for %s: %s',uid,exc)
    else:
        next_item=next(((req,name) for req,name in DRAGON_TITLES if req>new_level),None)
        if next_item:
            remaining=next_item[0]-new_level
            if 1<=remaining<=3:
                reply_kwargs['text']=f'فقط {remaining} کیل دیگه تا لقب {html.escape(next_item[1])} فاصله داری.'
                try: await bot.send_message(**reply_kwargs)
                except Exception as exc: log.warning('Title progress reply failed for %s: %s',uid,exc)
    return new_level

async def award_xp_with_title_notice(bot, uid, amount, chat_id):
    """Award XP and announce a newly unlocked title in the same group where it happened."""
    with db() as c:
        before=c.execute('SELECT level,username,display_name FROM players WHERE user_id=?',(int(uid),)).fetchone()
    old_level=int(before['level'] or 1) if before else 1
    add_dragon_xp(uid,amount)
    with db() as c:
        after=c.execute('SELECT level,username,display_name FROM players WHERE user_id=?',(int(uid),)).fetchone()
    new_level=int(after['level'] or old_level) if after else old_level
    old_title=unlocked_title(old_level)
    new_title=unlocked_title(new_level)
    if new_title and (not old_title or new_title[0]>old_title[0]):
        player_name=(after['display_name'] if after and after['display_name'] else (after['username'] if after and after['username'] else str(uid)))
        try:
            await bot.send_message(chat_id,
                f'🪓🛡️ لقب جدید <b>{html.escape(player_name)}</b> باز شد!\n👑 لقب تازه: «{html.escape(new_title[1])}»\n🐉 سطح جدید: <b>{new_level}</b>',
                parse_mode='HTML')
        except Exception as exc:
            log.warning('Title announcement failed for %s: %s',uid,exc)
    return new_level

def backup_directory():
    configured=os.getenv('BACKUP_DIR','').strip()
    return Path(configured) if configured else Path(DB_PATH).parent/'backups'

_DB_RECOVERY_CHECKED=False
_DB_RECOVERY_LOCK=threading.Lock()

def _recover_database_once():
    """At process start, restore a verified backup only if the live SQLite file is corrupt/missing."""
    global _DB_RECOVERY_CHECKED
    if _DB_RECOVERY_CHECKED:
        return
    with _DB_RECOVERY_LOCK:
        if _DB_RECOVERY_CHECKED:
            return
        path=Path(DB_PATH)
        latest=backup_directory()/'dragon_realm_auto_latest.sqlite3'
        try:
            path.parent.mkdir(parents=True,exist_ok=True)
            healthy=False
            if path.exists() and path.stat().st_size>0:
                try:
                    probe=sqlite3.connect(str(path),timeout=10)
                    try:
                        result=probe.execute('PRAGMA quick_check').fetchone()
                        healthy=bool(result and str(result[0]).lower()=='ok')
                    finally:
                        probe.close()
                except sqlite3.DatabaseError:
                    # A malformed live file is precisely the case this recovery path handles.
                    healthy=False
            if not healthy:
                candidates=[]
                if latest.exists(): candidates.append(latest)
                candidates.extend(sorted((x for x in backup_directory().glob('dragon_realm_auto_*.sqlite3') if x != latest),key=lambda x:x.stat().st_mtime,reverse=True))
                backup_source=None
                for candidate in candidates:
                    try:
                        probe=sqlite3.connect(str(candidate),timeout=30)
                        try:
                            result=probe.execute('PRAGMA integrity_check').fetchone()
                            backup_ok=bool(result and str(result[0]).lower()=='ok')
                        finally:
                            probe.close()
                        if backup_ok:
                            backup_source=candidate
                            break
                    except sqlite3.DatabaseError:
                        continue
                if backup_source:
                    if path.exists() and path.stat().st_size>0:
                        damaged=path.with_name(path.name+f'.corrupt_{time.strftime("%Y%m%d_%H%M%S")}')
                        try: os.replace(path,damaged)
                        except Exception: shutil.copy2(path,damaged)
                    temp=path.with_name(path.name+'.restore.tmp')
                    shutil.copy2(backup_source,temp)
                    os.replace(temp,path)
                    log.warning('Recovered game database from verified automatic backup: %s',backup_source)
                elif path.exists():
                    log.error('Live game database is corrupt and no verified automatic backup is available.')
        except Exception as exc:
            log.error('Startup database integrity/recovery check failed: %s',exc)
        finally:
            _DB_RECOVERY_CHECKED=True

def _connect_db(retries=5):
    """Open SQLite safely; restore the last verified snapshot if the live DB file is missing."""
    _recover_database_once()
    db_path=Path(DB_PATH)
    try: db_path.parent.mkdir(parents=True,exist_ok=True)
    except Exception: pass
    if not db_path.exists() or db_path.stat().st_size==0:
        latest=backup_directory()/'dragon_realm_auto_latest.sqlite3'
        if latest.exists():
            try:
                check=sqlite3.connect(str(latest),timeout=30)
                ok=check.execute('PRAGMA integrity_check').fetchone()
                check.close()
                if ok and str(ok[0]).lower()=='ok':
                    restore_tmp=db_path.with_suffix(db_path.suffix+'.restore.tmp')
                    shutil.copy2(latest,restore_tmp); os.replace(restore_tmp,db_path)
                    log.warning('Restored missing game database from latest automatic backup: %s',latest)
            except Exception as exc:
                log.error('Could not restore database from automatic backup: %s',exc)
    last = None
    for attempt in range(retries):
        try:
            con = sqlite3.connect(DB_PATH, timeout=60, check_same_thread=False)
            con.row_factory = sqlite3.Row
            # DELETE journal works on Android/FAT; WAL often causes disk I/O errors there.
            con.execute('PRAGMA journal_mode=DELETE')
            con.execute('PRAGMA synchronous=FULL')
            con.execute('PRAGMA temp_store=MEMORY')
            con.execute('PRAGMA foreign_keys=ON')
            con.execute('PRAGMA busy_timeout=60000')
            # Keep DELETE journal mode for Android/FAT compatibility; FULL sync makes commits durable.
            return con
        except sqlite3.OperationalError as exc:
            last = exc
            msg = str(exc).lower()
            if 'disk i/o' in msg or 'locked' in msg or 'busy' in msg:
                time.sleep(0.15 * (attempt + 1))
                continue
            raise
    raise last

_AUTO_BACKUP_LOCK = threading.Lock()
_LAST_AUTO_BACKUP_AT = 0
_AUTO_BACKUP_INTERVAL = 10

def create_local_backup(force=False):
    """Create a consistent SQLite online backup without touching the live DB/WAL."""
    global _LAST_AUTO_BACKUP_AT
    now = int(time.time())
    if not force and now - _LAST_AUTO_BACKUP_AT < _AUTO_BACKUP_INTERVAL:
        return None
    if not _AUTO_BACKUP_LOCK.acquire(blocking=False):
        return None
    try:
        source_path = Path(DB_PATH)
        if not source_path.exists():
            return None
        backup_dir = backup_directory()
        backup_dir.mkdir(parents=True, exist_ok=True)
        latest = backup_dir / 'dragon_realm_auto_latest.sqlite3'
        temp = backup_dir / f'.dragon_realm_auto_{os.getpid()}_{now}.tmp'
        src = sqlite3.connect(str(source_path), timeout=60)
        dst = sqlite3.connect(str(temp), timeout=60)
        try:
            src.backup(dst)
            check = dst.execute('PRAGMA integrity_check').fetchone()
            if not check or str(check[0]).lower() != 'ok':
                raise sqlite3.DatabaseError(f'auto backup integrity failed: {check[0] if check else "no result"}')
        finally:
            dst.close()
            src.close()
        os.replace(temp, latest)
        _LAST_AUTO_BACKUP_AT = now
        # Keep a timestamped safety point for every forced backup; older points are retained.
        if force:
            stamped = backup_dir / f'dragon_realm_auto_{datetime.now().strftime("%Y%m%d_%H%M%S_%f")}.sqlite3'
            try: shutil.copy2(latest, stamped)
            except Exception as exc: log.warning('Could not keep timestamped backup snapshot: %s',exc)
        # Keep every timestamped snapshot; automatic backup rotation never deletes older recovery points.
        return str(latest)
    except Exception as exc:
        log.warning('Automatic database backup failed: %s', exc)
        return None
    finally:
        _AUTO_BACKUP_LOCK.release()

@contextmanager
def db():
    con = _connect_db()
    committed = False
    try:
        yield con
        con.commit()
        committed = True
    except Exception:
        try:
            con.rollback()
        except Exception:
            pass
        raise
    finally:
        try:
            con.close()
        except Exception:
            pass
        if committed:
            create_local_backup(force=False)

def init_db():
    try:
        Path(DB_PATH).parent.mkdir(parents=True, exist_ok=True)
    except Exception:
        pass
    # Never delete SQLite -wal/-shm files here: they may contain committed data.
    with db() as c:
        c.executescript('''
        CREATE TABLE IF NOT EXISTS players(
          user_id INTEGER PRIMARY KEY, username TEXT, display_name TEXT NOT NULL DEFAULT '', dragon_key TEXT NOT NULL DEFAULT '',
          dragon_name TEXT NOT NULL DEFAULT '', level INTEGER NOT NULL DEFAULT 1, xp INTEGER NOT NULL DEFAULT 0,
          power INTEGER NOT NULL DEFAULT 0, hp INTEGER NOT NULL DEFAULT 0, max_hp INTEGER NOT NULL DEFAULT 0,
          energy INTEGER NOT NULL DEFAULT 2000, coins INTEGER NOT NULL DEFAULT 500, bank INTEGER NOT NULL DEFAULT 0,
          wins INTEGER NOT NULL DEFAULT 0, dead_until INTEGER NOT NULL DEFAULT 0, last_attack INTEGER NOT NULL DEFAULT 0,
          diamonds INTEGER NOT NULL DEFAULT 0, agility INTEGER NOT NULL DEFAULT 0, flame INTEGER NOT NULL DEFAULT 0,
          dragon_skin INTEGER NOT NULL DEFAULT 0, energy_capacity INTEGER NOT NULL DEFAULT 2000,
          has_dragon INTEGER NOT NULL DEFAULT 0, dragon_stage TEXT NOT NULL DEFAULT '', egg_key TEXT NOT NULL DEFAULT '',
          egg_until INTEGER NOT NULL DEFAULT 0, pvp_score INTEGER NOT NULL DEFAULT 0,
          pvp_level INTEGER NOT NULL DEFAULT 1, created_at TEXT DEFAULT CURRENT_TIMESTAMP);
        CREATE TABLE IF NOT EXISTS inventory(user_id INTEGER,item TEXT,amount INTEGER DEFAULT 0,PRIMARY KEY(user_id,item));
        CREATE TABLE IF NOT EXISTS weapon_ammo(user_id INTEGER NOT NULL,item TEXT NOT NULL,ammo INTEGER NOT NULL DEFAULT 0,capacity INTEGER NOT NULL DEFAULT 3,PRIMARY KEY(user_id,item));
        CREATE TABLE IF NOT EXISTS pvp_status(user_id INTEGER PRIMARY KEY,frozen_until INTEGER NOT NULL DEFAULT 0,ice_debuff_until INTEGER NOT NULL DEFAULT 0,cooldown_bonus INTEGER NOT NULL DEFAULT 5);
        INSERT OR IGNORE INTO weapon_ammo(user_id,item,ammo,capacity) SELECT user_id,item,CASE WHEN item='wood_bow' THEN 10 ELSE 3 END,CASE WHEN item='wood_bow' THEN 10 ELSE 3 END FROM inventory WHERE item IN ('wood_bow','ice_bow','fire_bow') AND amount>0;
        CREATE TABLE IF NOT EXISTS dragon_owned(user_id INTEGER NOT NULL,dragon_key TEXT NOT NULL,stage TEXT NOT NULL DEFAULT 'egg',egg_until INTEGER NOT NULL DEFAULT 0,level INTEGER NOT NULL DEFAULT 1,xp INTEGER NOT NULL DEFAULT 0,power INTEGER NOT NULL DEFAULT 0,hp INTEGER NOT NULL DEFAULT 0,max_hp INTEGER NOT NULL DEFAULT 0,energy INTEGER NOT NULL DEFAULT 2000,is_active INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(user_id,dragon_key,stage));

        CREATE TABLE IF NOT EXISTS broadcast_records(
          id INTEGER PRIMARY KEY AUTOINCREMENT,source_chat_id INTEGER NOT NULL,source_message_id INTEGER NOT NULL,
          caption TEXT DEFAULT '',created_at INTEGER NOT NULL,scope TEXT NOT NULL DEFAULT 'all',
          sent_groups INTEGER NOT NULL DEFAULT 0,sent_users INTEGER NOT NULL DEFAULT 0,failed INTEGER NOT NULL DEFAULT 0,
          is_banner INTEGER NOT NULL DEFAULT 0);
        CREATE TABLE IF NOT EXISTS owner_audit(
          id INTEGER PRIMARY KEY AUTOINCREMENT,owner_id INTEGER NOT NULL,action TEXT NOT NULL,
          target_id INTEGER,details TEXT DEFAULT '',created_at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS broadcast_deliveries(
          broadcast_id INTEGER NOT NULL,chat_id INTEGER NOT NULL,message_id INTEGER NOT NULL,
          PRIMARY KEY(broadcast_id,chat_id));
        CREATE TABLE IF NOT EXISTS groups_seen(chat_id INTEGER PRIMARY KEY,title TEXT,active INTEGER DEFAULT 1,seen_at INTEGER);
        CREATE TABLE IF NOT EXISTS boss_templates(
          id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL, bio TEXT NOT NULL,
          max_hp INTEGER NOT NULL CHECK(max_hp>0), created_at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS boss_events(id INTEGER PRIMARY KEY AUTOINCREMENT,name TEXT,bio TEXT,hp INTEGER,max_hp INTEGER,photo TEXT,active INTEGER DEFAULT 1,created_at INTEGER);
        CREATE TABLE IF NOT EXISTS boss_messages(event_id INTEGER,chat_id INTEGER,message_id INTEGER,PRIMARY KEY(event_id,chat_id));
        CREATE TABLE IF NOT EXISTS boss_hits(event_id INTEGER,user_id INTEGER,username TEXT,dragon_name TEXT,damage INTEGER DEFAULT 0,PRIMARY KEY(event_id,user_id));
        CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY,value TEXT);
        CREATE TABLE IF NOT EXISTS owner_state(user_id INTEGER PRIMARY KEY, flow TEXT NOT NULL DEFAULT '', payload TEXT NOT NULL DEFAULT '{}');
        CREATE TABLE IF NOT EXISTS dragon_assets(dragon_key TEXT,stage_index INTEGER,file_id TEXT,PRIMARY KEY(dragon_key,stage_index));
        CREATE TABLE IF NOT EXISTS clans(
          id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL COLLATE NOCASE UNIQUE,
          bio TEXT NOT NULL DEFAULT '', photo_file_id TEXT, owner_id INTEGER NOT NULL,
          treasury_coins INTEGER NOT NULL DEFAULT 0,
          max_members INTEGER NOT NULL DEFAULT 50,
          created_at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS clan_members(
          clan_id INTEGER NOT NULL, user_id INTEGER NOT NULL, username TEXT NOT NULL,
          joined_at INTEGER NOT NULL, PRIMARY KEY(clan_id,user_id), UNIQUE(user_id));
        CREATE TABLE IF NOT EXISTS clan_creation_state(
          user_id INTEGER PRIMARY KEY, step TEXT NOT NULL, name TEXT, bio TEXT DEFAULT '', photo_file_id TEXT, max_members INTEGER NOT NULL DEFAULT 50);
        CREATE TABLE IF NOT EXISTS clan_invites(
          id INTEGER PRIMARY KEY AUTOINCREMENT,clan_id INTEGER NOT NULL,inviter_id INTEGER NOT NULL,invitee_id INTEGER NOT NULL,
          status TEXT NOT NULL DEFAULT 'pending',created_at INTEGER NOT NULL,answered_at INTEGER NOT NULL DEFAULT 0,
          UNIQUE(clan_id,invitee_id,status));
        CREATE TABLE IF NOT EXISTS clan_invite_state(user_id INTEGER PRIMARY KEY,clan_id INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS clan_daily_missions(
          clan_id INTEGER NOT NULL, day TEXT NOT NULL, mission_key TEXT NOT NULL,
          progress INTEGER NOT NULL DEFAULT 0, target INTEGER NOT NULL,
          completed INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(clan_id,day,mission_key));
        CREATE TABLE IF NOT EXISTS clan_reward_log(
          clan_id INTEGER NOT NULL, day TEXT NOT NULL, coins INTEGER NOT NULL,
          paid_at INTEGER NOT NULL, PRIMARY KEY(clan_id,day));
        ''')
        # Migration for databases created by earlier versions. Preserve old boss definitions.
        c.execute('''INSERT INTO boss_templates(name,bio,max_hp,created_at)
                     SELECT b.name,COALESCE(b.bio,''),b.max_hp,COALESCE(b.created_at,?)
                     FROM boss_events b
                     WHERE b.name IS NOT NULL AND b.max_hp>0
                       AND NOT EXISTS (SELECT 1 FROM boss_templates t
                                       WHERE t.name=b.name AND t.bio=COALESCE(b.bio,'') AND t.max_hp=b.max_hp)''',(int(time.time()),))
        cols = {r['name'] for r in c.execute('PRAGMA table_info(players)')}
        if 'display_name' not in cols: c.execute("ALTER TABLE players ADD COLUMN display_name TEXT NOT NULL DEFAULT ''")
        for col,spec in {'sleep_started':'INTEGER NOT NULL DEFAULT 0','sleep_until':'INTEGER NOT NULL DEFAULT 0','sleep_energy_start':'INTEGER NOT NULL DEFAULT 0'}.items():
            if col not in cols: c.execute(f'ALTER TABLE players ADD COLUMN {col} {spec}')
        cols = {r['name'] for r in c.execute('PRAGMA table_info(players)')}
        if 'display_name' not in cols: c.execute("ALTER TABLE players ADD COLUMN display_name TEXT NOT NULL DEFAULT ''")
        additions = {'has_dragon':"INTEGER NOT NULL DEFAULT 0", 'dragon_stage':"TEXT NOT NULL DEFAULT 'adult'",
                     'egg_key':"TEXT NOT NULL DEFAULT ''", 'egg_until':'INTEGER NOT NULL DEFAULT 0', 'pvp_score':'INTEGER NOT NULL DEFAULT 0', 'pvp_level':'INTEGER NOT NULL DEFAULT 1',
                     'diamonds':'INTEGER NOT NULL DEFAULT 0','agility':'INTEGER NOT NULL DEFAULT 0','flame':'INTEGER NOT NULL DEFAULT 0','dragon_skin':'INTEGER NOT NULL DEFAULT 0','energy_capacity':'INTEGER NOT NULL DEFAULT 2000'}
        for name, spec in additions.items():
            if name not in cols: c.execute(f'ALTER TABLE players ADD COLUMN {name} {spec}')
        # Preserve dragons from older databases that predate has_dragon.
        energy_migrated=c.execute("SELECT value FROM settings WHERE key='energy_scale_v2'").fetchone()
        if not energy_migrated:
            c.execute("UPDATE players SET energy=MIN(2000,energy*20),energy_capacity=2000")
            c.execute("INSERT INTO settings(key,value) VALUES('energy_scale_v2','1')")
        # Remove the obsolete three-crystal economy without losing existing player value.
        crystal_migration=c.execute("SELECT value FROM settings WHERE key='crystals_removed_v1'").fetchone()
        if not crystal_migration:
            player_cols_now={r['name'] for r in c.execute('PRAGMA table_info(players)')}
            if {'red','blue','black'}.issubset(player_cols_now):
                c.execute('UPDATE players SET coins=coins+(red*20)+(blue*100)+(black*500)')
            c.execute("INSERT INTO settings(key,value) VALUES('crystals_removed_v1','1')")
        # Legacy columns are intentionally retained. Data is migrated forward but never dropped on startup/save.

        # V4 additive schema: preserve all existing player data while enabling collections/fusion/admin controls.
        c.executescript('''
        CREATE TABLE IF NOT EXISTS user_eggs(
          id INTEGER PRIMARY KEY AUTOINCREMENT,user_id INTEGER NOT NULL,dragon_key TEXT NOT NULL,
          acquired_at INTEGER NOT NULL,hatched INTEGER NOT NULL DEFAULT 0);
        CREATE TABLE IF NOT EXISTS fusion_templates(
          id INTEGER PRIMARY KEY AUTOINCREMENT,parent_a TEXT NOT NULL,parent_b TEXT NOT NULL,
          name TEXT NOT NULL,dragon_key TEXT NOT NULL UNIQUE,power INTEGER NOT NULL,hp INTEGER NOT NULL,
          photo TEXT,dialogues TEXT NOT NULL DEFAULT '[]',active INTEGER NOT NULL DEFAULT 1,
          created_at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS custom_dragons(
          dragon_key TEXT PRIMARY KEY,name TEXT NOT NULL,rarity TEXT NOT NULL,element TEXT NOT NULL,
          power INTEGER NOT NULL,hp INTEGER NOT NULL,defense INTEGER NOT NULL DEFAULT 0,
          skill TEXT NOT NULL DEFAULT '',food TEXT NOT NULL DEFAULT '',photo TEXT,active INTEGER NOT NULL DEFAULT 1,
          created_at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS pending_fusions(
          id INTEGER PRIMARY KEY AUTOINCREMENT,user_id INTEGER NOT NULL,dragon_key TEXT NOT NULL,
          name TEXT NOT NULL,power INTEGER NOT NULL,hp INTEGER NOT NULL,finish_at INTEGER NOT NULL,
          completed INTEGER NOT NULL DEFAULT 0);
        CREATE TABLE IF NOT EXISTS panel_assets(
          panel_key TEXT PRIMARY KEY,file_id TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS scheduled_content(
          kind TEXT PRIMARY KEY,interval_hours REAL NOT NULL DEFAULT 24,enabled INTEGER NOT NULL DEFAULT 0,
          last_sent INTEGER NOT NULL DEFAULT 0);
        CREATE TABLE IF NOT EXISTS scheduled_group_history(
          kind TEXT NOT NULL,chat_id INTEGER NOT NULL,content_id INTEGER NOT NULL,sent_at INTEGER NOT NULL,
          PRIMARY KEY(kind,chat_id,content_id));
        CREATE TABLE IF NOT EXISTS boss_usage(
          event_id INTEGER NOT NULL,user_id INTEGER NOT NULL,day TEXT NOT NULL,uses INTEGER NOT NULL DEFAULT 0,
          PRIMARY KEY(event_id,user_id,day));
        CREATE TABLE IF NOT EXISTS player_bosses(
          id INTEGER PRIMARY KEY AUTOINCREMENT,owner_id INTEGER NOT NULL,name TEXT NOT NULL,
          power INTEGER NOT NULL DEFAULT 100,hp INTEGER NOT NULL DEFAULT 1000,max_hp INTEGER NOT NULL DEFAULT 1000,
          guard_hp INTEGER NOT NULL DEFAULT 0,guard_max INTEGER NOT NULL DEFAULT 0,
          daily_uses INTEGER NOT NULL DEFAULT 2,attack_phrase TEXT NOT NULL DEFAULT 'باس حمله',
          level INTEGER NOT NULL DEFAULT 1,dialogues TEXT NOT NULL DEFAULT '[]',
          active INTEGER NOT NULL DEFAULT 1,created_at INTEGER NOT NULL DEFAULT 0);
        CREATE TABLE IF NOT EXISTS player_boss_usage(
          boss_id INTEGER NOT NULL,user_id INTEGER NOT NULL,day TEXT NOT NULL,uses INTEGER NOT NULL DEFAULT 0,
          PRIMARY KEY(boss_id,user_id,day));
        CREATE TABLE IF NOT EXISTS callback_tokens(
          token TEXT PRIMARY KEY,user_id INTEGER NOT NULL,action TEXT NOT NULL,created_at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS user_panels(
          chat_id INTEGER NOT NULL,user_id INTEGER NOT NULL,message_id INTEGER NOT NULL,
          PRIMARY KEY(chat_id,user_id));
        CREATE TABLE IF NOT EXISTS banned_users(
          user_id INTEGER PRIMARY KEY,username TEXT NOT NULL DEFAULT '',first_name TEXT NOT NULL DEFAULT '',
          banned_by INTEGER NOT NULL,banned_at INTEGER NOT NULL,reason TEXT NOT NULL DEFAULT '');
        CREATE TABLE IF NOT EXISTS gift_codes(
          code TEXT PRIMARY KEY, max_uses INTEGER NOT NULL DEFAULT 1, used INTEGER NOT NULL DEFAULT 0,
          reward_type TEXT NOT NULL, reward_key TEXT NOT NULL DEFAULT '', reward_amount INTEGER NOT NULL DEFAULT 0,
          created_by INTEGER NOT NULL, created_at INTEGER NOT NULL, first_claimer INTEGER);
        CREATE TABLE IF NOT EXISTS gift_code_claims(
          id INTEGER PRIMARY KEY AUTOINCREMENT, code TEXT NOT NULL, user_id INTEGER NOT NULL,
          dragon_key TEXT NOT NULL, egg_id INTEGER NOT NULL DEFAULT 0,
          was_owned_before INTEGER NOT NULL DEFAULT 0, claimed_at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS player_slots(
          user_id INTEGER PRIMARY KEY, slots INTEGER NOT NULL DEFAULT 4);
        CREATE TABLE IF NOT EXISTS magic_effects(
          user_id INTEGER NOT NULL, effect TEXT NOT NULL, charges INTEGER NOT NULL DEFAULT 0,
          expires_at INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id, effect));
        CREATE TABLE IF NOT EXISTS player_equipment(
          user_id INTEGER NOT NULL,slot TEXT NOT NULL,item TEXT NOT NULL,level INTEGER NOT NULL DEFAULT 1,
          equipped_at INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(user_id,slot));
        CREATE TABLE IF NOT EXISTS player_weapon_levels(
          user_id INTEGER NOT NULL,item TEXT NOT NULL,level INTEGER NOT NULL DEFAULT 1,PRIMARY KEY(user_id,item));
        ''')
        # Migrate legacy equipped levels once, preserving each weapon's own progress.
        c.execute("INSERT OR IGNORE INTO player_weapon_levels(user_id,item,level) SELECT user_id,item,MAX(1,level) FROM player_equipment WHERE slot='weapon'")
        # Additive gift-code management migration. Expiring/disabling a code never touches past rewards.
        gift_cols={r['name'] for r in c.execute('PRAGMA table_info(gift_codes)')}
        if 'is_active' not in gift_cols:
            c.execute('ALTER TABLE gift_codes ADD COLUMN is_active INTEGER NOT NULL DEFAULT 1')
        if 'expired_at' not in gift_cols:
            c.execute('ALTER TABLE gift_codes ADD COLUMN expired_at INTEGER NOT NULL DEFAULT 0')
        if 'updated_at' not in gift_cols:
            c.execute('ALTER TABLE gift_codes ADD COLUMN updated_at INTEGER NOT NULL DEFAULT 0')
        c.execute('CREATE INDEX IF NOT EXISTS idx_gift_claims_code ON gift_code_claims(code)')
        c.execute('CREATE INDEX IF NOT EXISTS idx_gift_claims_user ON gift_code_claims(user_id)')
        # Preserve fusion ingredients until the timer finishes, so the active dragon never vanishes mid-game.
        pending_cols={r['name'] for r in c.execute('PRAGMA table_info(pending_fusions)')}
        for col,spec in {
            'parent_a':"TEXT NOT NULL DEFAULT ''", 'parent_a_stage':"TEXT NOT NULL DEFAULT ''",
            'parent_b':"TEXT NOT NULL DEFAULT ''", 'parent_b_stage':"TEXT NOT NULL DEFAULT ''"
        }.items():
            if col not in pending_cols:
                c.execute(f'ALTER TABLE pending_fusions ADD COLUMN {col} {spec}')
        # Extend boss templates/events without dropping legacy columns.
        for table in ('boss_templates','boss_events'):
            existing={r['name'] for r in c.execute(f'PRAGMA table_info({table})')}
            extra={
              'boss_code':"TEXT NOT NULL DEFAULT ''",
              'power':'INTEGER NOT NULL DEFAULT 100','attack_phrase':"TEXT NOT NULL DEFAULT 'حمله'", 
              'daily_uses':'INTEGER NOT NULL DEFAULT 2','guard_hp':'INTEGER NOT NULL DEFAULT 0',
              'guard_max':'INTEGER NOT NULL DEFAULT 0','expires_at':'INTEGER NOT NULL DEFAULT 0',
              'level':'INTEGER NOT NULL DEFAULT 1','owner_id':'INTEGER NOT NULL DEFAULT 0',
              'photo':'TEXT','counter_damage':'INTEGER NOT NULL DEFAULT 0',
              'base_power':'INTEGER NOT NULL DEFAULT 10','user_power':'INTEGER NOT NULL DEFAULT 100',
              'reward_coins':'INTEGER NOT NULL DEFAULT 5000',
              'max_upgrade_cost':'INTEGER NOT NULL DEFAULT 200000','max_level':'INTEGER NOT NULL DEFAULT 20'
            }
            for col,spec in extra.items():
                if col not in existing: c.execute(f'ALTER TABLE {table} ADD COLUMN {col} {spec}')
            if table=='boss_templates' and 'drop_chance' not in existing:
                c.execute('ALTER TABLE boss_templates ADD COLUMN drop_chance INTEGER NOT NULL DEFAULT 0')
        
        pb_cols={r['name'] for r in c.execute('PRAGMA table_info(player_bosses)')}
        if 'boss_code' not in pb_cols:
            c.execute("ALTER TABLE player_bosses ADD COLUMN boss_code TEXT NOT NULL DEFAULT ''")
        if 'max_upgrade_cost' not in pb_cols:
            c.execute('ALTER TABLE player_bosses ADD COLUMN max_upgrade_cost INTEGER NOT NULL DEFAULT 200000')
        if 'max_level' not in pb_cols:
            c.execute('ALTER TABLE player_bosses ADD COLUMN max_level INTEGER NOT NULL DEFAULT 20')
        bt_cols={r['name'] for r in c.execute('PRAGMA table_info(boss_templates)')}
        if 'max_upgrade_cost' not in bt_cols:
            c.execute('ALTER TABLE boss_templates ADD COLUMN max_upgrade_cost INTEGER NOT NULL DEFAULT 200000')
        if 'max_level' not in bt_cols:
            c.execute('ALTER TABLE boss_templates ADD COLUMN max_level INTEGER NOT NULL DEFAULT 20')
        # Backfill stable codes for all legacy boss templates/events/owned bosses.
        for rr in c.execute("SELECT rowid AS rid FROM boss_templates WHERE boss_code='' OR boss_code IS NULL").fetchall():
            c.execute('UPDATE boss_templates SET boss_code=? WHERE rowid=?',(f'BOSS-{int(rr["rid"])}',int(rr['rid'])))
        # Link legacy event/player-owned bosses back to their template code by name,
        # so the new duplicate protection also recognizes older collections.
        for table in ('boss_events','player_bosses'):
            for rr in c.execute(f"SELECT rowid AS rid,name FROM {table} WHERE boss_code='' OR boss_code IS NULL").fetchall():
                template=c.execute('SELECT boss_code FROM boss_templates WHERE lower(name)=lower(?) ORDER BY id LIMIT 1',(rr['name'] or '',)).fetchone()
                code=str(template['boss_code']) if template and template['boss_code'] else f'BOSS-{int(rr["rid"])}'
                c.execute(f'UPDATE {table} SET boss_code=? WHERE rowid=?',(code,int(rr['rid'])))
        duplicate_boss_codes=c.execute('SELECT boss_code FROM boss_templates GROUP BY boss_code HAVING COUNT(*)>1').fetchall()
        for dup in duplicate_boss_codes:
            ids=c.execute('SELECT id FROM boss_templates WHERE boss_code=? ORDER BY id',(dup['boss_code'],)).fetchall()
            for duplicate_row in ids[1:]:
                c.execute('UPDATE boss_templates SET boss_code=? WHERE id=?',(f'BOSS-{int(duplicate_row["id"])}',int(duplicate_row['id'])))
        c.execute('CREATE UNIQUE INDEX IF NOT EXISTS idx_boss_templates_code ON boss_templates(boss_code)')
        # stock limit for custom dragons (NULL/negative = unlimited)
        try:
            cd_cols={r['name'] for r in c.execute('PRAGMA table_info(custom_dragons)')}
            if 'stock' not in cd_cols:
                c.execute('ALTER TABLE custom_dragons ADD COLUMN stock INTEGER NOT NULL DEFAULT -1')
            if 'stock_remaining' not in cd_cols:
                c.execute('ALTER TABLE custom_dragons ADD COLUMN stock_remaining INTEGER NOT NULL DEFAULT -1')
            if 'exclusive' not in cd_cols:
                c.execute('ALTER TABLE custom_dragons ADD COLUMN exclusive INTEGER NOT NULL DEFAULT 0')
            if 'max_level' not in cd_cols:
                c.execute('ALTER TABLE custom_dragons ADD COLUMN max_level INTEGER NOT NULL DEFAULT 2000')
            if 'upgrade_max_cost' not in cd_cols:
                c.execute('ALTER TABLE custom_dragons ADD COLUMN upgrade_max_cost INTEGER NOT NULL DEFAULT 0')
            if 'dragon_code' not in cd_cols:
                c.execute("ALTER TABLE custom_dragons ADD COLUMN dragon_code TEXT NOT NULL DEFAULT ''")
            if 'gift_limit' not in cd_cols:
                c.execute('ALTER TABLE custom_dragons ADD COLUMN gift_limit INTEGER NOT NULL DEFAULT -1')
            if 'gift_remaining' not in cd_cols:
                c.execute('ALTER TABLE custom_dragons ADD COLUMN gift_remaining INTEGER NOT NULL DEFAULT -1')
            for code_row in c.execute("SELECT dragon_key FROM custom_dragons WHERE dragon_code='' OR dragon_code IS NULL").fetchall():
                code='DRG-'+hashlib.sha1(str(code_row['dragon_key']).encode()).hexdigest()[:10].upper()
                c.execute('UPDATE custom_dragons SET dragon_code=? WHERE dragon_key=?',(code,code_row['dragon_key']))
            c.execute('CREATE UNIQUE INDEX IF NOT EXISTS idx_custom_dragons_code ON custom_dragons(dragon_code)')
        except Exception:
            pass
        slot_cols=None
        try:
            for uid_row in c.execute('SELECT user_id FROM players').fetchall():
                c.execute('INSERT OR IGNORE INTO player_slots(user_id,slots) VALUES(?,4)',(uid_row['user_id'],))
        except Exception:
            pass
        # Ring energy + peace treaties + squad extract
        try:
            pcols={r['name'] for r in c.execute('PRAGMA table_info(players)')}
            for col,spec in {
                'ring_energy':'INTEGER NOT NULL DEFAULT 2000',
                'ring_capacity':'INTEGER NOT NULL DEFAULT 2000',
                'ring_updated':'INTEGER NOT NULL DEFAULT 0',
            }.items():
                if col not in pcols:
                    c.execute(f'ALTER TABLE players ADD COLUMN {col} {spec}')
        except Exception:
            pass
        c.execute("CREATE TABLE IF NOT EXISTS peaces(id INTEGER PRIMARY KEY AUTOINCREMENT, user_a INTEGER NOT NULL, user_b INTEGER NOT NULL, penalty INTEGER NOT NULL DEFAULT 0, expires_at INTEGER NOT NULL, active INTEGER NOT NULL DEFAULT 1, created_at INTEGER NOT NULL)")
        c.executescript("""
        CREATE TABLE IF NOT EXISTS art_templates(
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          name TEXT NOT NULL,
          bio TEXT NOT NULL DEFAULT '',
          photo TEXT,
          active INTEGER NOT NULL DEFAULT 1,
          created_at INTEGER NOT NULL,
          art_code TEXT NOT NULL DEFAULT '',
          drop_chance INTEGER NOT NULL DEFAULT 0
        );
        CREATE TABLE IF NOT EXISTS art_owned(
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          user_id INTEGER NOT NULL,
          art_id INTEGER NOT NULL,
          acquired_at INTEGER NOT NULL,
          UNIQUE(user_id, art_id)
        );
        CREATE TABLE IF NOT EXISTS art_drop_claims(
          chat_id INTEGER NOT NULL,message_id INTEGER NOT NULL,user_id INTEGER NOT NULL,art_id INTEGER NOT NULL,claimed_at INTEGER NOT NULL,
          PRIMARY KEY(chat_id,message_id));
        CREATE TABLE IF NOT EXISTS art_market(
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          seller_id INTEGER NOT NULL,
          art_owned_id INTEGER NOT NULL UNIQUE,
          art_id INTEGER NOT NULL,
          price INTEGER NOT NULL,
          created_at INTEGER NOT NULL
        );
        CREATE TABLE IF NOT EXISTS player_profile_art(
          user_id INTEGER PRIMARY KEY,
          art_id INTEGER NOT NULL
        );
        """)
        art_drop_cols={r['name'] for r in c.execute('PRAGMA table_info(art_drop_claims)')}
        if 'claimer_name' not in art_drop_cols:
            c.execute("ALTER TABLE art_drop_claims ADD COLUMN claimer_name TEXT NOT NULL DEFAULT ''")
        panel_cols={r['name'] for r in c.execute('PRAGMA table_info(user_panels)')}
        if 'photo_file_id' not in panel_cols:
            c.execute("ALTER TABLE user_panels ADD COLUMN photo_file_id TEXT NOT NULL DEFAULT ''")
        # Stable art identity: reusing the same owner code restores the same collection item.
        art_cols={r['name'] for r in c.execute('PRAGMA table_info(art_templates)')}
        if 'art_code' not in art_cols:
            c.execute("ALTER TABLE art_templates ADD COLUMN art_code TEXT NOT NULL DEFAULT ''")
        if 'drop_chance' not in art_cols:
            c.execute('ALTER TABLE art_templates ADD COLUMN drop_chance INTEGER NOT NULL DEFAULT 0')
        if 'exclusive' not in art_cols:
            c.execute('ALTER TABLE art_templates ADD COLUMN exclusive INTEGER NOT NULL DEFAULT 0')
        if 'exclusive_owner_id' not in art_cols:
            c.execute('ALTER TABLE art_templates ADD COLUMN exclusive_owner_id INTEGER NOT NULL DEFAULT 0')
        for art_row in c.execute("SELECT id FROM art_templates WHERE art_code='' OR art_code IS NULL").fetchall():
            c.execute('UPDATE art_templates SET art_code=? WHERE id=?',(f'ART-{int(art_row['id'])}',int(art_row['id'])))
        duplicate_codes=c.execute('SELECT art_code FROM art_templates GROUP BY art_code HAVING COUNT(*)>1').fetchall()
        for duplicate in duplicate_codes:
            ids=c.execute('SELECT id FROM art_templates WHERE art_code=? ORDER BY id',(duplicate['art_code'],)).fetchall()
            for duplicate_row in ids[1:]:
                c.execute('UPDATE art_templates SET art_code=? WHERE id=?',(f'ART-{int(duplicate_row['id'])}',int(duplicate_row['id'])))
        c.execute('CREATE UNIQUE INDEX IF NOT EXISTS idx_art_templates_code ON art_templates(art_code)')
        # ensure scheduled kinds for art/boss auto
        for kind, hours in (('art', 24), ('boss', 24)):
            c.execute('INSERT OR IGNORE INTO scheduled_content(kind,interval_hours,enabled,last_sent) VALUES(?,?,0,0)',(kind, hours))
        c.execute("CREATE TABLE IF NOT EXISTS peace_cooldown(user_id INTEGER PRIMARY KEY, until_at INTEGER NOT NULL)")
        try:
            clan_cols={r['name'] for r in c.execute('PRAGMA table_info(clans)')}
            if 'extract_level' not in clan_cols:
                c.execute('ALTER TABLE clans ADD COLUMN extract_level INTEGER NOT NULL DEFAULT 1')
            if 'last_extract' not in clan_cols:
                c.execute('ALTER TABLE clans ADD COLUMN last_extract INTEGER NOT NULL DEFAULT 0')
            if 'max_members' not in clan_cols:
                c.execute('ALTER TABLE clans ADD COLUMN max_members INTEGER NOT NULL DEFAULT 50')
            creation_cols={r['name'] for r in c.execute('PRAGMA table_info(clan_creation_state)')}
            if 'max_members' not in creation_cols:
                c.execute('ALTER TABLE clan_creation_state ADD COLUMN max_members INTEGER NOT NULL DEFAULT 50')
        except Exception:
            pass

        owned_cols={r['name'] for r in c.execute('PRAGMA table_info(dragon_owned)')}
        for col,spec in {'agility':'INTEGER NOT NULL DEFAULT 0','flame':'INTEGER NOT NULL DEFAULT 0','dragon_skin':'INTEGER NOT NULL DEFAULT 0','energy_capacity':'INTEGER NOT NULL DEFAULT 2000'}.items():
            if col not in owned_cols: c.execute(f'ALTER TABLE dragon_owned ADD COLUMN {col} {spec}')
        # Keep a canonical collection row for every legacy active dragon.
        legacy=c.execute("SELECT * FROM players WHERE has_dragon=1 AND dragon_key<>''").fetchall()
        for r in legacy:
            c.execute('''INSERT OR IGNORE INTO dragon_owned(user_id,dragon_key,stage,egg_until,level,xp,power,hp,max_hp,energy,is_active,agility,flame,dragon_skin,energy_capacity)
                         VALUES(?,?,?,?,?,?,?,?,?,?,1,?,?,?,?)''',
                      (r['user_id'],r['dragon_key'],r['dragon_stage'] or 'adult',0,r['level'],r['xp'],r['power'],r['hp'],r['max_hp'],r['energy'],r['agility'],r['flame'],r['dragon_skin'],r['energy_capacity']))
        # Preserve any legacy active egg as an item in the egg collection.
        eggs=c.execute("SELECT user_id,egg_key,egg_until FROM players WHERE egg_key<>''").fetchall()
        for r in eggs:
            c.execute('''INSERT INTO user_eggs(user_id,dragon_key,acquired_at,hatched)
                         SELECT ?,?,?,0 WHERE NOT EXISTS(SELECT 1 FROM user_eggs WHERE user_id=? AND dragon_key=? AND hatched=0)''',
                      (r['user_id'],r['egg_key'],int(time.time()),r['user_id'],r['egg_key']))
        for k in ('explore','lab','shop','bag','eggs','profile','ring','bank'):
            c.execute('INSERT OR IGNORE INTO scheduled_content(kind,interval_hours,enabled,last_sent) VALUES(?,24,0,0)',('unused_'+k,))

        c.execute("UPDATE players SET has_dragon=1 WHERE dragon_key<>'' AND power>0 AND has_dragon=0")
        template_cols = {r['name'] for r in c.execute('PRAGMA table_info(boss_templates)')}
        if 'dialogues' not in template_cols: c.execute("ALTER TABLE boss_templates ADD COLUMN dialogues TEXT NOT NULL DEFAULT '[]'")
        event_cols = {r['name'] for r in c.execute('PRAGMA table_info(boss_events)')}
        if 'dialogues' not in event_cols: c.execute("ALTER TABLE boss_events ADD COLUMN dialogues TEXT NOT NULL DEFAULT '[]'")
        # Keep legacy tables/settings during migrations and backup restores.
        # Unused legacy data is harmless; dropping it would make full recovery impossible.
        # IMPORTANT: never delete a player's dragon/egg/asset because a template is missing.
        # Template catalog cleanup must not erase ownership; dragon_meta() has a safe fallback.
        c.execute("INSERT OR IGNORE INTO settings(key,value) VALUES('ownership_preservation_v1','1')")
        # Reconcile the legacy active-player row from the durable ownership collection.
        for owned_user in c.execute("SELECT DISTINCT user_id FROM dragon_owned WHERE stage IN ('baby','adult')").fetchall():
            uid=int(owned_user['user_id'])
            player=c.execute('SELECT has_dragon,dragon_key,dragon_stage FROM players WHERE user_id=?',(uid,)).fetchone()
            if player and (not int(player['has_dragon'] or 0) or not player['dragon_key']):
                active=c.execute("SELECT * FROM dragon_owned WHERE user_id=? AND stage IN ('baby','adult') ORDER BY is_active DESC, level DESC, rowid DESC LIMIT 1",(uid,)).fetchone()
                if active:
                    c.execute("UPDATE dragon_owned SET is_active=0 WHERE user_id=?",(uid,))
                    c.execute("UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?",(uid,active['dragon_key'],active['stage']))
                    c.execute("UPDATE players SET has_dragon=1,dragon_key=?,dragon_name=?,dragon_stage=?,power=?,hp=?,max_hp=?,level=?,xp=?,energy=?,agility=?,flame=?,dragon_skin=?,energy_capacity=? WHERE user_id=?",
                              (active['dragon_key'],str(active['dragon_key']),active['stage'],active['power'],active['hp'],active['max_hp'],active['level'],active['xp'],active['energy'],active['agility'],active['flame'],active['dragon_skin'],active['energy_capacity'],uid))

OWNER_PERMISSION_LABELS = {
    'boss':'🐦‍🔥 باس‌ها', 'dragon':'🐉 مدیریت اژدهاها', 'custom':'➕ ساخت اژدها',
    'exclusive':'⭐ اژدهای اختصاصی', 'give':'🎁 دادن اژدها/باس', 'explore':'🧭 کاوش',
    'group':'👥 گروه‌ها', 'start':'🚀 استارت و راهنما', 'force_join':'🔐 جوین اجباری',
    'broadcast':'📣 پیام همگانی', 'banner':'🗂 بنرها', 'audit':'🧾 گزارش‌ها',
    'dialogue':'🎭 دیالوگ‌ها', 'entity':'🛠 موجودات', 'panel':'🖼 عکس پنل',
    'button':'🔘 دکمه‌ها', 'shop':'🏪 فروشگاه', 'egg':'🥚 تخم', 'upgrade':'⬆️ ارتقا',
    'art':'🖼 آرت‌ها', 'gift':'🎁 کد هدیه', 'ban':'🚫 بن و آنبن',
    'player':'👤 بازیکن‌ها', 'asset':'➕➖ دارایی بازیکن'
}

def is_main_owner(user_or_id):
    try:
        uid=int(getattr(user_or_id,'id',user_or_id))
        return uid == int(OWNER_ID)
    except Exception:
        return False

def get_owner_ids():
    ids=set(OWNER_IDS)
    ids.add(int(OWNER_ID))
    raw=get_setting('owner_ids')
    if raw:
        try: ids.update(int(x) for x in json.loads(raw))
        except Exception: pass
    revoked=get_setting('owner_revoked_ids')
    if revoked:
        try: ids.difference_update(int(x) for x in json.loads(revoked))
        except Exception: pass
    ids.add(int(OWNER_ID))
    return ids

def get_owner_permissions(uid):
    if is_main_owner(uid): return set(OWNER_PERMISSION_LABELS) | {'all'}
    raw=get_setting('owner_permissions')
    try:
        data=json.loads(raw or '{}')
        return set(data.get(str(int(uid)),[]))
    except Exception:
        return set()

def owner_permission_for_action(action):
    if action in ('owner_home','owner_cancel'): return ''
    if action in ('owner_admins','owner_add_admin_prompt','owner_backup','owner_backup_send','owner_backup_import','owner_bot_toggle') or action.startswith(('owner_manage_','owner_perm_','owner_remove_admin_')):
        return '__main__'
    prefixes=(
      ('owner_boss','boss'),('owner_schedule_','boss'),('owner_dragon','dragon'),('owner_fusion_','custom'),('owner_custom_','custom'),
      ('owner_exclusive_list','exclusive'),('owner_exclusive_dragon','exclusive'),('owner_give_','give'),('owner_explore','explore'),
      ('owner_group','group'),('owner_start','start'),('owner_help','start'),('owner_welcome','start'),
      ('owner_force_join','force_join'),('owner_fj_','force_join'),('owner_broadcast','broadcast'),
      ('owner_banner','banner'),('owner_audit','__main__'),('owner_dialogue','dialogue'),
      ('owner_entity','entity'),('owner_panel','panel'),('owner_buttons','button'),
      ('owner_shop','shop'),('owner_weapon_','shop'),('owner_ice_','shop'),('owner_black_magic_','shop'),('owner_egg','egg'),('owner_upgrade','upgrade'),
      ('owner_art','art'),('owner_created_item_codes','art'),('owner_item_code_','art'),('owner_set_level','player'),('owner_pick_users_','player'),('owner_pick_user_','player'),('owner_grant_item_','give'),('owner_gift','gift'),('owner_ban','ban'),('owner_unban','ban'),
      ('owner_player_unban_','ban'),('owner_player_ban_','ban'),('owner_player','player'),('owner_add','asset'),('owner_remove','asset'),
    )
    for prefix,key in prefixes:
        if action.startswith(prefix): return key
    return '__main__'

def owner_can_action(user_id, action):
    if is_main_owner(user_id): return True
    if int(user_id) not in get_owner_ids(): return False
    key=owner_permission_for_action(str(action))
    if not key: return True
    if key=='__main__': return False
    perms=get_owner_permissions(user_id)
    return 'all' in perms or key in perms

def owner_flow_permission(flow):
    f=str(flow or '')
    mapping=(
      ('owner_boss','boss'),('owner_schedule_','boss'),('boss_','boss'),('owner_fusion_','custom'),('custom_dragon','custom'),('exclusive_dragon','exclusive'),
      ('owner_give','give'),('give_','give'),('explore_','explore'),('start_','start'),
      ('force_join','force_join'),('group_','group'),('broadcast_','broadcast'),('schedule_','boss'),
      ('welcome_','start'),('panel_','panel'),('shop_','shop'),('weapon_cfg_','shop'),('black_magic_cfg_','shop'),('egg_','egg'),('upgrade_','upgrade'),('button_','button'),
      ('art_','art'),('gift_','gift'),('ban','ban'),('unban','ban'),
      ('owner_player','player'),('owner_set_level','player'),('owner_created_item_code_lookup','art'),('player_','player'),('owner_add','asset'),('owner_remove','asset'),
      ('dragon_dialogues','dialogue'),('dialogue','dialogue'),('entity_','entity'),
    )
    for prefix,key in mapping:
        if f.startswith(prefix): return key
    return '__main__'

def owner_can_flow(user_id, flow):
    if is_main_owner(user_id): return True
    key=owner_flow_permission(flow)
    return key!='__main__' and (key in get_owner_permissions(user_id) or 'all' in get_owner_permissions(user_id))

def is_owner_id(user_id):
    try: return int(user_id) in get_owner_ids()
    except Exception: return False

def is_owner(user):
    return bool(user and is_owner_id(user.id))


def player_for(user):
    # Be resilient to legacy databases containing a conflicting username/unique index.
    display_name = (getattr(user, 'full_name', None) or getattr(user, 'username', None) or f'Player {user.id}')
    username = getattr(user, 'username', None) or display_name
    with db() as c:
        row = c.execute('SELECT * FROM players WHERE user_id=?', (user.id,)).fetchone()
        if row is None:
            try:
                c.execute('INSERT INTO players(user_id,username,display_name,coins,energy,energy_capacity) VALUES(?,?,?,?,?,?)',
                          (user.id, username, display_name, 500, 2000, 2000))
            except sqlite3.IntegrityError:
                # Older schemas may enforce username uniqueness. Preserve the visible name
                # separately and use a guaranteed per-user fallback username.
                safe_username = f'user_{user.id}'
                c.execute('INSERT OR IGNORE INTO players(user_id,username,display_name,coins,energy,energy_capacity) VALUES(?,?,?,?,?,?)',
                          (user.id, safe_username, display_name, 500, 2000, 2000))
        else:
            try:
                c.execute('UPDATE players SET username=?,display_name=? WHERE user_id=?',
                          (username, display_name, user.id))
            except sqlite3.IntegrityError:
                c.execute('UPDATE players SET display_name=? WHERE user_id=?', (display_name, user.id))
        row = c.execute('SELECT * FROM players WHERE user_id=?', (user.id,)).fetchone()
        if row is None:
            # Last-resort recovery for unusual legacy constraints; never return None.
            c.execute('INSERT OR IGNORE INTO players(user_id,username,display_name) VALUES(?,?,?)',
                      (user.id, f'user_{user.id}', display_name))
            row = c.execute('SELECT * FROM players WHERE user_id=?', (user.id,)).fetchone()
        if row is None:
            raise RuntimeError(f'Could not create player row for Telegram user {user.id}; inspect legacy players table constraints')
        p = dict(row)
    now=int(time.time())
    if int(p.get('sleep_started',0) or 0) and int(p.get('sleep_until',0) or 0):
        elapsed=max(0,now-int(p['sleep_started']))
        cap=max(1,int(p.get('energy_capacity',2000)))
        start_energy=max(0,min(cap,int(p.get('sleep_energy_start',p['energy']))))
        duration=max(1, int(((cap-start_energy)*3600 + cap-1)//cap))
        gained=int((cap-start_energy)*min(duration,elapsed)/duration)
        energy=min(cap,start_energy+gained)
        if energy!=int(p['energy']): update_player(user.id,energy=energy)
        if elapsed>=duration:
            update_player(user.id,energy=cap,sleep_started=0,sleep_until=0,sleep_energy_start=0)
        with db() as c: p=dict(c.execute('SELECT * FROM players WHERE user_id=?',(user.id,)).fetchone())
    if p['dead_until'] and p['dead_until'] <= now:
        update_player(user.id, hp=p['max_hp'], dead_until=0)
        p['hp'], p['dead_until'] = p['max_hp'], 0
    if p['egg_until'] and p['egg_until'] <= int(time.time()) and p['egg_key']:
        hatch_egg(user.id)
        with db() as c: p = dict(c.execute('SELECT * FROM players WHERE user_id=?',(user.id,)).fetchone())
    # Reconcile the legacy active-player row with the durable dragon collection.
    # This also repairs the intermittent "dragon disappeared" case where players still
    # has the dragon but its dragon_owned row or active flag is missing.
    try:
        stage = str(p.get('dragon_stage') or '')
        has_active = int(p.get('has_dragon') or 0)==1 and bool(p.get('dragon_key')) and stage in ('baby','adult')
        broken = (int(p.get('has_dragon') or 0) != 1) or (not p.get('dragon_key')) or (stage not in ('baby','adult','egg',''))
        collection_drift=False
        if has_active:
            with db() as c:
                owned_state=c.execute('SELECT is_active FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,p['dragon_key'],stage)).fetchone()
                active_count=int(c.execute("SELECT COUNT(*) FROM dragon_owned WHERE user_id=? AND is_active=1 AND stage IN ('baby','adult')",(user.id,)).fetchone()[0])
            collection_drift=(not owned_state) or int(owned_state['is_active'] or 0)!=1 or active_count!=1
        if broken or collection_drift or (int(p.get('has_dragon') or 0)==1 and int(p.get('power') or 0)<=0 and stage in ('baby','adult')):
            fixed = ensure_battle_dragon(user.id)
            if fixed:
                p = fixed
    except Exception as exc:
        log.warning('Dragon ownership reconciliation failed for %s: %s',user.id,exc)
    return p

def update_player(uid, **fields):
    allowed = {'username','dragon_key','dragon_name','level','xp','power','hp','max_hp','energy','coins','bank','wins','diamonds','agility','flame','dragon_skin','energy_capacity','pvp_score','pvp_level','dead_until','last_attack','sleep_started','sleep_until','sleep_energy_start','has_dragon','dragon_stage','egg_key','egg_until'}
    fields = {k:v for k,v in fields.items() if k in allowed}
    if fields:
        with db() as c:
            c.execute('UPDATE players SET '+','.join(f'{k}=?' for k in fields)+' WHERE user_id=?',(*fields.values(),uid))
            if 'energy' in fields and int(fields['energy'])>0:
                c.execute("INSERT INTO settings(key,value) VALUES(?,'0') ON CONFLICT(key) DO UPDATE SET value='0'",(f'energy_zero_warned_{int(uid)}',))
            mirror={k:v for k,v in fields.items() if k in ('level','xp','power','hp','max_hp','energy','agility','flame','dragon_skin','energy_capacity')}
            if mirror:
                c.execute('UPDATE dragon_owned SET '+','.join(f'{k}=?' for k in mirror)+' WHERE user_id=? AND is_active=1',(*mirror.values(),uid))

def add_item(uid, item, amount=1):
    with db() as c:
        c.execute('INSERT INTO inventory(user_id,item,amount) VALUES(?,?,?) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+excluded.amount',(uid,item,amount))

def get_setting(key):
    with db() as c:
        r=c.execute('SELECT value FROM settings WHERE key=?',(key,)).fetchone()
        return r['value'] if r else None

def pvp_hit_reward_bounds():
    raw_min=get_setting('pvp_hit_reward_min')
    raw_max=get_setting('pvp_hit_reward_max')
    try: reward_min=int(raw_min) if raw_min is not None else 60
    except (TypeError,ValueError): reward_min=60
    try: reward_max=int(raw_max) if raw_max is not None else 80
    except (TypeError,ValueError): reward_max=80
    reward_min=max(0,min(1000000,reward_min))
    reward_max=max(reward_min,min(1000000,reward_max))
    return reward_min,reward_max

def owner_state(user_id):
    with db() as c:
        row=c.execute('SELECT flow,payload FROM owner_state WHERE user_id=?',(user_id,)).fetchone()
    if not row: return '', {}
    try: payload=json.loads(row['payload'] or '{}')
    except Exception: payload={}
    return row['flow'], payload

def set_owner_state(user_id, flow=None, reset=False, **values):
    old_flow, payload = owner_state(user_id)
    if reset:
        payload = {}
    else:
        # copy so we never mutate shared refs
        payload = dict(payload or {})
    if flow is None:
        flow = old_flow or ''
    else:
        flow = str(flow)
    payload.update(values)
    with db() as c:
        c.execute(
            'INSERT INTO owner_state(user_id,flow,payload) VALUES(?,?,?) '
            'ON CONFLICT(user_id) DO UPDATE SET flow=excluded.flow,payload=excluded.payload',
            (int(user_id), flow, json.dumps(payload, ensure_ascii=False))
        )

def clear_owner_state(user_id):
    """Fully drop any mid-flow owner wizard so the next action starts clean."""
    with db() as c:
        c.execute('DELETE FROM owner_state WHERE user_id=?', (int(user_id),))
        # also drop stale one-shot keys that can confuse later flows
        c.execute("DELETE FROM settings WHERE key LIKE ?", (f'boss_choice_{int(user_id)}_%',))


def user_cb(uid, action):
    raw=f"u:{uid}:{action}"
    if len(raw.encode('utf-8'))<=64:
        return raw
    token=hashlib.sha256(f'{uid}|{action}'.encode()).hexdigest()[:16]
    with db() as c:
        c.execute('INSERT INTO callback_tokens(token,user_id,action,created_at) VALUES(?,?,?,?) ON CONFLICT(token) DO UPDATE SET user_id=excluded.user_id,action=excluded.action,created_at=excluded.created_at',
                  (token,int(uid),str(action),int(time.time())))
    return f't:{uid}:{token}'

def leaderboard_text(kind, chat_id=None, scope='global'):
    labels = {'level': '⭐ سطح بازیکن', 'coins': '🪙 ثروت کیف پول', 'rarity': '🐉 کمیابی اژدها', 'power': '⚔️ قدرت'}
    with db() as c:
        if scope == 'group' and chat_id:
            # players seen interacting - approximate via recent activity: all players for now filtered if we had chat map; use all with has_dragon
            rows_q = "SELECT user_id,username,display_name,level,xp,dragon_name,dragon_key,coins,bank,power,(SELECT d.level FROM dragon_owned d WHERE d.user_id=players.user_id AND d.is_active=1 LIMIT 1) AS dragon_level FROM players WHERE has_dragon=1"
        else:
            rows_q = "SELECT user_id,username,display_name,level,xp,dragon_name,dragon_key,coins,bank,power,(SELECT d.level FROM dragon_owned d WHERE d.user_id=players.user_id AND d.is_active=1 LIMIT 1) AS dragon_level FROM players WHERE has_dragon=1"
        if kind == 'level':
            rows = c.execute(rows_q + " ORDER BY level DESC,xp DESC LIMIT 10").fetchall()
        elif kind == 'coins':
            rows = c.execute("SELECT user_id,username,display_name,coins,bank FROM players ORDER BY (coins+bank) DESC LIMIT 10").fetchall()
        elif kind == 'power':
            rows = c.execute(rows_q + " ORDER BY power DESC,level DESC LIMIT 10").fetchall()
        else:
            rows = c.execute(rows_q).fetchall()
            rarity_order = {'Legendary': 3, 'Epic': 2, 'Rare': 1, 'Common': 0, 'Fusion': 4}
            rows = sorted(rows, key=lambda r: (rarity_order.get(dragon_meta(r['dragon_key']).get('rarity', 'Common'), 0), int(r['level'] or 1)), reverse=True)[:10]
    if not rows:
        return f"🏆 <b>{labels.get(kind,'برترین‌ها')}</b>\nهنوز بازیکنی برای رتبه‌بندی ثبت نشده است."
    medals = ['🥇', '🥈', '🥉']
    lines=[]
    for i,r in enumerate(rows,1):
        mark = medals[i-1] if i<=3 else f'<b>{i}.</b>'
        uname = r['username'] or r['display_name'] or str(r['user_id'])
        # mention by id
        name = f'<a href="tg://user?id={int(r["user_id"])}">{html.escape(str(r["display_name"] or uname))}</a>'
        if kind == 'level':
            title=title_text(r['level'])
            detail = f"سطح بازیکن <b>{int(r['level'])}</b> · سطح اژدها <b>{int(r['dragon_level'] or 1)}</b> · {html.escape(title)} · {html.escape(r['dragon_name'] or '')}"
        elif kind == 'coins':
            detail = f"مجموع دارایی <b>{int(r['coins'])+int(r['bank']):,}</b> 🪙"
        elif kind == 'power':
            detail = f"قدرت <b>{int(r['power'] or 0):,}</b> · سطح بازیکن {int(r['level'] or 1)} · سطح اژدها {int(r['dragon_level'] or 1)}"
        else:
            rarity=dragon_meta(r['dragon_key']).get('rarity','نامشخص')
            detail=f"{html.escape(r['dragon_name'] or 'اژدها')} · <b>{html.escape(rarity)}</b> · سطح بازیکن {int(r['level'])} · سطح اژدها {int(r['dragon_level'] or 1)}"
        lines.append(f'{mark} {name}\n   ↳ {detail}')
    scope_label = 'این گروه' if scope=='group' else 'جهانی'
    return f"🏆 <b>برترین 10 نفر | {labels.get(kind,kind)} | {scope_label}</b>\n\n"+'\n'.join(lines)

def leaderboard_keyboard(uid, scope='global'):
    return InlineKeyboardMarkup([
        [InlineKeyboardButton('🌐 جهانی',callback_data=user_cb(uid,'rank_scope_global')),
         InlineKeyboardButton('💬 این گروه',callback_data=user_cb(uid,'rank_scope_group'))],
        [InlineKeyboardButton('⭐ سطح',callback_data=user_cb(uid,'rank_level')),
         InlineKeyboardButton('🪙 پول',callback_data=user_cb(uid,'rank_coins'))],
        [InlineKeyboardButton('🐉 کمیابی',callback_data=user_cb(uid,'rank_rarity')),
         InlineKeyboardButton('⚔️ قدرت',callback_data=user_cb(uid,'rank_power'))],
        [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]
    ])

def bank_keyboard(uid):
    return InlineKeyboardMarkup([
        [InlineKeyboardButton('🪙 گذاشتن دلخواه',callback_data=user_cb(uid,'bank_deposit'))],
        [InlineKeyboardButton('🪙 برداشتن دلخواه',callback_data=user_cb(uid,'bank_withdraw'))],
        [InlineKeyboardButton('گذاشتن 25%',callback_data=user_cb(uid,'bank_put_25')),InlineKeyboardButton('گذاشتن 50%',callback_data=user_cb(uid,'bank_put_50')),InlineKeyboardButton('گذاشتن 100%',callback_data=user_cb(uid,'bank_put_100'))],
        [InlineKeyboardButton('برداشتن 25%',callback_data=user_cb(uid,'bank_take_25')),InlineKeyboardButton('برداشتن 50%',callback_data=user_cb(uid,'bank_take_50')),InlineKeyboardButton('برداشتن 100%',callback_data=user_cb(uid,'bank_take_100'))],
        [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]
    ])

MAIN_BUTTONS = [
    [('explore','🧭 کاوشگری'),('shop','بازارچه 🪙')],
    [('bag','📯 تجهیزگاه'),('eggs','🥚 تخم‌ها + اژدهایان')],
    [('profile','🐉 اژدهای من'),('rest','استراحتگاه')],
    [('clans','🏰 قبیله'),('my_bosses','🐦‍🔥 باس من')],
    [('arts','🖼 آرت'),('bank','صندوقچه 🪙')],
    [('titles','🏅 لقب‌ها')]
]

def main_keyboard(uid):
    with db() as c:
        settings={r['key']:r['value'] for r in c.execute("SELECT key,value FROM settings WHERE key LIKE 'button_label_%' OR key LIKE 'button_hidden_%'").fetchall()}
    rows=[]
    for group in MAIN_BUTTONS:
        row=[]
        for action,default_label in group:
            if settings.get('button_hidden_'+action,'0')=='1': continue
            label=settings.get('button_label_'+action) or default_label
            row.append(InlineKeyboardButton(label[:60],callback_data=user_cb(uid,action)))
        if row: rows.append(row)
    return InlineKeyboardMarkup(rows)

def back_keyboard(uid):
    return InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]])

CLAN_MISSIONS = [
    ('explore', '🧭 انجام 3 کاوش', 3),
    ('pvp', '⚔️ 2 نبرد با بازیکن', 2),
    ('boss', '🐦‍🔥 3 حمله به باس', 3),
    ('rest', '🔋 2 بار بازیابی انرژی', 2),
    ('win', '🏆 1 پیروزی در نبرد', 1),
]

def clan_period():
    # Missions refresh every 5 hours (Tehran offset)
    t = int(time.time() + 3.5 * 3600)
    return str(t // (5 * 3600))


def clan_day():
    # Daily reset follows Tehran time, matching the game's Persian audience.
    return time.strftime('%Y-%m-%d', time.gmtime(time.time() + 3.5 * 3600))

def get_user_clan(uid):
    with db() as c:
        return c.execute('SELECT c.* FROM clans c JOIN clan_members m ON m.clan_id=c.id WHERE m.user_id=?',(uid,)).fetchone()

def ensure_clan_missions(clan_id, day=None):
    day = day or clan_period()
    with db() as c:
        for key, title, target in CLAN_MISSIONS:
            c.execute('INSERT OR IGNORE INTO clan_daily_missions(clan_id,day,mission_key,progress,target,completed) VALUES(?,?,?,0,?,0)',(clan_id,day,key,target))

def clan_progress(uid, mission_key, amount=1):
    clan = get_user_clan(uid)
    if not clan: return
    day = clan_period(); ensure_clan_missions(clan['id'], day)
    with db() as c:
        c.execute('UPDATE clan_daily_missions SET progress=min(target,progress+?), completed=CASE WHEN min(target,progress+?)>=target THEN 1 ELSE 0 END WHERE clan_id=? AND day=? AND mission_key=?',
                  (amount,amount,clan['id'],day,mission_key))
        rows = c.execute('SELECT completed FROM clan_daily_missions WHERE clan_id=? AND day=?',(clan['id'],day)).fetchall()
        if len(rows)==5 and all(r['completed'] for r in rows):
            paid=c.execute('SELECT 1 FROM clan_reward_log WHERE clan_id=? AND day=?',(clan['id'],day)).fetchone()
            if not paid:
                members=c.execute('SELECT user_id FROM clan_members WHERE clan_id=? ORDER BY joined_at,user_id',(clan['id'],)).fetchall()
                if members:
                    pool_coins=1000 + clan['treasury_coins']
                    each_coins, rem_coins=divmod(pool_coins,len(members))
                    for m in members:
                        c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(each_coins,m['user_id']))
                    c.execute('UPDATE clans SET treasury_coins=? WHERE id=?',(rem_coins,clan['id']))
                    c.execute('INSERT INTO clan_reward_log(clan_id,day,coins,paid_at) VALUES(?,?,?,?)',(clan['id'],day,pool_coins,int(time.time())))

def clan_list_keyboard(uid, page=0):
    own=get_user_clan(uid)
    buttons=[]
    if own:
        buttons.append([InlineKeyboardButton('🏰 '+own['name'],callback_data=user_cb(uid,f'clan_view_{own["id"]}'))])
    buttons.append([InlineKeyboardButton('➕ ساخت قبیله',callback_data=user_cb(uid,'clan_create'))])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))])
    return InlineKeyboardMarkup(buttons), (1 if own else 0)

async def show_clan_list(q, uid, page=0):
    own=get_user_clan(uid)
    if own:
        await show_clan_profile(q,uid,int(own['id']))
        return
    kb,_=clan_list_keyboard(uid,page)
    await edit_panel(q,'🏰 <b>قبیله</b>\nقبیله‌ها در فهرست عمومی نمایش داده نمی‌شوند؛ فقط با دعوت مستقیم می‌توانی عضو شوی.',kb,parse_mode='HTML')


async def show_clan_preview(q, uid, clan_id):
    with db() as c:
        invited=c.execute("SELECT 1 FROM clan_invites WHERE clan_id=? AND invitee_id=? AND status='pending'",(clan_id,uid)).fetchone()
    if not invited:
        await edit_panel(q,'این قبیله عمومی نیست؛ فقط با دعوت مستقیم می‌توانی وارد آن شوی.',back_keyboard(uid)); return
    with db() as c:
        clan=c.execute('SELECT * FROM clans WHERE id=?',(clan_id,)).fetchone()
        count=c.execute('SELECT COUNT(*) n FROM clan_members WHERE clan_id=?',(clan_id,)).fetchone()['n'] if clan else 0
    if not clan:
        await edit_panel(q,'این قبیله دیگر وجود ندارد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'clans'))]])); return
    own=get_user_clan(uid)
    buttons=[]
    if own and own['id']==clan_id:
        buttons.append([InlineKeyboardButton('📋 مأموریت‌های روزانه',callback_data=user_cb(uid,f'clan_missions_{clan_id}'))])
        buttons.append([InlineKeyboardButton('🚪 ترک قبیله',callback_data=user_cb(uid,f'clan_leave_{clan_id}'))])
    elif own:
        buttons.append([InlineKeyboardButton('⚠️ ابتدا باید قبیله فعلی را ترک کنی',callback_data=user_cb(uid,'clans'))])
    else:
        buttons.append([InlineKeyboardButton('🔒 عضویت فقط با دعوت',callback_data=user_cb(uid,'clans'))])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'clans'))])
    bio_line=(f'📝 {html.escape(clan["bio"])}\n' if (clan['bio'] or '').strip() else '')
    text=f'<b>🏰 {html.escape(clan["name"])}</b>\n<blockquote>{bio_line}👥 تعداد اعضا: {count}</blockquote>'
    if clan['photo_file_id']:
        try:
            from telegram import InputMediaPhoto
            if q.message.photo:
                await q.edit_message_media(media=InputMediaPhoto(clan['photo_file_id'],caption=text,parse_mode='HTML'),reply_markup=InlineKeyboardMarkup(buttons))
            else:
                await q.message.reply_photo(clan['photo_file_id'],caption=text,parse_mode='HTML',reply_markup=InlineKeyboardMarkup(buttons))
        except Exception: await edit_panel(q,text,InlineKeyboardMarkup(buttons),parse_mode='HTML')
    else: await edit_panel(q,text,InlineKeyboardMarkup(buttons),parse_mode='HTML')

async def show_clan_profile(q, uid, clan_id):
    with db() as c:
        clan=c.execute('SELECT * FROM clans WHERE id=?',(clan_id,)).fetchone()
        members=c.execute('SELECT user_id,username FROM clan_members WHERE clan_id=? ORDER BY joined_at',(clan_id,)).fetchall()
    if not clan: await show_clan_list(q,uid); return
    enriched=[]
    with db() as c:
        for m in members:
            pr=c.execute('SELECT level,coins,bank,(SELECT d.level FROM dragon_owned d WHERE d.user_id=players.user_id AND d.is_active=1 LIMIT 1) AS dragon_level FROM players WHERE user_id=?',(m['user_id'],)).fetchone()
            lvl=int(pr['level'] or 1) if pr else 1
            dragon_lvl=int(pr['dragon_level'] or 1) if pr else 1
            wealth=int((pr['coins'] or 0)+(pr['bank'] or 0)) if pr else 0
            enriched.append((lvl,dragon_lvl,wealth,m))
    enriched.sort(key=lambda x:(-x[0],-x[1]))
    lines=[]; medals=['🥇','🥈','🥉']
    for i,(lvl,dragon_lvl,wealth,m) in enumerate(enriched):
        mark=medals[i] if i<3 else '•'
        member_name=html.escape(m['username'] or str(m['user_id']))
        mention=f'<a href="tg://user?id={int(m["user_id"])}">{member_name}</a>'
        lines.append(f'{mark} {mention} — سطح بازیکن <b>{lvl}</b> | سطح اژدها <b>{dragon_lvl}</b> | 🪙 <b>{wealth:,}</b>')
    owner_name=next((m['username'] for m in members if int(m['user_id'])==int(clan['owner_id'])),str(clan['owner_id']))
    lvl=int(clan['extract_level'] if 'extract_level' in clan.keys() and clan['extract_level'] else 1)
    daily=squad_daily_extract(lvl)
    bio_line=(f'📝 {html.escape(clan["bio"])}\n' if (clan['bio'] or '').strip() else '')
    text=(f'<b>🏰 {html.escape(clan["name"])}</b>\n'
          f'<b>سرزمین اژدها سواران</b>\n'
          f'{bio_line}'
          f'👥 هم‌قبیله‌ای‌ها: <b>{len(members)}/{int(clan["max_members"] or 50)}</b>\n'
          f'👑 رییس: <b>{html.escape(owner_name)}</b>\n'
          f'⛏️ استخراج: <b>{daily:,}</b> سکه در روز (سطح {lvl}/20{" (Max)" if lvl>=20 else ""})\n\n'
          f'<b>👥 هم‌قبیله‌ای‌ها</b>\n'+'\n'.join(lines))
    is_owner_clan=int(clan['owner_id'])==int(uid)
    rows=[[InlineKeyboardButton('⬆️ ارتقا حد استخراج',callback_data=user_cb(uid,f'clan_upgrade_{clan_id}'))],
          [InlineKeyboardButton('📋 مأموریت‌ها',callback_data=user_cb(uid,f'clan_missions_{clan_id}'))]]
    if is_owner_clan:
        rows.append([InlineKeyboardButton('💰 برداشت',callback_data=user_cb(uid,f'clan_extract_{clan_id}'))])
        rows.append([InlineKeyboardButton('✉️ دعوت عضو',callback_data=user_cb(uid,f'clan_invite_{clan_id}'))])
    rows.append([InlineKeyboardButton('🚪 ترک قبیله',callback_data=user_cb(uid,f'clan_leave_{clan_id}'))])
    rows.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'clans'))])
    kb=InlineKeyboardMarkup(rows)
    if clan['photo_file_id']:
        try:
            from telegram import InputMediaPhoto
            if q.message.photo: await q.edit_message_media(media=InputMediaPhoto(clan['photo_file_id'],caption=text,parse_mode='HTML'),reply_markup=kb)
            else: await q.message.reply_photo(clan['photo_file_id'],caption=text,parse_mode='HTML',reply_markup=kb)
        except Exception: await edit_panel(q,text,kb,parse_mode='HTML')
    else: await edit_panel(q,text,kb,parse_mode='HTML')


async def send_clan_profile_message(target,uid,clan_id):
    with db() as c:
        clan=c.execute('SELECT * FROM clans WHERE id=?',(int(clan_id),)).fetchone()
        members=c.execute('SELECT user_id,username FROM clan_members WHERE clan_id=? ORDER BY joined_at',(int(clan_id),)).fetchall()
    if not clan:
        await target.reply_text('این قبیله پیدا نشد.'); return
    enriched=[]
    with db() as c:
        for m in members:
            pr=c.execute('SELECT level,coins,bank FROM players WHERE user_id=?',(m['user_id'],)).fetchone()
            lvl=int(pr['level'] or 1) if pr else 1; wealth=int((pr['coins'] or 0)+(pr['bank'] or 0)) if pr else 0
            enriched.append((lvl,wealth,m))
    enriched.sort(key=lambda x:(-x[0],-x[1])); medals=['🥇','🥈','🥉']; lines=[]
    for i,(lvl,wealth,m) in enumerate(enriched):
        mark=medals[i] if i<3 else '•'; nm=html.escape(m['username'] or str(m['user_id']))
        lines.append(f'{mark} <a href="tg://user?id={int(m["user_id"])}">{nm}</a> — سطح <b>{lvl}</b> | 🪙 <b>{wealth:,}</b>')
    owner_name=next((m['username'] for m in members if int(m['user_id'])==int(clan['owner_id'])),str(clan['owner_id']))
    lvl=int(clan['extract_level'] if 'extract_level' in clan.keys() and clan['extract_level'] else 1)
    bio_line=f'📝 {html.escape(clan["bio"])}\n' if (clan['bio'] or '').strip() else ''
    body=(f'<b>🏰 {html.escape(clan["name"])}</b>\n<b>سرزمین اژدها سواران</b>\n{bio_line}'
          f'👥 هم‌قبیله‌ای‌ها: <b>{len(members)}/{int(clan["max_members"] or 50)}</b>\n'
          f'👑 رییس: <b>{html.escape(owner_name)}</b>\n'
          f'⛏️ استخراج: <b>{squad_daily_extract(lvl):,}</b> سکه در روز (سطح {lvl}/20{" (Max)" if lvl>=20 else ""})\n\n'
          f'<b>👥 هم‌قبیله‌ای‌ها</b>\n'+'\n'.join(lines))
    is_owner=int(clan['owner_id'])==int(uid)
    rows=[[InlineKeyboardButton('⬆️ ارتقا حد استخراج',callback_data=user_cb(uid,f'clan_upgrade_{clan_id}'))],
          [InlineKeyboardButton('📋 مأموریت‌ها',callback_data=user_cb(uid,f'clan_missions_{clan_id}'))]]
    if is_owner:
        rows.append([InlineKeyboardButton('💰 برداشت',callback_data=user_cb(uid,f'clan_extract_{clan_id}'))])
        rows.append([InlineKeyboardButton('✉️ دعوت عضو',callback_data=user_cb(uid,f'clan_invite_{clan_id}'))])
    rows.append([InlineKeyboardButton('🚪 ترک قبیله',callback_data=user_cb(uid,f'clan_leave_{clan_id}'))])
    rows.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'clans'))])
    kb=InlineKeyboardMarkup(rows)
    if clan['photo_file_id']:
        try: await reply_asset(target,clan['photo_file_id'],caption=body,parse_mode='HTML',reply_markup=kb)
        except Exception: await target.reply_text(body,parse_mode='HTML',reply_markup=kb)
    else: await target.reply_text(body,parse_mode='HTML',reply_markup=kb)

async def show_clan_missions(q, uid, clan_id):
    own=get_user_clan(uid)
    if not own or own['id']!=clan_id:
        await edit_panel(q,'این بخش فقط برای اعضای همان قبیله است.',back_keyboard(uid)); return
    day=clan_period(); ensure_clan_missions(clan_id,day)
    with db() as c:
        rows=c.execute('SELECT mission_key,progress,target,completed FROM clan_daily_missions WHERE clan_id=? AND day=?',(clan_id,day)).fetchall()
        reward=c.execute('SELECT 1 FROM clan_reward_log WHERE clan_id=? AND day=?',(clan_id,day)).fetchone()
        count=c.execute('SELECT COUNT(*) n FROM clan_members WHERE clan_id=?',(clan_id,)).fetchone()['n']
    done=sum(1 for r in rows if r['completed']); bar='🟩'*done+'⬜'*(5-done)
    labels={k:t for k,t,_ in CLAN_MISSIONS}
    lines=[]
    for r in rows:
        mark='✅' if r['completed'] else '▫️'
        lines.append(f'{mark} {labels[r["mission_key"]]} — {r["progress"]}/{r["target"]}')
    text=f'<b>📋 مأموریت‌های روزانه قبیله</b>\n{bar} {done}/5\n\n'+'\n'.join(lines)
    if reward: text+='\n\n🎉 همه مأموریت‌ها تکمیل شد! جایزه بین اعضا تقسیم شد.'
    else: text+=f'\n\n👥 اعضای دریافت‌کننده جایزه: {count}'
    kb=InlineKeyboardMarkup([[InlineKeyboardButton('🔄 تازه‌سازی',callback_data=user_cb(uid,f'clan_missions_{clan_id}'))],[InlineKeyboardButton('🏰 پروفایل قبیله',callback_data=user_cb(uid,f'clan_view_{clan_id}'))],[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'clans'))]])
    await edit_panel(q,text,kb,parse_mode='HTML')

async def begin_clan_creation(q, context, uid):
    if get_user_clan(uid):
        await edit_panel(q,'❌ برای ساخت قبیله باید ابتدا از قبیله فعلی خارج شوی.',back_keyboard(uid)); return
    try:
        await context.bot.send_message(uid,'🏰 ساخت قبیله\nنام قبیله را بفرست (2 تا 30 نویسه).')
        await edit_panel(q,'📩 پیام خصوصی ربات را باز کن و نام قبیله را بفرست تا ساخت را ادامه بدهی.',back_keyboard(uid))
        with db() as c: c.execute("INSERT OR REPLACE INTO clan_creation_state(user_id,step,name,bio,photo_file_id,max_members) VALUES(?,'name',NULL,'',NULL,50)",(uid,))
    except Exception:
        await edit_panel(q,'ابتدا ربات را در خصوصی با دستور /start فعال کن، سپس دوباره ساخت قبیله را بزن.',back_keyboard(uid))

async def clan_creation_text(update, context):
    if update.effective_chat.type!='private': return False
    with db() as c: invite_state=c.execute('SELECT clan_id FROM clan_invite_state WHERE user_id=?',(update.effective_user.id,)).fetchone()
    if invite_state:
        raw=(update.message.text or '').strip(); target=resolve_player_id(raw)
        if not target and raw.isdigit(): target=int(raw)
        if not target: await update.message.reply_text('بازیکن پیدا نشد؛ آیدی عددی یا @یوزرنیم معتبر بفرست.'); return True
        clan_id=int(invite_state['clan_id'])
        with db() as c:
            clan=c.execute('SELECT * FROM clans WHERE id=? AND owner_id=?',(clan_id,update.effective_user.id)).fetchone()
            current=c.execute('SELECT 1 FROM clan_members WHERE user_id=?',(target,)).fetchone()
            count=int(c.execute('SELECT COUNT(*) FROM clan_members WHERE clan_id=?',(clan_id,)).fetchone()[0])
            if not clan: c.execute('DELETE FROM clan_invite_state WHERE user_id=?',(update.effective_user.id,)); await update.message.reply_text('قبیله پیدا نشد یا تو رییس آن نیستی.'); return True
            if current: await update.message.reply_text('این بازیکن هم‌اکنون عضو یک قبیله است.'); return True
            if count>=int(clan['max_members'] or 50): await update.message.reply_text('ظرفیت قبیله پر شده است.'); return True
            c.execute('INSERT INTO players(user_id,username,display_name) VALUES(?,?,?) ON CONFLICT(user_id) DO NOTHING',(target,raw.lstrip('@'),raw.lstrip('@')))
            c.execute("INSERT INTO clan_invites(clan_id,inviter_id,invitee_id,status,created_at) VALUES(?,?,?,'pending',?) ON CONFLICT(clan_id,invitee_id,status) DO UPDATE SET inviter_id=excluded.inviter_id,created_at=excluded.created_at",(clan_id,update.effective_user.id,target,int(time.time())))
            inv=c.execute("SELECT id FROM clan_invites WHERE clan_id=? AND invitee_id=? AND status='pending'",(clan_id,target)).fetchone()
            c.execute('DELETE FROM clan_invite_state WHERE user_id=?',(update.effective_user.id,))
        inviter=update.effective_user.full_name or str(update.effective_user.id)
        kb=InlineKeyboardMarkup([[InlineKeyboardButton('❌ رد کردن',callback_data=user_cb(target,f'clan_invite_reject_{inv["id"]}')),InlineKeyboardButton('✅ پیوستن',callback_data=user_cb(target,f'clan_invite_accept_{inv["id"]}'))]])
        try:
            await context.bot.send_message(target,f'<b>{html.escape(inviter)}</b> تو را به قبیله <b>{html.escape(clan["name"])}</b> دعوت کرده !\n\nآیا می‌پذیری؟',parse_mode='HTML',reply_markup=kb)
            await update.message.reply_text('✅ دعوت قبیله برای بازیکن ارسال شد.')
        except Exception:
            await update.message.reply_text('❌ پیام دعوت ارسال نشد؛ بازیکن باید ابتدا ربات را در خصوصی /start کند.')
        return True
    with db() as c: state=c.execute('SELECT * FROM clan_creation_state WHERE user_id=?',(update.effective_user.id,)).fetchone()
    if not state: return False
    value=update.message.text.strip()
    if state['step']=='name':
        if not 2<=len(value)<=30:
            await update.message.reply_text('نام باید بین 2 تا 30 نویسه باشد. دوباره بفرست.'); return True
        with db() as c:
            duplicate=c.execute('SELECT 1 FROM clans WHERE name=? COLLATE NOCASE',(value,)).fetchone()
            if duplicate: await update.message.reply_text('این نام قبلاً استفاده شده؛ نام دیگری انتخاب کن.'); return True
            c.execute("UPDATE clan_creation_state SET name=?,step='max_members' WHERE user_id=?",(value,update.effective_user.id))
        await update.message.reply_text('👥 حداکثر چند عضو در این قبیله باشد؟ عددی بین 2 تا 100 بفرست.')
        return True
    if state['step']=='max_members':
        try: maximum=normalize_user_integer(value)
        except ValueError: await update.message.reply_text('فقط عدد صحیح بین 2 تا 100 بفرست.'); return True
        if not 2<=maximum<=100: await update.message.reply_text('حد اعضا باید بین 2 تا 100 باشد.'); return True
        with db() as c: c.execute("UPDATE clan_creation_state SET max_members=?,step='bio' WHERE user_id=?",(maximum,update.effective_user.id))
        await update.message.reply_text('📝 بیوگرافی قبیله را بفرست یا برای بدون بیو بودن /skip بزن.')
        return True
    if state['step']=='bio':
        bio='' if value=='/skip' else value[:300]
        with db() as c: c.execute("UPDATE clan_creation_state SET bio=?,step='photo' WHERE user_id=?",(bio,update.effective_user.id))
        await update.message.reply_text('🖼 عکس پروفایل قبیله را بفرست یا برای بدون عکس /skip بزن.')
        return True
    if state['step']=='photo' and value=='/skip':
        await finish_clan_creation(update, state, None); return True
    await update.message.reply_text('در این مرحله عکس قبیله را بفرست یا /skip بزن.'); return True

async def finish_clan_creation(update, state, photo_id):
    uid=update.effective_user.id
    p=player_for(update.effective_user)
    try: cost=max(0,int(get_setting('clan_creation_cost') if get_setting('clan_creation_cost') is not None else 5000))
    except Exception: cost=5000
    if int(p.get('coins',0)) < cost:
        await update.message.reply_text(f'🪙 ساخت قبیله {cost:,} سکه می‌خواهد. موجودی: {int(p.get("coins",0)):,}'); return
    try:
        with db() as c:
            changed=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(cost,uid,cost)).rowcount if cost else 1
            if cost and not changed:
                await update.message.reply_text('موجودی کافی نیست.'); return
            cur=c.execute('INSERT INTO clans(name,bio,photo_file_id,owner_id,created_at,extract_level,max_members) VALUES(?,?,?,?,?,1,?)',(state['name'],state['bio'] or '',photo_id,uid,int(time.time()),int(state['max_members'] or 50)))
            cid=cur.lastrowid
            c.execute('INSERT INTO clan_members(clan_id,user_id,username,joined_at) VALUES(?,?,?,?)',(cid,uid,update.effective_user.full_name,int(time.time())))
            c.execute('DELETE FROM clan_creation_state WHERE user_id=?',(uid,))
        ensure_clan_missions(cid)
        await update.message.reply_text(f'🎉 قبیله **{state["name"]}** ساخته شد و تو اولین عضوش هستی!',parse_mode='Markdown')
    except sqlite3.IntegrityError:
        await update.message.reply_text('❌ نام قبیله تکراری است یا عضویت فعلی اجازه ساخت نمی‌دهد.')

async def clan_creation_photo(update, context):
    if update.effective_chat.type!='private': return False
    with db() as c: state=c.execute('SELECT * FROM clan_creation_state WHERE user_id=? AND step=\'photo\'',(update.effective_user.id,)).fetchone()
    if not state: return False
    await finish_clan_creation(update,state,update.message.photo[-1].file_id)
    return True

def resolve_player_id(identifier):
    raw = str(identifier or '').strip()
    if raw.startswith('@'): raw = raw[1:]
    if raw.isdigit():
        return int(raw)
    with db() as c:
        row = c.execute('SELECT user_id FROM players WHERE username=? OR username=? COLLATE NOCASE ORDER BY user_id LIMIT 1',(raw,'@'+raw)).fetchone()
    return int(row['user_id']) if row else None

RESOURCE_ALIASES = {
    'coins': ('سکه','سکه‌ها','coin','coins','money','🪙','🪙'),
    'diamonds': ('الماس','الماس‌ها','diamond','diamonds','💎'),
}


def parse_resource(value):
    value = str(value).strip().lower()
    for key, aliases in RESOURCE_ALIASES.items():
        if value == key or value in [a.lower() for a in aliases]: return key
    return None

async def owner_asset_text(update, flow):
    parts = update.message.text.strip().split()
    if len(parts) < 3:
        await update.message.reply_text('قالب درست:\nشناسه یا @یوزرنیم  نوع  مقدار\nنمونه: 123456789 سکه 1000\nانواع: سکه، الماس')
        return
    identifier, amount_raw = parts[0], parts[-1]
    resource_raw = ' '.join(parts[1:-1])
    uid = resolve_player_id(identifier)
    resource = parse_resource(resource_raw)
    try: amount = int(amount_raw.replace(',','').replace('٬',''))
    except ValueError: amount = 0
    if not uid:
        await update.message.reply_text('❌ بازیکن پیدا نشد. ابتدا باید با ربات تعامل کرده باشد؛ یا شناسه عددی درست را وارد کن.')
        return
    if not resource or amount <= 0:
        await update.message.reply_text('❌ نوع دارایی یا مقدار معتبر نیست.')
        return
    with db() as c:
        c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(uid,identifier if identifier.startswith('@') else str(uid)))
        if flow == 'owner_add':
            c.execute(f'UPDATE players SET {resource}={resource}+? WHERE user_id=?',(amount,uid))
            verb='اضافه شد'
            c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(update.effective_user.id,'grant_'+resource,uid,str(amount),int(time.time())))
        else:
            c.execute(f'UPDATE players SET {resource}=MAX(0,{resource}-?) WHERE user_id=?',(amount,uid))
            verb='حذف شد'
            c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(update.effective_user.id,'remove_'+resource,uid,str(amount),int(time.time())))
        row=c.execute(f'SELECT username,{resource} AS balance FROM players WHERE user_id=?',(uid,)).fetchone()
    clear_owner_state(update.effective_user.id)
    resource_name={'coins':'سکه','diamonds':'الماس'}[resource]
    await update.message.reply_text(f'✅ {amount:,} {resource_name} برای {html.escape(row["username"] or str(uid))} {verb}.\nموجودی فعلی: {int(row["balance"]):,}')

def is_user_banned(user_id):
    with db() as c:
        return c.execute('SELECT 1 FROM banned_users WHERE user_id=?',(int(user_id),)).fetchone() is not None


async def banned_user_guard(update, context):
    user = update.effective_user
    if not user or user.is_bot:
        return
    if get_setting('maintenance_mode')=='1' and not is_main_owner(user.id):
        msg=update.effective_message
        if update.callback_query:
            try: await update.callback_query.answer('🛠 ربات موقتاً در حال نگهداری و بکاپ‌گیری است.',show_alert=True)
            except Exception: pass
        elif msg and update.effective_chat and update.effective_chat.type=='private':
            try: await msg.reply_text('🛠 ربات موقتاً خاموش است و در حال نگهداری/بکاپ‌گیری است. کمی بعد دوباره امتحان کن.')
            except Exception: pass
        raise ApplicationHandlerStop
    if not is_owner(user) and is_user_banned(user.id):
        # Stop every later handler for this update, including commands and callbacks.
        if update.callback_query:
            try: await update.callback_query.answer('⛔ دسترسی شما به ربات مسدود شده است.', show_alert=True)
            except Exception: pass
        raise ApplicationHandlerStop
    # Enforce forced membership for every private message/callback, not only /start.
    chat=update.effective_chat
    msg=update.effective_message
    if not is_owner(user) and chat and chat.type=='private':
        command=(msg.text or '').split('@',1)[0].strip().lower() if msg else ''
        if command!='/start':
            for item in get_force_joins():
                cid=item.get('chat_id')
                if cid is not None and not await check_member(context.bot,user.id,cid):
                    if update.callback_query:
                        try: await update.callback_query.answer('ابتدا باید در کانال‌ها/گروه‌های اجباری عضو شوی.',show_alert=True)
                        except Exception: pass
                    await ensure_force_join(update,context)
                    raise ApplicationHandlerStop


def _sqlite_integrity_ok(path):
    con=sqlite3.connect(str(path),timeout=30)
    try:
        result=con.execute('PRAGMA integrity_check').fetchone()
        if not result or str(result[0]).lower()!='ok': return False,'integrity_check ناموفق بود'
        tables={r[0] for r in con.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        required={'players','settings'}
        missing=required-tables
        if missing: return False,'جدول‌های اصلی وجود ندارند: '+', '.join(sorted(missing))
        player_cols={r[1] for r in con.execute('PRAGMA table_info(players)')}
        setting_cols={r[1] for r in con.execute('PRAGMA table_info(settings)')}
        if 'user_id' not in player_cols or not {'key','value'}.issubset(setting_cols):
            return False,'ساختار جدول‌های اصلی با بکاپ بازی سازگار نیست'
        return True,'ok'
    finally: con.close()

async def create_and_send_backup(bot,owner_id,chat_id):
    db_path=Path(DB_PATH)
    if not db_path.exists():
        await bot.send_message(chat_id,'❌ فایل دیتابیس پیدا نشد؛ مسیر DB_PATH را بررسی کن.')
        return
    stamp=datetime.now().strftime('%Y%m%d_%H%M%S')
    backup_dir=db_path.parent/'backups'
    backup_dir.mkdir(parents=True,exist_ok=True)
    archive=backup_dir/f'dragon_realm_backup_{stamp}.zip'
    with tempfile.TemporaryDirectory(prefix='dragon_backup_') as tmp:
        tmp_path=Path(tmp); snapshot=tmp_path/'dragon_realm.sqlite3'
        source=sqlite3.connect(str(db_path),timeout=60)
        target=sqlite3.connect(str(snapshot),timeout=60)
        try: source.backup(target)
        finally: target.close(); source.close()
        ok,reason=_sqlite_integrity_ok(snapshot)
        if not ok:
            await bot.send_message(chat_id,'❌ بکاپ ساخته نشد: '+reason); return
        with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED) as zf:
            zf.write(snapshot,'dragon_realm.sqlite3')
            if ASSET_DIR.exists():
                for f in ASSET_DIR.rglob('*'):
                    if f.is_file(): zf.write(f,Path('assets')/f.relative_to(ASSET_DIR))
            zf.writestr('BACKUP_INFO.txt',f'Dragon Realm backup\nCreated: {stamp}\nDatabase: SQLite online backup API\n')
        with archive.open('rb') as backup_file:
            await bot.send_document(chat_id,document=backup_file,filename=archive.name,caption='✅ بکاپ ساخته و روی سرور در پوشه backups ذخیره شد؛ فایلش هم برایت ارسال شد. دیتابیس و پوشه assets (در صورت وجود) داخل فایل هستند.')
        with db() as c: c.execute('INSERT INTO owner_audit(owner_id,action,details,created_at) VALUES(?,?,?,?)',(int(owner_id),'backup_created',archive.name,int(time.time())))

async def restore_backup_document(update,context):
    msg=update.effective_message; user=update.effective_user
    if not is_main_owner(user.id) or not msg or not msg.document:
        await msg.reply_text('❌ فقط فایل بکاپ را به‌صورت Document بفرست.'); return
    doc=msg.document; name=(doc.file_name or '').lower()
    if not (name.endswith('.zip') or name.endswith('.sqlite') or name.endswith('.sqlite3') or name.endswith('.db')):
        await msg.reply_text('❌ فرمت پشتیبانی‌شده: .zip یا .sqlite یا .sqlite3 یا .db'); return
    if int(doc.file_size or 0)>100*1024*1024:
        await msg.reply_text('❌ حجم فایل بیشتر از سقف 100 مگابایت است.'); return
    stamp=datetime.now().strftime('%Y%m%d_%H%M%S')
    with tempfile.TemporaryDirectory(prefix='dragon_restore_') as tmp:
        root=Path(tmp); downloaded=root/'upload'
        tgfile=await context.bot.get_file(doc.file_id)
        await tgfile.download_to_drive(custom_path=str(downloaded))
        db_source=None; extracted_assets=None
        if zipfile.is_zipfile(downloaded):
            with zipfile.ZipFile(downloaded) as zf:
                infos=zf.infolist()
                if sum(int(i.file_size or 0) for i in infos)>250*1024*1024:
                    await msg.reply_text('❌ حجم بازشده فایل بکاپ بیش از حد مجاز است.'); return
                for info in infos:
                    dest=(root/'unpacked'/info.filename).resolve()
                    if not str(dest).startswith(str((root/'unpacked').resolve())+os.sep) and dest!=(root/'unpacked').resolve():
                        raise ValueError('مسیر ناامن داخل فایل بکاپ')
                    if info.is_dir(): continue
                    if Path(info.filename).name.lower() in ('dragon_realm.sqlite3','database.sqlite3','backup.sqlite3') or Path(info.filename).suffix.lower() in ('.sqlite','.sqlite3','.db'):
                        out=root/'database_in.zip'; out.write_bytes(zf.read(info)); db_source=out; break
                if 'assets/' in zf.namelist() or any(x.startswith('assets/') for x in zf.namelist()):
                    extracted_assets=root/'assets_restore'; extracted_assets.mkdir()
                    for info in zf.infolist():
                        if not info.filename.startswith('assets/') or info.is_dir(): continue
                        rel=Path(info.filename).relative_to('assets')
                        target=(extracted_assets/rel).resolve()
                        if not str(target).startswith(str(extracted_assets.resolve())+os.sep): raise ValueError('مسیر ناامن در assets')
                        target.parent.mkdir(parents=True,exist_ok=True); target.write_bytes(zf.read(info))
        else:
            db_source=downloaded
        if not db_source or not db_source.exists():
            await msg.reply_text('❌ داخل فایل، دیتابیس بکاپ پیدا نشد.'); return
        ok,reason=_sqlite_integrity_ok(db_source)
        if not ok:
            await msg.reply_text('❌ بکاپ معتبر نیست و دیتابیس فعلی دست‌نخورده ماند. '+reason); return
        destination=Path(DB_PATH); destination.parent.mkdir(parents=True,exist_ok=True)
        # Keep a pre-restore snapshot before replacing anything.
        if destination.exists():
            emergency=destination.with_name(destination.name+f'.pre_restore_{stamp}.sqlite3')
            src=sqlite3.connect(str(destination),timeout=60); dst=sqlite3.connect(str(emergency),timeout=60)
            try: src.backup(dst)
            finally: dst.close(); src.close()
        staged=destination.with_name(destination.name+'.restore_tmp')
        src=sqlite3.connect(str(db_source),timeout=60); dst=sqlite3.connect(str(staged),timeout=60)
        try: src.backup(dst)
        finally: dst.close(); src.close()
        for suffix in ('-wal','-shm'):
            side=Path(str(destination)+suffix)
            if side.exists(): side.unlink()
        os.replace(staged,destination)
        if extracted_assets is not None:
            old_assets=ASSET_DIR.with_name(ASSET_DIR.name+f'.pre_restore_{stamp}')
            if ASSET_DIR.exists(): os.replace(ASSET_DIR,old_assets)
            os.replace(extracted_assets,ASSET_DIR)
        # Apply only additive schema migrations after the verified restore.
        init_db()
        # Keep the bot paused after a restore until the main owner explicitly re-enables it.
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('maintenance_mode','1') ON CONFLICT(key) DO UPDATE SET value='1'")
    clear_owner_state(user.id)
    await msg.reply_text('✅ بکاپ با موفقیت بازیابی شد. دیتابیس قبلی هم به‌صورت فایل اضطراری کنار دیتابیس نگه داشته شد. ربات فعلاً خاموش می‌ماند؛ بعد از بررسی، از پنل مالک دکمه «روشن کردن ربات» را بزن.')

def owner_keyboard(user_id=None):
    rows=[
      [InlineKeyboardButton('🐉 ساخت و ذخیره باس',callback_data='owner_boss'),InlineKeyboardButton('📣 ارسال باس‌های ذخیره‌شده',callback_data='owner_boss_send_all')],
      [InlineKeyboardButton('📝 ویرایش باس‌های ذخیره‌شده',callback_data='owner_boss_manage')],
      [InlineKeyboardButton('🎁 دادن باس به بازیکن',callback_data='owner_give_boss')],
      [InlineKeyboardButton('🖼 دادن آرت به بازیکن',callback_data='owner_give_art'),InlineKeyboardButton('🎨 ساخت آرت اختصاصی',callback_data='owner_art_create_exclusive')],
      [InlineKeyboardButton('⭐ دادن سطح به بازیکن',callback_data='owner_set_level'),InlineKeyboardButton('🏹 دادن آیتم به بازیکن',callback_data='owner_give_item')],
      [InlineKeyboardButton('🧩 کدهای ساخته‌شده آیتم‌ها',callback_data='owner_created_item_codes')],
      [InlineKeyboardButton('👑 مدیریت مالکان',callback_data='owner_admins')],
      [InlineKeyboardButton('🐉 مدیریت اژدهاها',callback_data='owner_dragons'),InlineKeyboardButton('🖼 تغییر عکس کاوش',callback_data='owner_explore_image')],
      [InlineKeyboardButton('➕ ساخت اژدهای کاوش',callback_data='owner_custom_dragon'),InlineKeyboardButton('⭐ اژدهاسازی اختصاصی',callback_data='owner_exclusive_dragon')],
      [InlineKeyboardButton('🎁 دادن اژدها به بازیکن',callback_data='owner_give_dragon'),InlineKeyboardButton('📊 رتبه‌بندی اژدهاها',callback_data='owner_dragon_ranks')],
      [InlineKeyboardButton('🧭 تنظیم کاوش',callback_data='owner_explore_cfg'),InlineKeyboardButton('✏️ متن کاوش',callback_data='owner_explore_text')],[InlineKeyboardButton('🏰 هزینه ساخت قبیله',callback_data='owner_clan_cost')],[InlineKeyboardButton('⚔️ پاداش ضربه به بازیکن',callback_data='owner_pvp_reward_cfg')],[InlineKeyboardButton('🔗 لینک گروه‌ها',callback_data='owner_group_links')],
      [InlineKeyboardButton('🚀 متن/عکس استارت',callback_data='owner_start_cfg'),InlineKeyboardButton('🔐 جوین اجباری',callback_data='owner_force_join')],[InlineKeyboardButton('👋 پیام عضویت گروه',callback_data='owner_group_join_msg')],
      [InlineKeyboardButton('📊 گروه‌ها و شناسه‌ها',callback_data='owner_groups')],
      [InlineKeyboardButton('📣 پیام همگانی و رسانه',callback_data='owner_broadcast'),InlineKeyboardButton('🗂 بنرهای ذخیره‌شده',callback_data='owner_banners')],
      ([InlineKeyboardButton('🧾 گزارش اقدامات مالک',callback_data='owner_audit')] if is_main_owner(user_id) else []),
      [InlineKeyboardButton('🎭 تنظیم دیالوگ‌ها',callback_data='owner_dialogues')],
      [InlineKeyboardButton('🛠 مدیریت موجودات',callback_data='owner_entity_manage')],
      [InlineKeyboardButton('🖼 عکس بخش‌های پنل',callback_data='owner_panel_assets')],
      [InlineKeyboardButton('🌌 عکس پیام خوش‌آمدگویی',callback_data='owner_welcome_image'),InlineKeyboardButton('👋 پیام عضویت گروه',callback_data='owner_group_join_msg')],
      [InlineKeyboardButton('🔘 مدیریت دکمه‌های بازی',callback_data='owner_buttons'),InlineKeyboardButton('🏪 تنظیم فروشگاه',callback_data='owner_shop_cfg')],[InlineKeyboardButton('🥚 فروش تخم',callback_data='owner_egg_sell_cfg'),InlineKeyboardButton('⬆️ هزینه ارتقا',callback_data='owner_upgrade_cfg')],
      [InlineKeyboardButton('🖼 ساخت آرت',callback_data='owner_art_create'),InlineKeyboardButton('🗂 مدیریت آرت‌ها',callback_data='owner_art_list')],
      [InlineKeyboardButton('📤 ارسال آرت‌های ذخیره‌شده',callback_data='owner_art_send_all')],
      [InlineKeyboardButton('🎲 رندوم ارسال آرت',callback_data='owner_art_random'),InlineKeyboardButton('⏱ خودکار آرت',callback_data='owner_art_auto')],
      [InlineKeyboardButton('✏️ متن دریافت آرت',callback_data='owner_art_claim_text')],
      [InlineKeyboardButton('🎲 رندوم ارسال باس',callback_data='owner_boss_random'),InlineKeyboardButton('⏱ خودکار باس',callback_data='owner_boss_auto')],
      [InlineKeyboardButton('🎁 کد هدیه',callback_data='owner_gift_code'),InlineKeyboardButton('🔗 اتصال جایزه به کد',callback_data='owner_gift_bind')],
      [InlineKeyboardButton('🧰 مدیریت کدها',callback_data='owner_gift_manage')],
      [InlineKeyboardButton('➕ اضافه کردن دارایی',callback_data='owner_add'),InlineKeyboardButton('➖ حذف دارایی',callback_data='owner_remove')],
      [InlineKeyboardButton('🚫 بن کاربر',callback_data='owner_ban'),InlineKeyboardButton('♻️ آنبن کاربر',callback_data='owner_unban')],
      [InlineKeyboardButton('📋 فهرست بن‌شده‌ها',callback_data='owner_ban_list')],
      [InlineKeyboardButton('👥 مدیریت بازیکن‌ها',callback_data='owner_players')],
      [InlineKeyboardButton('⬅️ بستن پنل',callback_data='owner_cancel')]
    ]
    uid=int(user_id or OWNER_ID)
    if is_main_owner(uid):
        rows.insert(-1,[InlineKeyboardButton('💾 بکاپ گرفتن و ارسال فایل',callback_data='owner_backup_send'),InlineKeyboardButton('📥 وارد کردن فایل بکاپ',callback_data='owner_backup_import')])
        rows.insert(-1,[InlineKeyboardButton(('🟢 روشن کردن ربات' if get_setting('maintenance_mode')=='1' else '🔴 خاموش کردن ربات'),callback_data='owner_bot_toggle')])
    else:
        filtered=[]
        for row in rows:
            allowed=[btn for btn in row if owner_can_action(uid,btn.callback_data)]
            if allowed: filtered.append(allowed)
        rows=filtered
        if not any(btn.callback_data=='owner_cancel' for row in rows for btn in row):
            rows.append([InlineKeyboardButton('⬅️ بستن پنل',callback_data='owner_cancel')])
    return InlineKeyboardMarkup(rows)

def bold_visible_numbers(value):
    """Normalize all visible digits to ASCII and bold numeric values in HTML text."""
    if value is None: return value
    value=str(value).translate(str.maketrans('۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩', '01234567890123456789'))
    parts=re.split(r'(<[^>]+>)',value)
    bold_depth=code_depth=pre_depth=0
    out=[]
    number_re=re.compile(r'(?<![A-Za-z0-9_])(\d+(?:[,.٬]\d+)*(?:\.\d+)?%?)(?![A-Za-z0-9_])')
    for part in parts:
        if part.startswith('<') and part.endswith('>'):
            m=re.match(r'<\s*(/?)\s*([a-zA-Z0-9]+)',part)
            if m:
                closing=bool(m.group(1)); tag=m.group(2).lower()
                if tag in ('b','strong'): bold_depth=max(0,bold_depth-1) if closing else bold_depth+1
                if tag=='code': code_depth=max(0,code_depth-1) if closing else code_depth+1
                if tag=='pre': pre_depth=max(0,pre_depth-1) if closing else pre_depth+1
            out.append(part)
        elif bold_depth or code_depth or pre_depth:
            out.append(part)
        else:
            out.append(number_re.sub(r'<b>\1</b>',part))
    return ''.join(out)

async def edit_panel(q, text, markup, parse_mode=None):
    """Edit the clicked inline message instead of creating a new message."""
    if text is not None:
        text=str(text).translate(str.maketrans('۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩','01234567890123456789'))
        if str(parse_mode).upper().endswith('HTML'):
            text=bold_visible_numbers(text)
    try:
        if q.message.photo:
            await q.edit_message_caption(caption=text, reply_markup=markup, parse_mode=parse_mode)
        else:
            await q.edit_message_text(text=text, reply_markup=markup, parse_mode=parse_mode)
    except Exception as exc:
        # An unchanged edit is harmless; other failures get a visible fallback message.
        msg = str(exc).lower()
        if 'message is not modified' in msg:
            return
        log.warning('Panel edit failed; sending fallback: %s', exc)
        try:
            await q.message.reply_text(text, reply_markup=markup, parse_mode=parse_mode)
        except Exception as fallback_exc:
            log.exception('Panel fallback failed: %s', fallback_exc)

async def edit_panel_no_media(q, text, markup, parse_mode=None):
    """Show a text-only panel; remove an existing photo panel instead of retaining its image caption."""
    if str(parse_mode).upper().endswith('HTML'):
        text=bold_visible_numbers(text)
    if getattr(q.message,'photo',None) or getattr(q.message,'document',None):
        sent=await q.message.reply_text(text,reply_markup=markup,parse_mode=parse_mode)
        try: await q.message.delete()
        except Exception as exc: log.debug('Could not delete old media panel: %s',exc)
        return sent
    await edit_panel(q,text,markup,parse_mode=parse_mode)

async def show_toast(q, text):
    await safe_callback_answer(q,text, show_alert=False)

def sync_player_identity(user):
    # Refresh the display name whenever an already-registered player speaks.
    if not user or user.is_bot: return
    with db() as c:
        c.execute('UPDATE players SET username=?,display_name=? WHERE user_id=?', (user.username or user.full_name, user.full_name, user.id))

def group_tracker(update: Update):
    chat=update.effective_chat
    if chat and chat.type in ('group','supergroup'):
        with db() as c:
            c.execute('INSERT INTO groups_seen(chat_id,title,active,seen_at) VALUES(?,?,1,?) ON CONFLICT(chat_id) DO UPDATE SET title=excluded.title,active=1,seen_at=excluded.seen_at',(chat.id,chat.title or str(chat.id),int(time.time())))
    if update.effective_user and not update.effective_user.is_bot:
        player_for(update.effective_user)

async def send_user_panel(target,user,prompt='🐉 پنل قلمرو اژدهایان'):
    """Reuse the player's last panel message when possible; Telegram file_id avoids re-uploading images."""
    p=player_for(user); photo=None; key=stage_index=None
    try:
        if p.get('has_dragon') and p.get('dragon_key'):
            key=p['dragon_key']; stage_index={'baby':1,'adult':2}.get(p.get('dragon_stage'),1)
        elif p.get('egg_key'): key,stage_index=p['egg_key'],0
        if key is not None:
            with db() as c: row=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=?',(key,stage_index)).fetchone()
            if row: photo=row['file_id']
        if photo is None and p.get('has_dragon') and p.get('dragon_key'):
            photo=panel_asset('profile') or panel_asset('home')
    except Exception as exc:
        log.warning('Dragon panel asset lookup failed: %s',exc)
    name=html.escape(getattr(user,'full_name',None) or getattr(user,'username',None) or str(user.id))
    body=bold_visible_numbers(f"{prompt}\n👤 <b>{name}</b>")
    if len(body)>1000: body=body[:1000]+'…'
    kb=(InlineKeyboardMarkup([[InlineKeyboardButton('🧭 کاوش برای اژدها',callback_data=user_cb(user.id,'explore'))]])
        if not p.get('has_dragon') and not p.get('egg_key') and not egg_rows(user.id) else main_keyboard(user.id))
    chat_id=getattr(target,'chat_id',None); sent=None
    old=None
    if chat_id is not None:
        with db() as c: old=c.execute('SELECT message_id,photo_file_id FROM user_panels WHERE chat_id=? AND user_id=?',(chat_id,user.id)).fetchone()
    bot=None
    try: bot=target.get_bot()
    except Exception: bot=None
    if old and bot:
        try:
            from telegram import InputMediaPhoto, InputMediaDocument
            old_photo=str(old['photo_file_id'] or '')
            if photo and old_photo:
                if old_photo==str(photo):
                    await bot.edit_message_caption(chat_id=chat_id,message_id=int(old['message_id']),caption=body,parse_mode='HTML',reply_markup=kb)
                else:
                    media=(InputMediaDocument(media=media_file_id(photo),caption=body,parse_mode='HTML') if media_is_document(photo) else InputMediaPhoto(media=photo,caption=body,parse_mode='HTML'))
                    await bot.edit_message_media(chat_id=chat_id,message_id=int(old['message_id']),media=media,reply_markup=kb)
                sent=type('PanelSent',(),{'message_id':int(old['message_id'])})()
            elif not photo and not old_photo:
                await bot.edit_message_text(chat_id=chat_id,message_id=int(old['message_id']),text=body,parse_mode='HTML',reply_markup=kb)
                sent=type('PanelSent',(),{'message_id':int(old['message_id'])})()
        except Exception as exc:
            if 'message is not modified' in str(exc).lower():
                sent=type('PanelSent',(),{'message_id':int(old['message_id'])})()
            else: log.info('Could not reuse prior player panel; creating a new one: %s',exc)
    if sent is None:
        if photo:
            try: sent=await reply_asset(target,photo,caption=body,parse_mode='HTML',reply_markup=kb)
            except Exception as exc: log.warning('Player panel photo send failed: %s',exc)
        if sent is None:
            sent=await target.reply_text(body,parse_mode='HTML',reply_markup=kb)
        if old and bot and photo and not str(old['photo_file_id'] or ''):
            try: await bot.delete_message(chat_id=chat_id,message_id=int(old['message_id']))
            except Exception: pass
        if old and bot and photo is None and str(old['photo_file_id'] or ''):
            try: await bot.delete_message(chat_id=chat_id,message_id=int(old['message_id']))
            except Exception: pass
    if chat_id is not None and sent is not None:
        with db() as c:
            c.execute('INSERT INTO user_panels(chat_id,user_id,message_id,photo_file_id) VALUES(?,?,?,?) ON CONFLICT(chat_id,user_id) DO UPDATE SET message_id=excluded.message_id,photo_file_id=excluded.photo_file_id',(chat_id,user.id,sent.message_id,str(photo or '')))


async def edit_dragon_profile(q, user, p):
    """Render one reusable dragon-profile message; Telegram file_id is reused, never re-uploaded."""
    uid=int(user.id)
    # Always re-read the canonical collection before rendering the profile.
    p=ensure_battle_dragon(uid) or player_for(user)
    if not can_battle_dragon(p):
        await edit_panel(q,'این بخش در دسترس نیست',back_keyboard(uid))
        return
    key=str(p.get('dragon_key') or '')
    stage_index={'egg':0,'baby':1,'adult':2}.get(p.get('dragon_stage'),2)
    with db() as c:
        asset=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=?',(key,stage_index)).fetchone() if key else None
    photo_id=(asset['file_id'] if asset and asset['file_id'] else panel_asset('profile'))
    max_level,_=dragon_upgrade_params(key) if key else (2000,0)
    cost=calc_upgrade_cost(int(p.get('level') or 1),key) if key else 0
    caption=player_profile_html(user,p)
    if int(p.get('level') or 1)>=max_level:
        caption += f'\n⬆️ سطح ارتقا: <b>Max</b>'
    else:
        caption += f'\n💰 هزینه ارتقا: <b>{cost:,}</b> سکه'
    rows=[]
    if int(p.get('level') or 1)<max_level:
        rows.append([InlineKeyboardButton(f'⬆️ ارتقا ({cost:,} سکه)',callback_data=user_cb(uid,'upgrade'))])
    else:
        rows.append([InlineKeyboardButton('⬆️ ارتقا (Max)',callback_data=user_cb(uid,'upgrade'))])
    rows.append([InlineKeyboardButton('🔁 سوییچ / لیست اژدها',callback_data=user_cb(uid,'eggs'))])
    rows.append([InlineKeyboardButton('🗑 حذف اژدها',callback_data=user_cb(uid,f"drag_delask_{key}_{p.get('dragon_stage')}"))])
    rows.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))])
    kb=InlineKeyboardMarkup(rows)
    if not photo_id:
        await edit_panel(q,caption,kb,parse_mode='HTML')
        return

    chat_id=int(q.message.chat_id)
    current_id=int(q.message.message_id)
    is_current_media=bool(getattr(q.message,'photo',None) or getattr(q.message,'document',None))
    target_id=current_id if is_current_media else None
    cached=None
    with db() as c:
        cached=c.execute('SELECT message_id,photo_file_id FROM user_panels WHERE chat_id=? AND user_id=?',(chat_id,uid)).fetchone()
    # If the player opened the profile again from a text menu, reuse the last
    # profile image message instead of sending another copy into the chat.
    if target_id is None and cached and cached['photo_file_id'] and int(cached['message_id'])!=current_id:
        target_id=int(cached['message_id'])

    bot=q.message.get_bot()
    if target_id is not None:
        try:
            old_photo=(str(cached['photo_file_id'] or '') if cached and int(cached['message_id'])==target_id else '')
            if target_id==current_id and not old_photo:
                current_photo=''
                if getattr(q.message,'photo',None): current_photo=q.message.photo[-1].file_id
                elif getattr(q.message,'document',None): current_photo=q.message.document.file_id
                old_photo=str(current_photo or '')
            if old_photo==str(photo_id):
                await bot.edit_message_caption(chat_id=chat_id,message_id=target_id,caption=caption,parse_mode='HTML',reply_markup=kb)
            else:
                from telegram import InputMediaPhoto, InputMediaDocument
                media=(InputMediaDocument(media=media_file_id(photo_id),caption=caption,parse_mode='HTML')
                       if media_is_document(photo_id) else InputMediaPhoto(media=photo_id,caption=caption,parse_mode='HTML'))
                await bot.edit_message_media(chat_id=chat_id,message_id=target_id,media=media,reply_markup=kb)
            if target_id!=current_id:
                try: await bot.delete_message(chat_id=chat_id,message_id=current_id)
                except Exception: pass
            with db() as c:
                c.execute('INSERT INTO user_panels(chat_id,user_id,message_id,photo_file_id) VALUES(?,?,?,?) ON CONFLICT(chat_id,user_id) DO UPDATE SET message_id=excluded.message_id,photo_file_id=excluded.photo_file_id',(chat_id,uid,target_id,str(photo_id)))
            return
        except Exception as exc:
            if 'message is not modified' in str(exc).lower():
                with db() as c:
                    c.execute('INSERT INTO user_panels(chat_id,user_id,message_id,photo_file_id) VALUES(?,?,?,?) ON CONFLICT(chat_id,user_id) DO UPDATE SET message_id=excluded.message_id,photo_file_id=excluded.photo_file_id',(chat_id,uid,target_id,str(photo_id)))
                return
            log.info('Could not reuse dragon profile message %s/%s: %s',chat_id,target_id,exc)
            if cached and int(cached['message_id'])==target_id:
                with db() as c: c.execute('DELETE FROM user_panels WHERE chat_id=? AND user_id=?',(chat_id,uid))

    try:
        sent=await reply_asset(q.message,photo_id,caption=caption,reply_markup=kb,parse_mode='HTML')
        with db() as c:
            c.execute('INSERT INTO user_panels(chat_id,user_id,message_id,photo_file_id) VALUES(?,?,?,?) ON CONFLICT(chat_id,user_id) DO UPDATE SET message_id=excluded.message_id,photo_file_id=excluded.photo_file_id',(chat_id,uid,int(sent.message_id),str(photo_id)))
    except Exception as exc:
        log.warning('Dragon profile image display failed: %s',exc)
        await edit_panel(q,caption,kb,parse_mode='HTML')



def get_force_joins():
    raw = get_setting('force_joins')
    if not raw:
        return []
    try:
        data = json.loads(raw)
        return data if isinstance(data, list) else []
    except Exception:
        return []


def save_force_joins(items):
    with db() as c:
        c.execute("INSERT INTO settings(key,value) VALUES('force_joins',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                  (json.dumps(items, ensure_ascii=False),))


async def check_member(bot, user_id, chat_id):
    try:
        m = await bot.get_chat_member(chat_id, user_id)
        return m.status in ('member', 'administrator', 'creator') or (m.status == 'restricted' and bool(getattr(m, 'is_member', False)))
    except Exception:
        return False


def start_menu_buttons():
    help_label=get_setting('start_btn_help_label') or '📖 راهنما'
    channel_label=get_setting('start_btn_channel_label') or '📢 چنل Vargal'
    support_label=get_setting('start_btn_support_label') or '🛟 پشتیبانی'
    channel=get_setting('start_btn_channel') or ''
    help_enabled=get_setting('start_btn_help_enabled')!='0'
    channel_enabled=get_setting('start_btn_channel_enabled')!='0'
    support_enabled=get_setting('start_btn_support_enabled')!='0'
    rows=[]
    if help_enabled: rows.append([InlineKeyboardButton(help_label,callback_data='start_help')])
    if channel and channel_enabled:
        rows.append([InlineKeyboardButton(channel_label,url=channel)])
    if support_enabled:
        # Open a small submenu with the two support contacts.
        rows.append([InlineKeyboardButton(support_label,callback_data='start_support')])
    return InlineKeyboardMarkup(rows)


async def ensure_force_join(update, context):
    """If forced channels/groups configured, require membership before private play."""
    message = update.effective_message
    if not message:
        return True
    items = get_force_joins()
    if not items or is_owner(update.effective_user):
        return True
    missing = []
    for it in items:
        cid = it.get('chat_id')
        if cid is None:
            continue
        ok = await check_member(context.bot, update.effective_user.id, cid)
        if not ok:
            missing.append(it)
    if not missing:
        return True
    buttons = []
    for it in missing:
        title = it.get('title') or str(it.get('chat_id'))
        link = it.get('invite_link') or it.get('link') or ''
        if link:
            buttons.append([InlineKeyboardButton(f'📢 {title}', url=link)])
        else:
            buttons.append([InlineKeyboardButton(f'📢 {title}', callback_data='fj_noop')])
    buttons.append([InlineKeyboardButton('✅ عضو شدم — بررسی', callback_data='force_join_check')])
    start_kb=start_menu_buttons()
    buttons.extend(start_kb.inline_keyboard)
    welcome_text=get_setting('start_private_text') or WELCOME_TEXT
    join_text=(get_setting('force_join_text') or
               'برای استفاده از ربات ابتدا در کانال/گروه‌های زیر عضو شو، سپس روی «عضو شدم» بزن.')
    text=(str(welcome_text)+'\n\n'+str(join_text))[:1024]
    photo = get_setting('welcome_photo') or get_setting('start_private_photo')
    try:
        if photo:
            await reply_asset(message,photo,caption=text,reply_markup=InlineKeyboardMarkup(buttons),parse_mode=None)
        else:
            await message.reply_text(text, reply_markup=InlineKeyboardMarkup(buttons))
    except Exception:
        await message.reply_text(text, reply_markup=InlineKeyboardMarkup(buttons))
    return False



async def open_art_home(target, uid, q=None):
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton('🖼 آرت‌های من', callback_data=user_cb(uid, 'art_mine_0'))],
        [InlineKeyboardButton('🏪 بازار آرت', callback_data=user_cb(uid, 'art_market_0'))],
        [InlineKeyboardButton('📋 لیست فروش آرت‌های من', callback_data=user_cb(uid, 'art_my_sell'))],
        [InlineKeyboardButton('⬅️ بازگشتن', callback_data=user_cb(uid, 'home'))],
    ])
    text = '🖼 <b>پنل آرت</b>\nآرت‌های مجموعه، بازار و فروش‌های فعال.'
    if q:
        await edit_panel(q, text, kb, parse_mode='HTML')
    else:
        await target.reply_text(text, reply_markup=kb, parse_mode='HTML')


async def show_active_art(target, uid, q=None):
    """Show the selected profile art (or newest owned art) with its controls."""
    with db() as c:
        selected=c.execute('SELECT art_id FROM player_profile_art WHERE user_id=?',(int(uid),)).fetchone()
        row=None
        if selected:
            row=c.execute('SELECT o.id AS owned_id,a.id AS art_id,a.name,a.bio,a.photo FROM art_owned o JOIN art_templates a ON a.id=o.art_id WHERE o.user_id=? AND o.art_id=?',(int(uid),int(selected['art_id']))).fetchone()
        if not row:
            row=c.execute('SELECT o.id AS owned_id,a.id AS art_id,a.name,a.bio,a.photo FROM art_owned o JOIN art_templates a ON a.id=o.art_id WHERE o.user_id=? ORDER BY o.id DESC LIMIT 1',(int(uid),)).fetchone()
            if row:
                c.execute('INSERT INTO player_profile_art(user_id,art_id) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET art_id=excluded.art_id',(int(uid),int(row['art_id'])))
        total=int(c.execute('SELECT COUNT(*) FROM art_owned WHERE user_id=?',(int(uid),)).fetchone()[0])
    if not row:
        text='🖼 هنوز آرتی توی کالکشنت نداری.'
        kb=InlineKeyboardMarkup([[InlineKeyboardButton('🏪 بازار آرت',callback_data=user_cb(uid,'art_market_0'))]])
        if q: await edit_panel(q,text,kb)
        else: await target.reply_text(text,reply_markup=kb)
        return
    caption=f'<b>{html.escape(row["name"])}</b>  ({total} آرت در کالکشن)\n\n{html.escape(row["bio"] or "")}\n\n<i>آرت فعال پروفایلت</i>'
    kb=InlineKeyboardMarkup([
        [InlineKeyboardButton('📚 همه آرت‌ها',callback_data=user_cb(uid,'art_mine_0')),InlineKeyboardButton('🔄 تغییر آرت فعال',callback_data=user_cb(uid,'art_mine_0'))],
        [InlineKeyboardButton('💰 فروش این آرت',callback_data=user_cb(uid,f'art_sell_{row["owned_id"]}'))],
        [InlineKeyboardButton('🏪 بازار آرت',callback_data=user_cb(uid,'art_market_0'))]
    ])
    if row['photo']:
        if q:
            try:
                await reply_asset(q.message,row['photo'],caption=caption,parse_mode='HTML',reply_markup=kb)
                await safe_callback_answer(q,)
            except Exception:
                await edit_panel(q,caption,kb,parse_mode='HTML')
        else:
            await reply_asset(target,row['photo'],caption=caption,parse_mode='HTML',reply_markup=kb)
    else:
        if q: await edit_panel(q,caption,kb,parse_mode='HTML')
        else: await target.reply_text(caption,parse_mode='HTML',reply_markup=kb)


async def show_my_arts(target, uid, page=0, q=None):
    page = max(0, int(page))
    with db() as c:
        rows = c.execute(
            "SELECT o.id AS owned_id, o.art_id AS art_id, COALESCE(a.name,\'Unknown Art\') AS name, COALESCE(a.bio,\'\') AS bio, a.photo FROM art_owned o "
            'LEFT JOIN art_templates a ON a.id=o.art_id WHERE o.user_id=? ORDER BY o.id DESC LIMIT 6 OFFSET ?',
            (uid, page * 5)
        ).fetchall()
        total = c.execute('SELECT COUNT(*) n FROM art_owned WHERE user_id=?', (uid,)).fetchone()['n']
    buttons = []
    for r in rows[:5]:
        buttons.append([InlineKeyboardButton(f'🖼 {r["name"]}', callback_data=user_cb(uid, f'art_view_{r["owned_id"]}'))])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton('⬅️ قبلی', callback_data=user_cb(uid, f'art_mine_{page-1}')))
    if (page + 1) * 5 < total:
        nav.append(InlineKeyboardButton('بعدی ➡️', callback_data=user_cb(uid, f'art_mine_{page+1}')))
    if nav:
        buttons.append(nav)
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن', callback_data=user_cb(uid, 'arts'))])
    text = f'🖼 <b>آرت‌های من</b>\n📦 {art_progress_bar(total)} <b>{total}/100</b>\nصفحه {page+1}'
    if not rows:
        text += '\nهنوز آرتی نداری.'
    kb = InlineKeyboardMarkup(buttons)
    if q:
        await edit_panel(q, text, kb, parse_mode='HTML')
    else:
        await target.reply_text(text, reply_markup=kb, parse_mode='HTML')


async def show_art_item_new_message(q, uid, owned_id):
    """Send a NEW message (not edit) with art photo + sell/profile buttons."""
    with db() as c:
        row = c.execute(
            'SELECT o.id AS owned_id, o.art_id, a.name, a.bio, a.photo FROM art_owned o '
            'JOIN art_templates a ON a.id=o.art_id WHERE o.id=? AND o.user_id=?',
            (int(owned_id), uid)
        ).fetchone()
        listed = c.execute('SELECT price FROM art_market WHERE art_owned_id=?', (int(owned_id),)).fetchone() if row else None
    if not row:
        await safe_callback_answer(q,'آرت پیدا نشد.', show_alert=True); return
    price_line = f'\n💰 قیمت فروش: <b>{int(listed["price"]):,}</b> سکه' if listed else ''
    caption = f'<b>{html.escape(row["name"])}</b>\n\n{html.escape(row["bio"] or "")}{price_line}'
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton('📌 تنظیم به‌عنوان پروفایل', callback_data=user_cb(uid, f'art_profile_{row["art_id"]}'))],
        [InlineKeyboardButton('💰 فروش', callback_data=user_cb(uid, f'art_sell_{row["owned_id"]}'))] if not listed else
        [InlineKeyboardButton('❌ لغو فروش', callback_data=user_cb(uid, f'art_unsell_{row["owned_id"]}'))],
        [InlineKeyboardButton('⬅️ آرت‌های من', callback_data=user_cb(uid, 'art_mine_0'))],
    ])
    try:
        if row['photo']:
            await reply_asset(q.message,row['photo'],caption=caption,parse_mode='HTML',reply_markup=kb)
        else:
            await q.message.reply_text(caption, parse_mode='HTML', reply_markup=kb)
        await safe_callback_answer(q,)
    except Exception as exc:
        await safe_callback_answer(q,'خطا در نمایش', show_alert=True)
        log.warning('art view: %s', exc)


async def show_art_market(target, uid, page=0, q=None):
    page = max(0, int(page))
    with db() as c:
        rows = c.execute(
            'SELECT m.id AS mid, m.price, m.seller_id, a.name, a.photo, a.id AS art_id FROM art_market m '
            'JOIN art_templates a ON a.id=m.art_id ORDER BY m.id DESC LIMIT 6 OFFSET ?',
            (page * 5,)
        ).fetchall()
        total = c.execute('SELECT COUNT(*) n FROM art_market').fetchone()['n']
    buttons = []
    lines = ['🏪 <b>بازار آرت</b>']
    for r in rows[:5]:
        price = int(r['price'])
        lines.append(f"{html.escape(str(r['name']))}  {price:,} سکه")
        buttons.append([InlineKeyboardButton(f"{r['name']}  {price:,} سکه", callback_data=user_cb(uid, f'art_buyview_{r["mid"]}'))])
    if not rows:
        lines.append('فعلاً آگهی‌ای نیست.')
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton('⬅️ قبلی', callback_data=user_cb(uid, f'art_market_{page-1}')))
    if (page + 1) * 5 < total:
        nav.append(InlineKeyboardButton('بعدی ➡️', callback_data=user_cb(uid, f'art_market_{page+1}')))
    if nav:
        buttons.append(nav)
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن', callback_data=user_cb(uid, 'arts'))])
    text = chr(10).join(lines)
    kb = InlineKeyboardMarkup(buttons)
    market_photo=panel_asset('art_market')
    if q:
        if market_photo:
            try:
                await reply_asset(q.message,market_photo,caption=text,reply_markup=kb,parse_mode='HTML')
                await safe_callback_answer(q,)
            except Exception:
                await edit_panel(q, text, kb, parse_mode='HTML')
        else:
            await edit_panel(q, text, kb, parse_mode='HTML')
    elif market_photo:
        await reply_asset(target,market_photo,caption=text,reply_markup=kb,parse_mode='HTML')
    else:
        await target.reply_text(text, reply_markup=kb, parse_mode='HTML')



async def show_my_art_listings(target, uid, q=None):
    with db() as c:
        rows = c.execute(
            'SELECT m.id AS mid, m.price, m.art_owned_id, a.name FROM art_market m '
            'JOIN art_templates a ON a.id=m.art_id WHERE m.seller_id=? ORDER BY m.id DESC',
            (uid,)
        ).fetchall()
    buttons = [[InlineKeyboardButton(f'{r["name"]} · {int(r["price"]):,}🪙', callback_data=user_cb(uid, f'art_listitem_{r["mid"]}'))] for r in rows]
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن', callback_data=user_cb(uid, 'arts'))])
    text = '📋 <b>لیست فروش آرت‌های من</b>\n' + (f'{len(rows)} مورد فعال' if rows else 'موردی برای فروش نگذاشتی.')
    kb = InlineKeyboardMarkup(buttons)
    if q:
        await edit_panel(q, text, kb, parse_mode='HTML')
    else:
        await target.reply_text(text, reply_markup=kb, parse_mode='HTML')


async def send_welcome(target, user):
    # Configurable private start text/photo and three owner-managed inline buttons.
    photo = get_setting('start_private_photo') or get_setting('welcome_photo')
    text = get_setting('start_private_text') or WELCOME_TEXT
    text = (text or WELCOME_TEXT)[:1024]
    kb=start_menu_buttons()
    if photo:
        try:
            return await reply_asset(target,photo,caption=text,reply_markup=kb,parse_mode=None)
        except Exception:
            pass
    return await target.reply_text(text, reply_markup=kb)

async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    group_tracker(update)
    # Group /start: configurable group text
    if update.effective_chat.type in ('group','supergroup'):
        player_for(update.effective_user)
        gtxt = get_setting('start_group_text') or '🐉 برای باز کردن پنل بنویس: پنل اژدها'
        await update.message.reply_text(gtxt)
        return
    if update.effective_chat.type == 'private':
        clear_owner_state(update.effective_user.id)
        with db() as c: c.execute('DELETE FROM clan_creation_state WHERE user_id=?',(update.effective_user.id,))
        try:
            context.user_data.clear()
        except Exception:
            pass
    if is_owner(update.effective_user) and update.effective_chat.type=='private':
        await update.message.reply_text(
            '🛠 پنل مالک DRAGON REALM V5\n'
            'همه ابزارهای مدیریت فقط از پیوی قابل استفاده‌اند.\n'
            'هر عملیات قبلی لغو شد — از نو شروع کن.',
            reply_markup=owner_keyboard(update.effective_user.id)
        )
        return
    player_for(update.effective_user)
    # Forced join check (private only)
    if not await ensure_force_join(update, context):
        return
    await send_welcome(update.message, update.effective_user)

async def send_profile(target,p,markup=None):
    if not p['has_dragon']:
        await target.reply_text('این بخش در دسترس نیست',reply_markup=markup or main_keyboard(p['user_id'])); return
    d=dragon_meta(p['dragon_key'])
    stage={'egg':'تخم','baby':'بچه','adult':'بالغ'}.get(p['dragon_stage'],'اژدها')
    txt=(f"🐉 <b>{p['dragon_name']}</b>\nمرحله: {stage}\nنژاد: {d.get('name','نامشخص')}\n"
         f"سطح: {p['level']} | XP: {p['xp']}\n❤️ جان: {p['hp']}/{p['max_hp']}\n⚔️ قدرت: {p['power']}\n"
         f"⚡ انرژی: {p['energy']}/{p.get('energy_capacity',2000)}\n💎 الماس: {p.get('diamonds',0)} | 🪙 سکه: {p['coins']}\n🌪 چابکی: {p.get('agility',0)} | 🔥 شعله: {p.get('flame',0)} | 🛡 دفاع: {p.get('dragon_skin',0)}\n☠️ کیل: {p['wins']}")
    await target.reply_text(player_profile_html(None,p),parse_mode='HTML',reply_markup=markup or main_keyboard(p['user_id']))

async def egg_hatch_notice(bot, uid, chat_id, key, due):
    await asyncio.sleep(max(1, due-int(time.time())))
    with db() as c: row=c.execute('SELECT egg_key,egg_until FROM players WHERE user_id=?',(uid,)).fetchone()
    if not row or row['egg_key'] != key or row['egg_until'] > int(time.time()): return
    hatch_egg(uid)
    with db() as c: baby=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=1',(key,)).fetchone()
    caption=f"🐣 اژدها از تخم درآمد!\n{dragon_meta(key)['name']} حالا یک بچه‌اژدهاست.\nقدرت بچه‌اژدها از اژدهای بالغ کمتر است."
    try:
        if baby:
            if media_is_document(baby['file_id']): await bot.send_document(chat_id,media_file_id(baby['file_id']),caption=caption)
            else: await bot.send_photo(chat_id,baby['file_id'],caption=caption)
        else: await bot.send_message(chat_id,caption)
    except Exception as e: log.warning('Hatch notification failed: %s',e)

async def show_explore_options(q, uid):
    cn,ce,cl = explore_cost('normal'), explore_cost('epic'), explore_cost('legendary')
    def _lab(c):
        return 'رایگان' if c<=0 else f'{c:,} 🪙'
    kb=InlineKeyboardMarkup([
      [InlineKeyboardButton((f'normal {cn:,} 🪙' if cn>0 else 'normal free'),callback_data=user_cb(uid,'explore_normal'))],
      [InlineKeyboardButton((f'epic {ce:,} 🪙' if ce>0 else 'epic free'),callback_data=user_cb(uid,'explore_epic'))],
      [InlineKeyboardButton((f'legendary {cl:,} 🪙' if cl>0 else 'legendary free'),callback_data=user_cb(uid,'explore_legendary'))],
      [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]
    ])
    photo=get_setting('explore_photo') or panel_asset('explore')
    text=bold_visible_numbers(get_setting('explore_text') or '🧭 <b>چطوری کاوشگر؟ شروع کن ببینم</b>')
    if photo and media_is_document(photo):
        sent=await q.message.reply_document(media_file_id(photo),caption=text,parse_mode='HTML',reply_markup=kb)
    elif photo and q.message.photo:
        from telegram import InputMediaPhoto
        try: await q.edit_message_media(media=InputMediaPhoto(photo,caption=text,parse_mode='HTML'),reply_markup=kb)
        except Exception: await edit_panel(q,text,kb,parse_mode='HTML')
    elif photo:
        sent=await q.message.reply_photo(photo,caption=text,parse_mode='HTML',reply_markup=kb)
    else: await edit_panel(q,text,kb,parse_mode='HTML')

async def begin_explore(target,user,context,tier='normal',q=None):
    p=player_for(user); cost=explore_cost(tier)
    cd_until = get_explore_cooldown(user.id, tier)
    now=int(time.time())
    if cd_until > now:
        left=cd_until-now
        text=f'⏳ جعبه {tier} هنوز آماده نیست.\n{left//3600} ساعت و {(left%3600)//60} دقیقه دیگر.'
        if q: await edit_panel(q,text,back_keyboard(user.id))
        else: await target.reply_text(text,reply_markup=back_keyboard(user.id))
        return
    if not random_dragon_key():
        text='🐉 هنوز هیچ اژدهایی در قلمرو تعریف نشده. مالک باید اول از پنل مالک یک اژدها بسازد.'
        if q: await edit_panel(q,text,back_keyboard(user.id))
        else: await target.reply_text(text,reply_markup=back_keyboard(user.id))
        return
    if p['coins']<cost:
        text=f'🪙 برای این کاوش {cost} سکه لازم داری؛ موجودی تو {p["coins"]} است.'
        if q: await edit_panel(q,text,back_keyboard(user.id))
        else: await target.reply_text(text,reply_markup=back_keyboard(user.id))
        return
    if p['energy']<10:
        text='⚡ انرژی کافی نداری؛ کمی استراحت کن.'
        if q: await edit_panel(q,text,back_keyboard(user.id))
        else: await target.reply_text(text,reply_markup=back_keyboard(user.id))
        return
    update_player(user.id,energy=p['energy']-10,coins=p['coins']-cost)
    photo=get_setting('explore_photo') or panel_asset('explore')
    text='🧭 کاوش کن ببینم چی در آوردی؟\nدر حال گشتن...'
    if q:
        await edit_panel(q,text,back_keyboard(user.id))
        sent=q.message
    elif photo:
        if media_is_document(photo): sent=await target.reply_document(media_file_id(photo),caption=text,reply_markup=back_keyboard(user.id))
        else: sent=await target.reply_photo(photo,caption=text,reply_markup=back_keyboard(user.id))
    else:
        sent=await target.reply_text(text,reply_markup=back_keyboard(user.id))
    # simple wait without per-second edits (avoids freezes)
    await asyncio.sleep(EXPLORE_SECONDS)
    try:
        progress='🧭 در حال گشتن...\nچند ثانیه دیگر نتیجه مشخص می‌شود.'
        if sent.photo:
            await context.bot.edit_message_caption(chat_id=sent.chat_id,message_id=sent.message_id,caption=progress,reply_markup=back_keyboard(user.id))
        else:
            await context.bot.edit_message_text(chat_id=sent.chat_id,message_id=sent.message_id,text=progress,reply_markup=back_keyboard(user.id))
    except Exception:
        pass
    await asyncio.sleep(2)
    p=player_for(user)
    owned_keys=set()
    with db() as c:
        for r in c.execute('SELECT dragon_key FROM dragon_owned WHERE user_id=?',(user.id,)).fetchall():
            owned_keys.add(r['dragon_key'])
        for r in c.execute('SELECT dragon_key FROM user_eggs WHERE user_id=? AND hatched=0',(user.id,)).fetchall():
            owned_keys.add(r['dragon_key'])

    # First discovery always egg if empty collection
    is_first = (not p['has_dragon'] and not p['egg_key'] and not egg_rows(user.id))
    slots = player_slot_count(user.id)
    used_slots = player_dragon_count(user.id)
    slots_full = used_slots >= slots

    # rewards by tier — lower dragon chance, coins less than cost sometimes
    egg_key=None
    magic=None
    # First time: guaranteed egg chance path. Later: rare dragon, better coins.
    if is_first:
        egg_key=random_dragon_key(exclude_keys=owned_keys)
        coins=random.randint(80,160)
    elif tier=='normal':
        coins=random.randint(120,220)
        if random.random() < 0.012:
            egg_key=random_dragon_key(exclude_keys=owned_keys)
        if random.random() < 0.035:
            magic='shield'
    elif tier=='epic':
        coins=random.randint(280,480)
        if random.random() < 0.025:
            egg_key=random_dragon_key(exclude_keys=owned_keys)
        if random.random() < 0.05:
            magic=random.choice(['shield','black'])
    else:  # legendary
        coins=random.randint(500,900)
        if random.random() < 0.04:
            egg_key=random_dragon_key(exclude_keys=owned_keys)
        if random.random() < 0.07:
            magic=random.choice(['shield','black'])

    update_player(user.id,coins=p['coins']+coins)
    result_lines=[f'✨ کاوش تمام شد!\n🪙 +{coins:,} سکه']
    buttons=[[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'home'))]]
    egg_photo=None

    if egg_key and slots_full and not is_first:
        # cannot hold more — offer convert or free slot
        d=dragon_meta(egg_key)
        result_lines.append(f'🥚 یک تخم <b>{html.escape(d.get("name",egg_key))}</b> پیدا شد اما جایگاه خالی نداری!')
        result_lines.append('یک اژدها را حذف کن یا تخم را به سکه تبدیل کن.')
        buttons=[
            [InlineKeyboardButton('🪙 تبدیل به سکه',callback_data=user_cb(user.id,f'explore_convert_{egg_key}_{cost}'))],
            [InlineKeyboardButton('🗑 خالی کردن جایگاه',callback_data=user_cb(user.id,'eggs'))],
            [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'home'))]
        ]
        # stash pending egg temporarily in settings-like token
        with db() as c:
            c.execute('INSERT INTO callback_tokens(token,user_id,action,created_at) VALUES(?,?,?,?) ON CONFLICT(token) DO UPDATE SET action=excluded.action,created_at=excluded.created_at',
                      (f'pex_{user.id}', user.id, f'pending_egg:{egg_key}:{cost}', int(time.time())))
    elif egg_key:
        with db() as c:
            c.execute('INSERT INTO user_eggs(user_id,dragon_key,acquired_at,hatched) VALUES(?,?,?,0)',(user.id,egg_key,int(time.time())))
        consume_dragon_stock(egg_key)
        d=dragon_meta(egg_key)
        result_lines.append(f'🥚 یک تخم تازه پیدا کردی: <b>{html.escape(d.get("name",egg_key))}</b>')
        with db() as c:
            egg_photo_row=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=0',(egg_key,)).fetchone()
            if egg_photo_row:
                egg_photo=egg_photo_row['file_id']
        # public announcement
        try:
            title=title_text(p['level'])
            title_bit=f' {html.escape(title)}' if title!='بی‌لقب' else ''
            await context.bot.send_message(
                sent.chat_id,
                f"🎉 <b>{html.escape(user.full_name)}{title_bit}</b>\nاژدهای <b>{html.escape(d.get('name',egg_key))}</b> رو به دست آورد!",
                parse_mode='HTML')
        except Exception:
            pass

    if magic in ('shield','both'):
        add_item(user.id,'Protection Magic',1)
        result_lines.append('🛡 Protection Magic added to Equipment.')
    if magic in ('black','both'):
        add_item(user.id,'Black Magic',1)
        result_lines.append('🌑 Black Magic added to Equipment.')

    clan_progress(user.id,'explore',1)
    set_explore_cooldown(user.id, tier)
    result='\n'.join(result_lines)
    kb=InlineKeyboardMarkup(buttons)
    try:
        if egg_photo and media_is_document(egg_photo):
            await context.bot.send_document(sent.chat_id,media_file_id(egg_photo),caption=result,parse_mode='HTML',reply_markup=kb)
        elif egg_photo:
            from telegram import InputMediaPhoto
            await context.bot.edit_message_media(
                chat_id=sent.chat_id,message_id=sent.message_id,
                media=InputMediaPhoto(egg_photo,caption=result,parse_mode='HTML'),
                reply_markup=kb)
        elif sent.photo:
            await context.bot.edit_message_caption(chat_id=sent.chat_id,message_id=sent.message_id,caption=result,parse_mode='HTML',reply_markup=kb)
        else:
            await context.bot.edit_message_text(chat_id=sent.chat_id,message_id=sent.message_id,text=result,parse_mode='HTML',reply_markup=kb)
    except Exception:
        try:
            await context.bot.send_message(sent.chat_id,result,parse_mode='HTML',reply_markup=kb)
        except Exception:
            pass



def hatch_egg(uid):
    with db() as c: row=c.execute('SELECT * FROM players WHERE user_id=?',(uid,)).fetchone()
    if not row or not row['egg_key']: return
    key=row['egg_key']; d=dragon_meta(key)
    with db() as c:
        c.execute("UPDATE user_eggs SET hatched=1 WHERE id=(SELECT id FROM user_eggs WHERE user_id=? AND dragon_key=? AND hatched=0 ORDER BY id LIMIT 1)",(uid,key))
        c.execute("INSERT OR IGNORE INTO dragon_owned(user_id,dragon_key,stage,level,xp,power,hp,max_hp,energy,is_active) VALUES(?,?, 'baby',1,0,?,?,?,2000,0)",(uid,key,max(20,int(d['power']*.35)),max(100,int(d['hp']*.55)),max(100,int(d['hp']*.55))))
        c.execute("UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage='baby'",(uid,key))
        c.execute("UPDATE dragon_owned SET is_active=0 WHERE user_id=? AND NOT (dragon_key=? AND stage='baby')",(uid,key))
    baby_power=max(20,int(d['power']*.35)); baby_hp=max(100,int(d['hp']*.55))
    update_player(uid,has_dragon=1,dragon_key=key,dragon_name=d['name']+' بچه',dragon_stage='baby',power=baby_power,hp=baby_hp,max_hp=baby_hp,egg_key='',egg_until=0)
    with db() as c: c.execute('UPDATE players SET xp=xp+20 WHERE user_id=?',(uid,))

async def eggs_view(target,p):
    if p['egg_key']:
        left=max(0,p['egg_until']-int(time.time()))
        await target.reply_text(f"🥚 تخم {dragon_meta(p['egg_key'])['name']}\nقدرت: 0\nزمان باقی‌مانده: {left} ثانیه")
    else: await target.reply_text('🥚 در حال حاضر تخمی نداری.')

async def lab_view(target,p):
    if not p['has_dragon']:
        await target.reply_text('🧪 آزمایشگاه پس از به‌دست‌آوردن اژدها فعال می‌شود.'); return
    buttons=[[InlineKeyboardButton(f'⬆️ ارتقای قدرت ({250+int(p["level"])*50:,} 🪙)',callback_data='upgrade')]]
    if p['dragon_stage']=='baby': buttons.append([InlineKeyboardButton('🐉 تکامل به بالغ (500 🪙)',callback_data='evolve')])
    await target.reply_text('🧪 آزمایشگاه\nدر اینجا می‌توانی قدرت اژدها را ارتقا بدهی یا بچه‌اژدها را تکامل بدهی.',reply_markup=InlineKeyboardMarkup(buttons))

def evolve_player(p):
    if not p['has_dragon'] or p['dragon_stage']!='baby': return 'فقط بچه‌اژدها می‌تواند تکامل پیدا کند.'
    evolve_cost=500
    if p['coins']<evolve_cost: return f'برای تکامل به {evolve_cost:,} سکه نیاز داری.'
    d=dragon_meta(p['dragon_key'])
    with db() as c:
        adult=c.execute("SELECT 1 FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage='adult'",(p['user_id'],p['dragon_key'])).fetchone()
        if adult:
            c.execute("DELETE FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage='baby' AND is_active=1",(p['user_id'],p['dragon_key']))
            c.execute("UPDATE dragon_owned SET level=MAX(level,5),power=power+?,max_hp=max_hp+?,hp=MIN(max_hp+?,hp+?) WHERE user_id=? AND dragon_key=? AND stage='adult'",(max(1,d['power']//5),max(1,d['hp']//5),max(1,d['hp']//5),max(1,d['hp']//5),p['user_id'],p['dragon_key']))
        else:
            c.execute("UPDATE dragon_owned SET stage='adult' WHERE user_id=? AND dragon_key=? AND stage='baby' AND is_active=1",(p['user_id'],p['dragon_key']))
    update_player(p['user_id'],coins=p['coins']-evolve_cost,dragon_stage='adult',dragon_name=d['name'],power=d['power'],max_hp=d['hp'],hp=d['hp'],level=max(10,p['level']))
    return '✨ اژدهای تو به مرحله بالغ رسید! قدرت کاملش آزاد شد.'

def upgrade_player(p):
    if not p['has_dragon'] or p['dragon_stage']=='egg':
        return 'برای ارتقا باید حداقل یک بچه‌اژدها داشته باشی.'
    key = p.get('dragon_key') or ''
    max_level, _ = dragon_upgrade_params(key)
    cur = int(p['level'] or 1)
    if cur >= max_level:
        return f'این اژدها به سقف سطح {max_level} رسیده است.'
    upgrade_cost = calc_upgrade_cost(cur, key)
    if int(p['coins']) < upgrade_cost:
        return f'برای ارتقا به {upgrade_cost:,} سکه نیاز داری.'
    uid = int(p['user_id'])
    next_level = min(max_level, cur + 1)
    power_gain = 25
    hp_gain = max(10, int(int(p.get('max_hp') or 100) * 0.05))
    next_stage = stage_for_level(next_level, p.get('dragon_stage') or 'baby')
    d = dragon_meta(key)
    base_name = d.get('name', p.get('dragon_name') or key)
    if next_stage == 'baby':
        new_name = base_name + ' بچه'
    else:
        new_name = base_name
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        c.execute(
            'UPDATE players SET coins=coins-?,level=?,power=power+?,max_hp=max_hp+?,hp=MIN(max_hp+?,hp+?),dragon_stage=?,dragon_name=? WHERE user_id=? AND coins>=?',
            (upgrade_cost, next_level, power_gain, hp_gain, hp_gain, hp_gain, next_stage, new_name, uid, upgrade_cost)
        )
        if next_stage != p['dragon_stage'] and next_stage == 'adult':
            adult = c.execute("SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage='adult'", (uid, key)).fetchone()
            if adult:
                c.execute(
                    "UPDATE dragon_owned SET level=MAX(level,?),power=power+?,max_hp=max_hp+?,hp=MIN(max_hp+?,hp+?),is_active=1 WHERE user_id=? AND dragon_key=? AND stage='adult'",
                    (next_level, power_gain, hp_gain, hp_gain, hp_gain, uid, key)
                )
                c.execute("DELETE FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage='baby'", (uid, key))
            else:
                c.execute(
                    "UPDATE dragon_owned SET stage='adult',level=?,power=power+?,max_hp=max_hp+?,hp=MIN(max_hp+?,hp+?) WHERE user_id=? AND dragon_key=? AND stage='baby'",
                    (next_level, power_gain, hp_gain, hp_gain, hp_gain, uid, key)
                )
        else:
            c.execute(
                "UPDATE dragon_owned SET level=?,power=power+?,max_hp=max_hp+?,hp=MIN(max_hp+?,hp+?),stage=? WHERE user_id=? AND dragon_key=? AND stage=?",
                (next_level, power_gain, hp_gain, hp_gain, hp_gain, next_stage, uid, key, p['dragon_stage'])
            )
    if next_stage == 'adult' and p['dragon_stage'] != 'adult':
        return f'🐉✨ اژدها بالغ شد! سطح {next_level} | قدرت +{power_gain} | جان +{hp_gain}.'
    if next_stage == 'baby' and p['dragon_stage'] == 'egg':
        return f'🐣 بچه شد! سطح {next_level}.'
    return f'✨ ارتقا انجام شد! سطح {next_level} | قدرت +{power_gain} | جان +{hp_gain}. ({upgrade_cost:,} سکه)'

def ring_cost(stat_level):
    return ring_upgrade_cost(stat_level)

async def show_ring(target, uid, p, q=None, show_back=True):
    energy, cap, _ = ensure_ring_state(uid)
    agility=int(p.get('agility',0)); flame=int(p.get('flame',0)); skin=int(p.get('dragon_skin',0))
    health_lv = int(p.get('health_lv', 0) or 0)
    ca,cf,cs=ring_upgrade_cost(agility),ring_upgrade_cost(flame),ring_upgrade_cost(skin)
    ch = 10  # هزینه ثابت سلامت
    cap_cost=ring_capacity_cost(cap)
    text=(
        f"🐉 <b>اژدها | Dragon System</b>\n\n"
        f"🔥 انرژی اژدها: <b>{energy:,} / {cap:,}</b>\n"
        f"💠 ظرفیت انرژی: <b>{cap:,}</b> — افزایش ظرفیت با ({cap_cost:,} سکه)\n\n"
        f"⚔️ ویژگی‌های اژدها:\n\n"
        f"• 🐲 آتش اژدها: لول <b>{flame}</b> (قدرت ضربه +{flame}٪) — ارتقا: {cf}🔥\n\n"
        f"• 🌪 چابکی اژدها: لول <b>{agility}</b> (شانس جاخالی تا 30٪) — ارتقا: {ca}🔥\n\n"
        f"• 🛡 پوست اژدها: لول <b>{skin}</b> (جان +{skin*3}) — ارتقا: {cs}🔥\n\n"
        f"• ❤️ سلامت اژدها: لول <b>{health_lv}</b> — ارتقا: {ch}🔥\n\n"
        f"<i>انرژی رینگ هر 12 ساعت تا سقف پر می‌شود و جدا از انرژی نبرد است.</i>"
    )
    rows=[
        [InlineKeyboardButton(f'🌪 چابکی {ca}',callback_data=user_cb(uid,'ring_agility')),
         InlineKeyboardButton(f'🛡 پوست {cs}',callback_data=user_cb(uid,'ring_skin'))],
        [InlineKeyboardButton(f'🔥 آتش {cf}',callback_data=user_cb(uid,'ring_flame')),
         InlineKeyboardButton(f'❤️ سلامت {ch}',callback_data=user_cb(uid,'ring_health'))],
        [InlineKeyboardButton(f'💠 سقف {cap_cost//1000}k',callback_data=user_cb(uid,'ring_capacity'))],
    ]
    if show_back: rows.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))])
    kb=InlineKeyboardMarkup(rows)
    if q: await edit_panel_asset(q,text,kb,'ring',parse_mode='HTML')
    else: await target.reply_text(text,reply_markup=kb,parse_mode='HTML')


WEAPON_CATALOG={
    'wood_bow':{'name':'تیرکمان چوبی','price':1200,'level':1,'slot':'weapon','damage':0.08,'hit':65,'max_level':15},
    'ice_bow':{'name':'تیرکمان یخی','price':14000,'level':6,'slot':'weapon','damage':0.16,'hit':72,'max_level':15},
    'fire_bow':{'name':'تیرکمان آتشی','price':9000,'level':10,'slot':'weapon','damage':0.22,'hit':68,'max_level':15},
    'iron_sword':{'name':'شمشیر آهنی','price':4000,'level':4,'slot':'weapon','damage':0.18,'hit':100},
    'sword_shield':{'name':'شمشیر + سپر','price':7000,'level':8,'slot':'weapon','damage':0.13,'hit':100,'guard':8},
    'axe_shield':{'name':'تبر + سپر','price':8500,'level':10,'slot':'weapon','damage':0.18,'hit':100,'guard':10},
    'viking_axe':{'name':'تبر وایکینگی','price':11000,'level':12,'slot':'weapon','damage':0.25,'hit':100},
    'heal_potion':{'name':'معجون هیل','price':2500,'level':5,'slot':'consumable'},
    'black_magic':{'name':'جادوی سیاه','price':5000,'level':25,'slot':'consumable'},
}

def weapon_meta(item):
    """Weapon defaults merged with owner settings stored in SQLite."""
    base=WEAPON_CATALOG.get(str(item))
    if not base or base.get('slot')!='weapon': return None
    meta=dict(base)
    meta['name']=shop_item_label(item,base['name'])
    meta['price']=shop_item_price(item,base['price'])
    for field,setting in (('level',f'weapon_unlock_{item}'),('hit',f'weapon_hit_{item}'),('guard',f'weapon_guard_{item}')):
        raw=get_setting(setting)
        if raw is not None:
            try: meta[field]=int(float(raw))
            except (TypeError,ValueError): pass
    raw=get_setting(f'weapon_damage_{item}')
    if raw is not None:
        try: meta['damage']=max(0.0,float(raw)/100.0)
        except (TypeError,ValueError): pass
    raw=get_setting(f'weapon_max_level_{item}')
    try: meta['max_level']=max(1,min(1000,int(raw))) if raw is not None else int(base.get('max_level',15))
    except (TypeError,ValueError): meta['max_level']=int(base.get('max_level',15))
    return meta


def weapon_upgrade_cost(item,level):
    raw=get_setting(f'weapon_upgrade_base_{item}')
    try: base=max(0,int(raw)) if raw is not None else (1500 if item=='fire_bow' else 1000)
    except (TypeError,ValueError): base=1500 if item=='fire_bow' else 1000
    return base*max(1,int(level))


def equipped_weapon(uid):
    with db() as c: row=c.execute("SELECT e.item,COALESCE(l.level,e.level,1) AS level FROM player_equipment e LEFT JOIN player_weapon_levels l ON l.user_id=e.user_id AND l.item=e.item WHERE e.user_id=? AND e.slot='weapon'",(int(uid),)).fetchone()
    return dict(row) if row else None

def weapon_combat_stats(uid):
    equipped=equipped_weapon(uid)
    if not equipped: return {'item':'','name':'','damage':0.0,'hit':100,'guard':0,'level':1}
    player_level=1
    with db() as c:
        row=c.execute('SELECT level FROM players WHERE user_id=?',(int(uid),)).fetchone()
        if row: player_level=int(row['level'] or 1)
    meta=weapon_meta(equipped['item']) or {}
    required=setting_int(f'weapon_unlock_{equipped["item"]}',int(meta.get('level',1)),1,2000)
    if player_level<required: return {'item':'','name':'','damage':0.0,'hit':100,'guard':0,'level':1}
    level=max(1,int(equipped.get('level',1)))
    damage=float(meta.get('damage',0))*(1+0.025*(level-1))
    hit=min(99,int(meta.get('hit',100))+min(34,(level-1)*2.5))
    return {'item':equipped['item'],'name':meta.get('name',equipped['item']),'damage':damage,'hit':hit,'guard':int(meta.get('guard',0)),'level':level}

def bow_ammo_state(uid,item):
    if item not in ('wood_bow','ice_bow','fire_bow'): return (0,0)
    default_cap=10 if item=='wood_bow' else 3
    with db() as c:
        c.execute('INSERT OR IGNORE INTO weapon_ammo(user_id,item,ammo,capacity) VALUES(?,?,0,?)',(int(uid),item,default_cap))
        row=c.execute('SELECT ammo,capacity FROM weapon_ammo WHERE user_id=? AND item=?',(int(uid),item)).fetchone()
    return (int(row['ammo']),int(row['capacity'])) if row else (0,default_cap)

def setting_int(key,default,minimum=0,maximum=1000000):
    raw=get_setting(key)
    try: return max(minimum,min(maximum,int(raw))) if raw is not None else default
    except (TypeError,ValueError): return default

def ice_block_message():
    return html.escape(str(get_setting('ice_block_text') or 'با تیر ERFAN یخ زدی کمی صبر کن  ! ❄️')[:300])

async def show_weapon_detail(q,uid,item,source='bag'):
    meta=weapon_meta(item)
    if not meta:
        await edit_panel(q,'این سلاح پیدا نشد.',back_keyboard(uid)); return
    p=player_for(q.from_user)
    with db() as c:
        inv=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(uid,item)).fetchone()
        lv=c.execute('SELECT level FROM player_weapon_levels WHERE user_id=? AND item=?',(uid,item)).fetchone()
        eq=c.execute("SELECT item FROM player_equipment WHERE user_id=? AND slot='weapon'",(uid,)).fetchone()
    level=max(1,int(lv['level'])) if lv else 1
    mx=int(meta.get('max_level',15)); owned=bool(inv and int(inv['amount'])>0); active=bool(eq and eq['item']==item)
    cost=weapon_upgrade_cost(item,level)
    is_bow=item in ('wood_bow','ice_bow','fire_bow')
    hit=min(99,int(meta.get('hit',100))+min(34,(level-1)*2.5)) if is_bow else 100
    miss=100-hit if is_bow else 0
    current_damage=float(meta['damage'])*(1+0.025*(level-1))
    body=(f'⚔️ <b>{html.escape(meta["name"])}</b>\n\n'
          f'💥 قدرت پایه: <b>{meta["damage"]*100:.1f}%</b>\n'
          f'⚔️ قدرت فعلی: <b>{current_damage*100:.1f}%</b>\n'
          f'🎯 دقت فعلی: <b>{hit}%</b>\n'
          f'💨 احتمال خطا: <b>{miss}%</b>\n'
          f'🛡 دفاع: <b>{int(meta.get("guard",0))}%</b>\n'
          f'🔓 سطح بازشدن: <b>{int(meta["level"])}</b>\n'
          f'🪙 قیمت فروشگاه: <b>{int(meta["price"]):,}</b>\n'
          f'⭐ سطح ارتقا: <b>{level}/{mx}{" (Max)" if level>=mx else ""}</b>\n'
          f'⬆️ هزینه ارتقای بعدی: <b>{cost:,}</b> سکه\n'
          f'وضعیت: <b>{"تجهیز شده" if active else ("در موجودی" if owned else "خریداری نشده")}</b>')
    custom_upgrade=get_setting(f'weapon_upgrade_text_{item}')
    if custom_upgrade:
        body=html.escape(str(custom_upgrade)[:1200])
        replacements={'اسم_آیتم':html.escape(meta['name']),'سطح_فعلی':str(level),'سطح_حداکثر':str(mx),'هزینه':f'{cost:,}','قدرت':f'{current_damage*100:.1f}%','دقت':f'{hit}%','قیمت':f'{int(meta["price"]):,}'}
        for token,value in replacements.items(): body=body.replace(token,value)
    buttons=[]
    unlock_level=setting_int(f'weapon_unlock_{item}',int(meta.get('level',1)),1,2000)
    item_locked=int(p.get('level',1))<unlock_level
    if item_locked:
        body+=f'\n🔒 قفل سطحی: برای استفاده باید به سطح {unlock_level} برسی.'
    if item in ('wood_bow','ice_bow','fire_bow') and owned and not item_locked:
        ammo,cap=bow_ammo_state(uid,item)
        body+=f'\n🏹 مهمات: <b>{ammo}/{cap}</b>'
        body+=f'\n🎯 ظرفیت مهمات: <b>{cap}/10</b>'
        buttons.append([InlineKeyboardButton(f'➕ خرید تیر · {setting_int("arrow_price_"+item,200,0):,} سکه',callback_data=user_cb(uid,'buy_arrow_'+item))])
        if cap<10 and item!='wood_bow':
            cap_cost=setting_int('arrow_capacity_cost_'+item,1500,0)
            buttons.append([InlineKeyboardButton(f'⬆️ افزایش ظرفیت · {cap_cost:,} سکه',callback_data=user_cb(uid,'upgrade_ammo_'+item))])
    if owned and not active and not item_locked: buttons.append([InlineKeyboardButton('⚔️ تجهیز',callback_data=user_cb(uid,'equip_'+item))])
    elif active: buttons.append([InlineKeyboardButton('✅ تجهیز شده',callback_data=user_cb(uid,'bag'))])
    elif source=='shop' and int(p.get('level',1))>=int(meta['level']):
        buttons.append([InlineKeyboardButton(f'🛒 خرید · {int(meta["price"]):,} سکه',callback_data=user_cb(uid,'buy_'+item))])
    if owned and level<mx and not item_locked: buttons.append([InlineKeyboardButton(f'⬆️ ارتقا · {cost:,} سکه',callback_data=user_cb(uid,'upgrade_weapon_'+item))])
    buttons.append([InlineKeyboardButton('⬅️ بازگشت به تجهیزگاه' if source=='bag' else '⬅️ بازگشت به فروشگاه',callback_data=user_cb(uid,'bag' if source=='bag' else 'shop'))])
    await edit_panel_asset(q,body,InlineKeyboardMarkup(buttons),f'weapon_{item}',parse_mode='HTML')


async def shop_view(q, uid):
    p=player_for(q.from_user)
    rows=[]
    for key,base in WEAPON_CATALOG.items():
        if str(get_setting(f'shop_hidden_{key}') or '0')=='1': continue
        meta=weapon_meta(key) if base.get('slot')=='weapon' else dict(base)
        price=shop_item_price(key,meta['price']); level=setting_int(f'weapon_unlock_{key}',int(meta['level']),1,2000)
        label=shop_item_label(key,meta['name'])
        locked=int(p.get('level',1))<level
        prefix='🔒 ' if locked else '🛒 '
        if meta.get('slot')=='weapon':
            if key in ('wood_bow','ice_bow','fire_bow'):
                with db() as c: owned_row=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(uid,key)).fetchone()
                if owned_row and int(owned_row['amount'])>0:
                    if locked:
                        rows.append([InlineKeyboardButton(f'🔒 {label} · نیاز به سطح {level}',callback_data=user_cb(uid,f'weapon_info_shop_{key}'))])
                    else:
                        ammo,cap=bow_ammo_state(uid,key)
                        rows.append([InlineKeyboardButton(f'🏹 {label} · تیر {ammo}/{cap}',callback_data=user_cb(uid,f'weapon_info_shop_{key}'))])
                        rows.append([InlineKeyboardButton(f'➕ خرید تیر · {setting_int("arrow_price_"+key,200,0):,} سکه',callback_data=user_cb(uid,'buy_arrow_'+key))])
                    continue
            rows.append([InlineKeyboardButton(f'{prefix}{label} · سطح {level} · {price:,} 🪙',callback_data=user_cb(uid,f'weapon_info_shop_{key}')),
                         InlineKeyboardButton('🛒 خرید',callback_data=user_cb(uid,f'buy_{key}'))])
        else:
            if key=='black_magic':
                rows.append([InlineKeyboardButton(f'{prefix}{label} · سطح {level} · {price:,} 🪙',callback_data=user_cb(uid,'shop_item_info_black_magic')),InlineKeyboardButton('🛒 خرید',callback_data=user_cb(uid,'buy_black_magic'))])
            else:
                rows.append([InlineKeyboardButton(f'{prefix}{label} · سطح {level} · {price:,} 🪙',callback_data=user_cb(uid,f'buy_{key}'))])
    for key,price,label in (('potion',200,'❤️ معجون هیل کوچک'),('energy',150,'⚡ شارژ انرژی +500')):
        if str(get_setting(f'shop_hidden_{key}') or '0')=='1': continue
        price=shop_item_price(key,price)
        rows.append([InlineKeyboardButton(f'{label} | {price:,} 🪙',callback_data=user_cb(uid,f'buy_{key}'))])
    rows.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))])
    await edit_panel_asset(q,'🏪 <b>بازارچه</b>\nبرای باز کردن آیتم‌های قفل‌شده باید سطح لازم را بگیری. برای دیدن مشخصات هر سلاح روی «اطلاعات» بزن.',InlineKeyboardMarkup(rows),'shop',parse_mode='HTML')


async def buy_item(q, uid, item):
    p=player_for(q.from_user)
    if item in WEAPON_CATALOG:
        if str(get_setting(f'shop_hidden_{item}') or '0')=='1':
            await safe_callback_answer(q,'این کالا فعلاً از فروشگاه برداشته شده است.',show_alert=True); return
        meta=weapon_meta(item) if WEAPON_CATALOG[item].get('slot')=='weapon' else dict(WEAPON_CATALOG[item]); meta['name']=shop_item_label(item,meta['name']); price=shop_item_price(item,meta['price'])
        unlock_level=setting_int(f'weapon_unlock_{item}',int(meta['level']),1,2000)
        if int(p.get('level',1))<unlock_level:
            await safe_callback_answer(q,f'🔒 هنوز این آیتم رو باز نکردی؛ سطح لازم {unlock_level} است.',show_alert=False); return
        if int(p['coins'])<price:
            await edit_panel(q,f'❌ سکه کافی نداری؛ قیمت {meta["name"]}: {price:,} سکه.',back_keyboard(uid)); return
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            changed=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(price,uid,price)).rowcount
            if not changed:
                await safe_callback_answer(q,'موجودی سکه تغییر کرده؛ دوباره تلاش کن.',show_alert=True); return
            c.execute('INSERT INTO inventory(user_id,item,amount) VALUES(?,?,1) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+1',(uid,item))
            if item in ('wood_bow','ice_bow','fire_bow'):
                cap=10 if item=='wood_bow' else 3
                c.execute('INSERT OR IGNORE INTO weapon_ammo(user_id,item,ammo,capacity) VALUES(?,?,0,?)',(uid,item,cap))
        create_local_backup(force=True)
        fresh=player_for(q.from_user)
        await edit_panel(q,f'✅ <b>{meta["name"]}</b> خریداری شد و در تجهیزگاه قرار گرفت.\n🪙 موجودی: <b>{fresh["coins"]:,}</b>',InlineKeyboardMarkup([[InlineKeyboardButton('📯 رفتن به تجهیزگاه',callback_data=user_cb(uid,'bag'))],[InlineKeyboardButton('⬅️ بازارچه',callback_data=user_cb(uid,'shop'))]]),parse_mode='HTML'); return
    if str(get_setting(f'shop_hidden_{item}') or '0')=='1':
        await safe_callback_answer(q,'این کالا فعلاً از فروشگاه برداشته شده است.',show_alert=True); return
    defaults={'potion':(200,'معجون هیل کوچک'),'energy':(150,'شارژ انرژی +500')}
    if item not in defaults:
        await edit_panel(q,'این کالا در فروشگاه وجود ندارد.',back_keyboard(uid)); return
    price=shop_item_price(item,defaults[item][0]); label=shop_item_label(item,defaults[item][1])
    if int(p['coins'])<price:
        await edit_panel(q,f'❌ سکه کافی نداری؛ قیمت {label}: {price:,} سکه.',back_keyboard(uid)); return
    if item=='potion':
        with db() as c: st=c.execute('SELECT frozen_until FROM pvp_status WHERE user_id=?',(uid,)).fetchone()
        if st and int(st['frozen_until'])>int(time.time()):
            await safe_callback_answer(q,ice_block_message(),show_alert=False); return
    if item=='potion' and not p['has_dragon']:
        await edit_panel(q,'برای استفاده از معجون، اول باید اژدها داشته باشی.',back_keyboard(uid)); return
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        changed=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(price,uid,price)).rowcount
        if not changed:
            await safe_callback_answer(q,'موجودی سکه تغییر کرده؛ دوباره تلاش کن.',show_alert=True); return
        if item=='potion':
            c.execute('UPDATE players SET hp=MIN(max_hp,hp+500) WHERE user_id=?',(uid,))
            c.execute('UPDATE dragon_owned SET hp=(SELECT hp FROM players WHERE user_id=?) WHERE user_id=? AND is_active=1',(uid,uid))
        else:
            c.execute('UPDATE players SET energy=MIN(energy_capacity,energy+500) WHERE user_id=?',(uid,))
            c.execute('UPDATE dragon_owned SET energy=(SELECT energy FROM players WHERE user_id=?) WHERE user_id=? AND is_active=1',(uid,uid))
    fresh=player_for(q.from_user)
    await edit_panel(q,f'✅ {label} استفاده شد.\n🪙 موجودی: {fresh["coins"]:,} سکه',back_keyboard(uid))


async def pvp_attack(update,context):
    msg=update.effective_message; attacker=update.effective_user; target_msg=msg.reply_to_message
    if not target_msg or not target_msg.from_user:
        await msg.reply_text('برای حمله، روی پیام بازیکن موردنظر ریپلای کن و بنویس «اژدها حمله».'); return
    defender=target_msg.from_user
    if defender.is_bot or defender.id==attacker.id:
        await msg.reply_text('❌ هدف حمله معتبر نیست.'); return
    peace=peace_active(attacker.id, defender.id)
    if peace:
        penalty=int(peace['penalty'] or 0)
        a0=player_for(attacker)
        if int(a0.get('coins',0)) < penalty:
            await msg.reply_text(f'موجودی تو کافی نیست ، موجودی : {int(a0.get("coins",0))}'); return
        with db() as c:
            c.execute('UPDATE players SET coins=MAX(0,coins-?) WHERE user_id=?',(penalty, attacker.id))
            c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(penalty, defender.id))
            c.execute('UPDATE peaces SET active=0 WHERE id=?',(peace['id'],))
            c.execute('INSERT INTO peace_cooldown(user_id,until_at) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET until_at=excluded.until_at',
                      (attacker.id, int(time.time())+3600))
            c.execute('INSERT INTO peace_cooldown(user_id,until_at) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET until_at=excluded.until_at',
                      (defender.id, int(time.time())+3600))
        await msg.reply_text(f'⚠️ پیمان دوستی شکست! {penalty:,} سکه جریمه از مهاجم به طرف مقابل منتقل شد.\nتا 1 ساعت نمی‌توانید پیمان جدید ببندید.')
        # continue attack after breaking peace
    a=player_for(attacker); d=player_for(defender); now=int(time.time())
    with db() as c:
        frozen=c.execute('SELECT frozen_until,ice_debuff_until,cooldown_bonus FROM pvp_status WHERE user_id=?',(attacker.id,)).fetchone()
    if frozen and int(frozen['frozen_until'])>now:
        await msg.reply_text('<b>'+ice_block_message()+'</b>',parse_mode='HTML'); return
    a = ensure_battle_dragon(attacker.id) or a
    d = ensure_battle_dragon(defender.id) or d
    attacker_dragon_ready=can_battle_dragon(a) and int(a.get('sleep_until',0) or 0)<=now
    weapon=weapon_combat_stats(attacker.id)
    weapon_only=not attacker_dragon_ready
    if weapon_only and not weapon.get('item'):
        if can_battle_dragon(a) and int(a.get('sleep_until',0) or 0)>now:
            await msg.reply_text('<b>اژدهات در حال استراحته؛ برای حمله باید یک سلاح تجهیز کنی.</b>',parse_mode='HTML')
        else:
            await msg.reply_text('<b>اژدهایی نداری بخوای باهاش حمله کنی 🥀 همین الان کاوش بزن</b>',parse_mode='HTML')
        return
    if not can_battle_dragon(d):
        await msg.reply_text('<b>اژدهایی برای حمله نداره چطور دلت میاد ؟ 🥀</b>',parse_mode='HTML'); return
    if weapon_only:
        a=dict(a)
        a['dragon_name']=''
        a['dragon_key']=''
        a['dragon_stage']='none'
        a['power']=0
        a['flame']=0
    if d['dead_until']>now:
        left=d['dead_until']-now
        sent=await msg.reply_text(f'☠️ {html.escape(defender.full_name)} مرده و {left//60} دقیقه و {left%60} ثانیه دیگه می‌تونی بهش حمله کنی.', parse_mode='HTML')
        asyncio.create_task(countdown_message(context.bot,sent.chat_id,sent.message_id,d['dead_until'], '💤 این کاربر هنوز در دوره بازیابی است.'))
        return
    if a['dead_until']>now:
        left=a['dead_until']-now; await msg.reply_text(f'☠️ تو مردی! {left//60} دقیقه و {left%60} ثانیه دیگه با سلامت کامل دوباره زنده می‌شی.'); return
    cooldown=min(30,10+int(a.get('pvp_score',0))//5)
    if frozen and int(frozen['ice_debuff_until'])>now:
        cooldown+=max(0,int(frozen['cooldown_bonus'] or 5))
    if now-a['last_attack']<cooldown: await msg.reply_text(f'⏳ فعلاً یکم صبر کن؛ {cooldown-(now-a["last_attack"])} ثانیه دیگه می‌تونی دوباره حمله کنی.'); return
    if not weapon_only and a['energy']<10: await msg.reply_text('⚡ انرژی کافی نداری.'); return
    energy_ratio=max(.0,min(1.0,a['energy']/max(1,int(a.get('energy_capacity',2000))))) if not weapon_only else 1.0
    if weapon['item'] in ('wood_bow','ice_bow','fire_bow'):
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            used=c.execute('UPDATE weapon_ammo SET ammo=ammo-1 WHERE user_id=? AND item=? AND ammo>0',(attacker.id,weapon['item'])).rowcount
            remaining=c.execute('SELECT ammo FROM weapon_ammo WHERE user_id=? AND item=?',(attacker.id,weapon['item'])).fetchone()
            if used and remaining and int(remaining['ammo'])==0:
                c.execute("DELETE FROM player_equipment WHERE user_id=? AND slot='weapon' AND item=?",(attacker.id,weapon['item']))
        if not used:
            with db() as c: c.execute("DELETE FROM player_equipment WHERE user_id=? AND slot='weapon' AND item=?",(attacker.id,weapon['item']))
            await msg.reply_text('<b>تیری نداری بخوای از تیرکمان استفاده کنی !</b>',parse_mode='HTML'); return
    with db() as c: black_row=c.execute("SELECT charges FROM magic_effects WHERE user_id=? AND effect='black' AND charges>0",(attacker.id,)).fetchone()
    black_charges=int(black_row['charges']) if black_row else 0
    black_used=False
    if weapon['item'] in ('wood_bow','ice_bow','fire_bow') and random.randint(1,100)>weapon['hit']:
        await msg.reply_text(f'🏹 تیر {html.escape(weapon["name"])} به هدف نخورد! سطح بالاتر دقت بیشتری می‌دهد.',parse_mode='HTML'); return
    if weapon_only:
        base_weapon_power=setting_int('weapon_only_base_damage',60,1,100000)
        dmg=max(1,int((base_weapon_power+int(weapon.get('level',1))*5)*(1+float(weapon.get('damage',0)))*random.uniform(.70,1.10)))
    else:
        dmg=max(1,int(a['power']*(1+int(a.get('flame',0))*.01+weapon['damage'])*(.10+.90*energy_ratio)*random.uniform(.45,.75)))
    weapon_extra=0
    if weapon['item']=='fire_bow':
        weapon_extra=max(1,int(dmg*.12)); dmg+=weapon_extra
    elif weapon['item']=='ice_bow':
        weapon_extra=max(1,int(dmg*.08)); dmg+=weapon_extra
    # Defender's dragon traits can dodge or mitigate a portion of incoming damage.
    # چابکی: شانس جاخالی 10 تا 30 درصد
    agi = int(d.get('agility', 0))
    dodge_chance = min(30, agi) if agi >= 10 else (10 if agi > 0 else 0)
    defender_weapon=weapon_combat_stats(defender.id)
    guard_chance = min(70, int(d.get('dragon_skin', 0)) // 2 + defender_weapon['guard'])
    guarded = random.randint(1, 100) <= guard_chance
    guard_pct = min(70, 20 + int(d.get('dragon_skin', 0)) // 5) if guarded else 0
    offline_armor = 0
    with db() as c:
        arm = c.execute("SELECT expires_at FROM magic_effects WHERE user_id=? AND effect='offline_armor' AND expires_at>?",
                        (defender.id, int(time.time()))).fetchone()
        if arm:
            offline_armor = 35
    dodged = random.randint(1, 100) <= dodge_chance
    if dodged:
        dmg = 0
    else:
        if black_charges>0:
            dmg += max(1,int(dmg*.25)); black_used=True
            with db() as c: c.execute("UPDATE magic_effects SET charges=MAX(0,charges-1) WHERE user_id=? AND effect='black' AND charges>0",(attacker.id,))
        if guarded:
            dmg = max(1, int(dmg * (100 - guard_pct) / 100))
        if offline_armor:
            dmg = max(1, int(dmg * (100 - offline_armor) / 100))
    if not weapon_only and a['dragon_stage'] == 'baby' and dmg > 0:
        dmg = max(1, int(dmg * .55))
    actual_dmg=min(dmg,max(0,int(d['hp'])))
    new_hp=max(0,int(d['hp'])-actual_dmg); won=new_hp==0
    boss_counter=0; boss_counter_name=''
    if not won:
        with db() as c:
            defender_boss=c.execute('SELECT name,power FROM player_bosses WHERE owner_id=? AND active=1 ORDER BY power DESC LIMIT 1',(defender.id,)).fetchone()
        if defender_boss and int(defender_boss['power'])>int(a['power']):
            boss_counter_name=defender_boss['name']
            boss_counter=random.randint(max(1,int(defender_boss['power']*.12)),max(1,int(defender_boss['power']*.28)))
            new_attacker_hp=max(0,int(a['hp'])-boss_counter)
            update_player(attacker.id,hp=new_attacker_hp,dead_until=(now+PVP_RESPAWN_SECONDS if new_attacker_hp<=0 else a['dead_until']))

    clan_progress(attacker.id,'pvp',1)
    # Scale loot with defender wallet (8–18%), min floor; bank stays protected
    wallet = max(0, int(d['coins']))
    pct = 0.08 + min(0.10, wallet / 500000 * 0.10)
    stolen = min(wallet, max(80, int(wallet * pct)))
    if wallet < 50:
        stolen = wallet

    attacker_title=title_text(a['level']); defender_title=title_text(d['level'])
    at=f' <b>{html.escape(attacker_title)}</b>' if attacker_title!='بی‌لقب' else ''
    dt=f' <b>{html.escape(defender_title)}</b>' if defender_title!='بی‌لقب' else ''
    if weapon_only:
        dialogue=''
    else:
        dialogue_template=get_dragon_dialogue(a['dragon_key'])
        dialogue=render_battle_dialogue(dialogue_template,target_name=defender.full_name,attacker_name=attacker.full_name,dragon_name=a['dragon_name'],boss_name='')
    if weapon['item']=='ice_bow' and not dodged:
        freeze_seconds=setting_int('ice_freeze_seconds',5,1,3600)
        debuff_seconds=setting_int('ice_debuff_minutes',1,1,1440)*60
        cooldown_bonus=setting_int('ice_cooldown_bonus',5,0,3600)
        with db() as c:
            c.execute('INSERT INTO pvp_status(user_id,frozen_until,ice_debuff_until,cooldown_bonus) VALUES(?,?,?,?) ON CONFLICT(user_id) DO UPDATE SET frozen_until=MAX(frozen_until,excluded.frozen_until),ice_debuff_until=MAX(ice_debuff_until,excluded.ice_debuff_until),cooldown_bonus=excluded.cooldown_bonus',(defender.id,now+freeze_seconds,now+debuff_seconds,cooldown_bonus))
    weapon_line=''; weapon_damage_label='ضربه اژدهایی'
    black_line='🌑 جادوی سیاه قدرت ضربه را افزایش داد!\n' if black_used else ''
    if weapon['item']=='fire_bow':
        weapon_line=f'🔥 تیر {html.escape(weapon["name"])} که {html.escape(attacker.full_name)} پرتاب کرده بود، تو تن {html.escape(defender.full_name)} شعله‌ور شد! {html.escape(defender.full_name)} تیر رو بیرون کشید، ولی هنوز درد داره.\n'
        weapon_damage_label=f'ضربه {html.escape(weapon["name"])} + حمله اژدها'
    elif weapon['item']=='ice_bow':
        weapon_line=''
        weapon_damage_label=f'ضربه {html.escape(weapon["name"])} + حمله اژدها'
    elif weapon['item']=='wood_bow':
        weapon_line=f'🏹 تیر {html.escape(attacker.full_name)} پرتاب شد سمت {html.escape(defender.full_name)} وایکینگ!\n'
        if weapon_only: weapon_line=f'🏹 تیر {html.escape(attacker.full_name)} اژدها سوار پرتاب شد سمت {html.escape(defender.full_name)} وایکینگ!\n'
        weapon_damage_label='ضربه تیر + حمله اژدها'
    elif weapon['item']=='viking_axe':
        weapon_line=f'🪓 تبر {html.escape(attacker.full_name)} به تن {html.escape(defender.full_name)} وایکینگ برخورد کرد!\n{html.escape(defender.full_name)} وایکینگ فریادی کشید و تبر رو از تنش بیرون آورد، ولی هنوز درد داره!\n'
        weapon_damage_label='ضربه تبر + حمله اژدها'
    elif weapon['item']=='axe_shield':
        weapon_line=f'🪓 {html.escape(weapon["name"])} {html.escape(attacker.full_name)} به حریف برخورد کرد!\n'
        weapon_damage_label=f'ضربه {html.escape(weapon["name"])} + حمله اژدها'
    elif weapon['item'] in ('iron_sword','sword_shield'):
        weapon_line=f'⚔️ {html.escape(weapon["name"])} {html.escape(attacker.full_name)} به حریف برخورد کرد!\n'
        weapon_damage_label=f'ضربه {html.escape(weapon["name"])} + حمله اژدها'
    weapon_line=black_line+weapon_line
    if weapon['item']=='wood_bow' and not won and not dodged:
        weapon_line += f'{html.escape(defender.full_name)} هنوز وایساده\n'
    if weapon_only:
        weapon_damage_label=('ضربه تیر' if weapon['item']=='wood_bow' else f'ضربه {html.escape(weapon["name"])}')
    weapon_damage_unit='دمیج' if weapon['item']=='wood_bow' else 'واحد ویرانی'
    custom_hit=get_setting(f'weapon_hit_text_{weapon["item"]}') if weapon['item'] else None
    if custom_hit and weapon['item']!='ice_bow':
        custom_hit=html.escape(str(custom_hit)[:1000])
        custom_hit=custom_hit.replace('اسم_مهاجم',html.escape(attacker.full_name)).replace('اسم_حریف',html.escape(defender.full_name)).replace('اسم_آیتم',html.escape(weapon['name'])).replace('مقدار_دمیج',str(actual_dmg)).replace('{damage}',str(actual_dmg))
        weapon_line=black_line+custom_hit+'\n'
    if won:
        update_player(defender.id,hp=0,dead_until=now+PVP_RESPAWN_SECONDS,coins=d['coins']-stolen)
        update_player(attacker.id,coins=a['coins']+stolen+max(150,stolen//3),wins=a['wins']+1,pvp_score=a.get('pvp_score',0)+1,pvp_level=1+((a.get('pvp_score',0)+1)//5),energy=(max(0,a['energy']-10) if not weapon_only else a['energy']),last_attack=now)
        if not weapon_only: await warn_zero_energy_once(context.bot,attacker.id,max(0,a['energy']-10))
        await award_levels_with_title_notice(context.bot,attacker.id,1,update.effective_chat.id,msg.message_id)
        await award_xp_with_title_notice(context.bot,defender.id,15,update.effective_chat.id)
        clan_progress(attacker.id,'win',1)
        at_title=title_text(a['level']); df_title=title_text(d['level'])
        await msg.reply_text(bold_visible_numbers(
            f"[ <b>{html.escape(attacker.full_name)}</b> ] × [ <b>{html.escape(defender.full_name)}</b> ]\n\n"
            + (f"<b>{html.escape(attacker.full_name)}</b> با سلاح <b>{html.escape(weapon['name'])}</b> به\n" if weapon_only and weapon['item']!='wood_bow' else (f"<b>{html.escape(attacker.full_name)}</b> (اژدهای <b>{html.escape(a['dragon_name'])}</b>) به <b>{html.escape(defender.full_name)}</b> (اژدهای <b>{html.escape(d['dragon_name'])}</b>) حمله کرد! ⚔️\n\n" if not weapon_only and weapon['item']=='wood_bow' else (f"<b>{html.escape(attacker.full_name)}</b> {html.escape(at_title if at_title!='بی‌لقب' else '')} اژدهای <b>{html.escape(a['dragon_name'])}</b> به\n" if not weapon_only else "")))
            + (f"" if weapon['item']=='wood_bow' else f"                   <b>{html.escape(defender.full_name)}</b> {html.escape(df_title if df_title!='بی‌لقب' else '')} اژدهای <b>{html.escape(d['dragon_name'])}</b> حمله کرد !\n\n")
            + weapon_line +
            f"💥 {weapon_damage_label}: <b>{actual_dmg:,}</b> {weapon_damage_unit}\n"
            f"☠️ <b>{html.escape(defender.full_name)}</b> شکست خورد!\n"
            f"+{stolen+100:,} 🪙 و +1 سطح گرفتی\n"
            f"💤 {html.escape(defender.full_name)} 5 دقیقه دیگه زنده می‌شه."),parse_mode='HTML')
    else:
        update_player(defender.id,hp=new_hp)
        reward_min,reward_max=pvp_hit_reward_bounds()
        reward=random.randint(reward_min,reward_max) if actual_dmg>0 else 0
        update_player(attacker.id,energy=(max(0,a['energy']-10) if not weapon_only else a['energy']),last_attack=now,coins=a['coins']+reward)
        if not weapon_only: await warn_zero_energy_once(context.bot,attacker.id,max(0,a['energy']-10))
        await award_xp_with_title_notice(context.bot,attacker.id,10,update.effective_chat.id)
        at_title=title_text(a['level']); df_title=title_text(d['level'])
        if dodged:
            at_title_s = title_text(a['level']); df_title_s = title_text(d['level'])
            if weapon_only:
                dodge_line = (f"🌪 {html.escape(defender.full_name)} اژدهای {html.escape(d['dragon_name'])} "
                              f"از حمله {html.escape(attacker.full_name)} با سلاح {html.escape(weapon['name'])} جاخالی داد!\n")
            else:
                dodge_line = (f"🌪 {html.escape(defender.full_name)} {html.escape(df_title_s if df_title_s!='بی‌لقب' else '')} "
                              f"اژدهای {html.escape(d['dragon_name'])} از حمله "
                              f"{html.escape(attacker.full_name)} {html.escape(at_title_s if at_title_s!='بی‌لقب' else '')} "
                              f"اژدهای {html.escape(a['dragon_name'])} جاخالی داد!\n")
        elif guarded:
            dodge_line = f"🛡 پوست اژدهای حریف {guard_pct}٪ از آسیب را گرفت.\n"
        else:
            dodge_line = ''
        if offline_armor and not dodged:
            dodge_line += "🛡 زره آفلاین 39٪ آسیب را دفع کرد.\n"
        low_hp_line = ''
        if new_hp * 4 <= max(1,int(d['max_hp'])):
            low_hp_line = f"\n⚠️ <b>{html.escape(defender.full_name)}</b> به مرز نابودی رسیده...\nآیا می‌تواند از این نبرد مرگبار جان سالم به در ببرد؟"
        await msg.reply_text(bold_visible_numbers(
            f"[ <b>{html.escape(attacker.full_name)}</b> ] × [ <b>{html.escape(defender.full_name)}</b> ]\n\n"
            + (f"<b>{html.escape(attacker.full_name)}</b> با سلاح <b>{html.escape(weapon['name'])}</b> به\n" if weapon_only and weapon['item']!='wood_bow' else (f"<b>{html.escape(attacker.full_name)}</b> (اژدهای <b>{html.escape(a['dragon_name'])}</b>) به <b>{html.escape(defender.full_name)}</b> (اژدهای <b>{html.escape(d['dragon_name'])}</b>) حمله کرد! ⚔️\n\n" if not weapon_only and weapon['item']=='wood_bow' else (f"<b>{html.escape(attacker.full_name)}</b> {html.escape(at_title if at_title!='بی‌لقب' else '')} اژدهای <b>{html.escape(a['dragon_name'])}</b> به\n" if not weapon_only else "")))
            + (f"" if weapon['item']=='wood_bow' else f"                   <b>{html.escape(defender.full_name)}</b> {html.escape(df_title if df_title!='بی‌لقب' else '')} اژدهای <b>{html.escape(d['dragon_name'])}</b> حمله کرد !\n\n")
            + weapon_line + dodge_line +
            f"💥 {weapon_damage_label}: <b>{actual_dmg:,}</b> {weapon_damage_unit}\n"
            f"{hp_remaining_text(new_hp,d['max_hp'],'جان باقی‌مانده '+defender.full_name)}"
            + low_hp_line +
            (f"\n+{reward:,} 🪙 و +10 XP گرفتی" if reward else "\nحریفت جاخالی داد؛ برای این حمله سکه‌ای نگرفتی.\n+10 XP گرفتی"),
            ),parse_mode='HTML')

    if weapon['item']=='ice_bow' and not dodged:
        freeze_seconds=setting_int('ice_freeze_seconds',5,1,3600)
        ice_text=html.escape(str(get_setting('ice_hit_text') or get_setting('weapon_hit_text_ice_bow') or '❄️ تیر یخی اسم_مهاجم به اسم_حریف اصابت کرد و او را برای مدت_فریز ثانیه منجمد کرد!')[:500])
        ice_text=ice_text.replace('اسم_مهاجم',html.escape(attacker.full_name)).replace('اسم_حریف',html.escape(defender.full_name)).replace('مدت_فریز',str(freeze_seconds)).replace('اسم_آیتم',html.escape(weapon['name'])).replace('مقدار_دمیج',str(actual_dmg)).replace('{damage}',str(actual_dmg))
        await msg.reply_text('<b>'+ice_text+'</b>',parse_mode='HTML')

async def countdown_message(bot,chat_id,message_id,deadline,final_text):
    # Edit one message once per second; never flood the chat with new messages.
    while True:
        left=deadline-int(time.time())
        if left<=0: break
        text=f'💤 زمان بازیابی باقی‌مانده: {left//60:02d}:{left%60:02d} ⏳'
        try: await bot.edit_message_text(text,chat_id=chat_id,message_id=message_id)
        except Exception: pass
        await asyncio.sleep(1)
    try: await bot.edit_message_text('✅ دوره بازیابی تمام شد؛ اکنون امکان حمله وجود دارد.',chat_id=chat_id,message_id=message_id)
    except Exception: pass

def boss_vitality(hp, max_hp):
    max_hp=max(1,int(max_hp or 1)); hp=max(0,min(max_hp,int(hp or 0)))
    filled=(hp*20 + max_hp-1)//max_hp
    return '🛑'*filled + '▫️'*(20-filled)

def boss_leaderboard(event_id, limit=3, with_coins=False, pool=None, payouts=None):
    with db() as c:
        rows = c.execute(
            """SELECT h.user_id, h.damage,
                      COALESCE(NULLIF(p.display_name,''), NULLIF(p.username,''), h.username) AS display
               FROM boss_hits h
               LEFT JOIN players p ON p.user_id=h.user_id
               WHERE h.event_id=?
               ORDER BY h.damage DESC LIMIT ?""",
            (event_id, limit)
        ).fetchall()
    if not rows:
        return '🏆 هنوز آسیبی ثبت نشده است.'
    medals = ['🥇', '🥈', '🥉']
    lines = []
    for i, r in enumerate(rows):
        medal = medals[i] if i < 3 else f'{i+1}.'
        name = html.escape(str(r['display'] or 'بازیکن'))
        dmg = int(r['damage'] or 0)
        if with_coins:
            coins = None
            if payouts and int(r['user_id']) in payouts:
                coins = int(payouts[int(r['user_id'])])
            else:
                with db() as c:
                    pr = c.execute("SELECT value FROM settings WHERE key=?", (f'boss_payout_{event_id}_{int(r["user_id"])}',)).fetchone()
                coins = int(pr['value']) if pr else 0
            lines.append(f'{medal} <b>{name}</b>  <b>{dmg:,}</b> — {coins:,} سکه')
        else:
            lines.append(f'{medal} <b>{name}</b>  <b>{dmg:,}</b>')
    head = '🏆 <b>برترین آسیب‌زننده‌ها</b>'
    if with_coins and pool is not None:
        head += f' | جایزه کل: <b>{int(pool):,}</b> سکه'
    return head + '\n' + '\n'.join(lines)


def boss_caption(boss, event_id=None, defeated=False, killer=None):
    boss = dict(boss)
    phrase = str(boss.get('attack_phrase') or 'حمله').strip() or 'حمله'
    if defeated:
        who = 'بازیکنان'
        if killer:
            who = html.escape(str(killer.get('username') or killer.get('display_name') or 'بازیکنان'))
        ranking = boss_leaderboard(event_id, limit=3, with_coins=True) if event_id else ''
        return (
            f"🐦‍🔥 <b>باس {html.escape(boss['name'])} به دست {who} کشته و نابود شد!!</b>\n\n"
            f"{ranking}"
        )
    ranking = boss_leaderboard(event_id) if event_id else ''
    hp = max(0, int(boss.get('hp') or 0))
    max_hp = max(1, int(boss.get('max_hp') or 1))
    body = (
        f"🐦‍🔥 <b>{html.escape(boss['name'])}</b>\n\n"
        f"<b>({hp}/{max_hp})</b>      Vitality {boss_vitality(hp, max_hp)}\n\n"
        f"{html.escape(boss.get('bio') or '')}\n\n"
        f"برای کشتن، اینجا بنویس: <code>{html.escape('استیکر' if phrase.startswith('sticker:') else phrase)}</code>"
    )
    if ranking:
        body += f"\n\n{ranking}"
    return body

async def sync_boss_messages(bot, event_id, defeated=False, winner=None, escaped=False):
    with db() as c:
        boss=c.execute('SELECT * FROM boss_events WHERE id=?',(event_id,)).fetchone()
        messages=c.execute('SELECT chat_id,message_id FROM boss_messages WHERE event_id=?',(event_id,)).fetchall()
        killer = None
        if winner:
            killer = c.execute('SELECT p.level FROM players p WHERE p.user_id=?', (winner['user_id'],)).fetchone()
    if not boss: return
    if escaped:
        caption=f'<b>{html.escape(str(boss["name"]))} فرار کرد! و کسی نتونست بکشتش.</b>\n\nاین باس دیگه فعال نیست.'
    elif defeated:
        caption=boss_caption(boss,event_id,True,{**dict(winner), 'level': killer['level'] if killer else 1} if winner else None)
    else:
        caption=boss_caption(boss,event_id)
    for item in messages:
        try:
            await bot.edit_message_text(chat_id=item['chat_id'],message_id=item['message_id'],text=caption,parse_mode='HTML')
        except Exception:
            try:
                await bot.edit_message_caption(chat_id=item['chat_id'],message_id=item['message_id'],caption=caption,parse_mode='HTML')
            except Exception as exc:
                log.warning('Could not update boss message %s/%s: %s',item['chat_id'],item['message_id'],exc)

async def attack_boss(update,context):
    msg=update.effective_message; user=update.effective_user; p=player_for(user); chat=update.effective_chat
    group_tracker(update)
    now_check=int(time.time())
    with db() as c: ice_state=c.execute('SELECT frozen_until,ice_debuff_until,cooldown_bonus FROM pvp_status WHERE user_id=?',(user.id,)).fetchone()
    if ice_state and int(ice_state['frozen_until'])>now_check:
        await msg.reply_text('<b>'+ice_block_message()+'</b>',parse_mode='HTML'); return
    if int(p.get('sleep_until',0) or 0)>int(time.time()):
        await msg.reply_text('💤 اژدهات خوابش میاد و حسابی خسته‌ست؛ بذار بخوابه یا با سکه شارژش کن.'); return
    if chat.type=='private':
        await msg.reply_text('این دستور را داخل گروهی که باس دارد اجرا کن.'); return
    if not msg.reply_to_message:
        await msg.reply_text('برای حمله، روی پیام باس ریپلای کن و عبارت حمله را بفرست.'); return
    # Expired/defeated boss status takes precedence over the player's dragon state.
    with db() as c:
        pre=c.execute('SELECT event_id FROM boss_messages WHERE chat_id=? AND message_id=?',(chat.id,msg.reply_to_message.message_id)).fetchone()
        if pre:
            er=c.execute('SELECT active,expires_at FROM boss_events WHERE id=?',(pre['event_id'],)).fetchone()
            if not er or not int(er['active'] or 0) or (int(er['expires_at'] or 0) and int(er['expires_at'])<=int(time.time())):
                await msg.reply_text('⏳ این باس دیگه فعال نیست؛ باید دوباره ظاهر شود.')
                return
    p = ensure_battle_dragon(user.id) or p
    if not can_battle_dragon(p):
        await msg.reply_text('برای حمله باید بچه‌اژدها یا اژدهای بالغ داشته باشی. اگر اژدها داری از «تخم‌ها + اژدهایان» یکی را فعال کن.'); return
    now=int(time.time())
    if p['dead_until']>now:
        left=p['dead_until']-now
        await msg.reply_text(f'☠️ تو مردی! {left//60} دقیقه و {left%60} ثانیه دیگه با سلامت کامل دوباره زنده می‌شی.', parse_mode='HTML'); return
    cooldown=min(30,10+int(p.get('pvp_score',0))//5)
    if ice_state and int(ice_state['ice_debuff_until'])>now: cooldown+=max(0,int(ice_state['cooldown_bonus'] or 5))
    if now-p['last_attack']<cooldown:
        await msg.reply_text(f'⏳ فعلاً صبر کن؛ {cooldown-(now-p["last_attack"])} ثانیه دیگه می‌تونی دوباره حمله کنی.'); return
    if p['energy']<10:
        await msg.reply_text('⚡ انرژی کافی نداری.'); return

    weapon=weapon_combat_stats(user.id)
    if weapon['item'] in ('wood_bow','ice_bow','fire_bow'):
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            used=c.execute('UPDATE weapon_ammo SET ammo=ammo-1 WHERE user_id=? AND item=? AND ammo>0',(user.id,weapon['item'])).rowcount
            remaining=c.execute('SELECT ammo FROM weapon_ammo WHERE user_id=? AND item=?',(user.id,weapon['item'])).fetchone()
            if used and remaining and int(remaining['ammo'])==0:
                c.execute("DELETE FROM player_equipment WHERE user_id=? AND slot='weapon' AND item=?",(user.id,weapon['item']))
        if not used:
            with db() as c: c.execute("DELETE FROM player_equipment WHERE user_id=? AND slot='weapon' AND item=?",(user.id,weapon['item']))
            await msg.reply_text('<b>تیری نداری بخوای از تیرکمان استفاده کنی !</b>',parse_mode='HTML'); return
    if weapon['item'] in ('wood_bow','ice_bow','fire_bow') and random.randint(1,100)>weapon['hit']:
        await msg.reply_text(f'🏹 تیر {html.escape(weapon["name"])} به باس نخورد! با ارتقا، دقت بیشتر می‌شود.',parse_mode='HTML'); return
    defeated=False; event_id=None; actual_damage=0; hp=0; max_hp=0; winner=None; all_hits=[]
    guard_damage=0; guard_after=0; boss_name=''; counter_fixed=0; half_crossed=False; low_hp=False; boss=None
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        linked=c.execute('SELECT event_id FROM boss_messages WHERE chat_id=? AND message_id=?',(chat.id,msg.reply_to_message.message_id)).fetchone()
        if not linked:
            await msg.reply_text('باید روی پیام باس همین گروه ریپلای کنی.'); return
        event_id=linked['event_id']
        boss=c.execute('SELECT * FROM boss_events WHERE id=?',(event_id,)).fetchone()
        if not boss:
            await msg.reply_text('این باس دیگر فعال نیست.'); return
        if int(boss['expires_at'] or 0) and int(boss['expires_at'])<=now:
            await msg.reply_text('⏳ این باس دیگر فعال نیست؛ باید دوباره ظاهر شود.'); return
        if not int(boss['active'] or 0):
            await msg.reply_text('⏳ این باس دیگر فعال نیست؛ باید دوباره ظاهر شود.'); return
        # daily_uses applies only when OWNER uses the boss to attack others, not for group-boss hits
        energy_ratio=max(.0,min(1.0,p['energy']/max(1,int(p.get('energy_capacity',2000)))))
        damage=max(1,int(p['power']*(1+int(p.get('flame',0))*.01+weapon['damage'])*(.10+.90*energy_ratio)*random.uniform(.75,1.15)))
        black_row=c.execute("SELECT charges FROM magic_effects WHERE user_id=? AND effect='black' AND charges>0",(user.id,)).fetchone()
        black_used=bool(black_row and int(black_row['charges'])>0)
        if black_used:
            damage+=max(1,int(damage*.25))
            c.execute("UPDATE magic_effects SET charges=MAX(0,charges-1) WHERE user_id=? AND effect='black' AND charges>0",(user.id,))
        if p['dragon_stage']=='baby':
            damage=max(1,int(damage*.55))
        guard_before=max(0,int(boss['guard_hp'] or 0))
        guard_damage=min(guard_before,damage)
        hp_damage=max(0,damage-guard_damage)
        actual_damage=min(hp_damage,max(0,int(boss['hp'])))
        prev_hp=int(boss['hp'])
        hp=max(0,prev_hp-actual_damage)
        guard_after=max(0,guard_before-guard_damage)
        max_hp=int(boss['max_hp']); defeated=hp==0
        boss_name=boss['name']
        half_crossed = (prev_hp > max_hp/2) and (hp <= max_hp/2) and not defeated
        low_hp = (not defeated) and (hp > 0) and (hp * 5 <= max_hp)
        c.execute('UPDATE boss_events SET hp=?,guard_hp=?,active=? WHERE id=?',(hp,guard_after,0 if defeated else 1,event_id))
        if actual_damage or guard_damage:
            c.execute('INSERT INTO boss_hits(event_id,user_id,username,dragon_name,damage) VALUES(?,?,?,?,?) ON CONFLICT(event_id,user_id) DO UPDATE SET damage=damage+excluded.damage,username=excluded.username,dragon_name=excluded.dragon_name',
                      (event_id,user.id,user.full_name or user.username or str(user.id),p['dragon_name'],actual_damage+guard_damage))
        c.execute('UPDATE players SET energy=energy-10,last_attack=? WHERE user_id=?',(now,user.id))
        c.execute('UPDATE dragon_owned SET energy=MAX(0,energy-10) WHERE user_id=? AND is_active=1',(user.id,))
        winner=c.execute('SELECT user_id,username,dragon_name,damage FROM boss_hits WHERE event_id=? AND user_id=?',(event_id,user.id)).fetchone()
        all_hits=c.execute('SELECT user_id,damage FROM boss_hits WHERE event_id=?',(event_id,)).fetchall()
        try:
            counter_fixed=int(boss['counter_damage'] if 'counter_damage' in boss.keys() else 0)
        except Exception:
            counter_fixed=0

    await warn_zero_energy_once(context.bot,user.id,max(0,int(p['energy'])-10))
    clan_progress(user.id,'boss',1)

    if half_crossed:
        try:
            await msg.reply_to_message.reply_text('<b>باس تقریباً نصف جونش رو از دست داده</b>\nوقتشه فشار بیارید!!', parse_mode='HTML')
        except Exception:
            pass
    if low_hp:
        try:
            await msg.reply_to_message.reply_text('<b>باس داره نفس‌های آخرشو می‌کشه 💀</b>\nوقتشه بهش فشار بیارید !!', parse_mode='HTML')
        except Exception:
            pass

    if defeated:
        # Coin pool from boss template/event reward_coins
        try:
            pool = int(boss['reward_coins'] if boss and 'reward_coins' in boss.keys() and boss['reward_coins'] is not None else 5000)
        except Exception:
            pool = 5000
        if pool < 0:
            pool = 0
        total_dmg = sum(int(h['damage'] or 0) for h in all_hits) or 1
        # Sort by damage; killer gets bonus share
        ordered = sorted(all_hits, key=lambda h: int(h['damage'] or 0), reverse=True)
        killer_id = user.id
        # Killer always gets the largest share (40% reserved); rest of pool by damage among everyone
        killer_bonus = int(pool * 0.40)
        rest_pool = pool - killer_bonus
        payouts = {}
        for hit in ordered:
            uid = int(hit['user_id'])
            dmg = int(hit['damage'] or 0)
            part = int(rest_pool * dmg / total_dmg) if rest_pool and total_dmg else 0
            payouts[uid] = payouts.get(uid, 0) + part
        payouts[killer_id] = payouts.get(killer_id, 0) + killer_bonus
        # Force killer strictly highest
        others_max = max((v for u, v in payouts.items() if u != killer_id), default=0)
        if payouts.get(killer_id, 0) <= others_max and pool > 0:
            need = others_max - payouts.get(killer_id, 0) + 1
            # take from top others proportionally
            for u in sorted([x for x in payouts if x != killer_id], key=lambda x: -payouts[x]):
                take = min(need, max(0, payouts[u] - 1))
                payouts[u] -= take
                payouts[killer_id] = payouts.get(killer_id, 0) + take
                need -= take
                if need <= 0:
                    break
        # Normalize tiny overshoot
        paid = sum(payouts.values())
        if paid > pool > 0:
            extra = paid - pool
            for u in sorted([x for x in payouts if x != killer_id], key=lambda x: -payouts[x]):
                take = min(extra, max(0, payouts[u]))
                payouts[u] -= take
                extra -= take
                if extra <= 0:
                    break
        # Store for leaderboard display
        with db() as c:
            for uid, coins in payouts.items():
                if coins > 0:
                    c.execute('UPDATE players SET coins=coins+? WHERE user_id=?', (coins, uid))
                c.execute(
                    "INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                    (f'boss_payout_{event_id}_{uid}', str(int(coins)))
                )
        await award_levels_with_title_notice(context.bot,killer_id,3,chat.id,msg.message_id)
        for hit in all_hits:
            if int(hit['user_id']) == killer_id:
                continue
            xp=max(10,min(80,int(hit['damage'] or 0)//100))
            await award_xp_with_title_notice(context.bot,hit['user_id'],xp,chat.id)
        await sync_boss_messages(context.bot, event_id, True, winner)
        ranking = boss_leaderboard(event_id, limit=3, with_coins=True, pool=pool, payouts=payouts)
        kill_text=(
            f"💀 <b>باس {html.escape(boss_name)} به دست {html.escape(user.full_name)} کشته و نابود شد!!</b>\n\n"
            f"{ranking}\n\n"
            f"<b>{html.escape(user.full_name)}</b> ضربه نهایی را زد.\n🛡 نگه داشتن = باس قبلی\n🔄 عوض کن = باس جدید (<b>{html.escape(boss_name)}</b>)"
        )
        with db() as c:
            code=str(boss['boss_code'] or '').strip() if 'boss_code' in boss.keys() else ''
            already=c.execute('SELECT 1 FROM player_bosses WHERE owner_id=? AND boss_code=? COLLATE NOCASE',(user.id,code)).fetchone() if code else None
            if already:
                duplicate_reward=max(500,int(pool)//10)
                c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(duplicate_reward,user.id))
                prev=None
            else:
                prev = c.execute(
                    'SELECT id,name FROM player_bosses WHERE owner_id=? AND active=1 ORDER BY id DESC LIMIT 1',
                    (user.id,)
                ).fetchone()
            if not already:
                prev_id = int(prev['id']) if prev else 0
                prev_name = prev['name'] if prev else ''
                c.execute('UPDATE player_bosses SET active=0 WHERE owner_id=?', (user.id,))
                cur = c.execute(
                    "INSERT INTO player_bosses(owner_id,name,power,hp,max_hp,guard_hp,guard_max,daily_uses,attack_phrase,level,dialogues,active,created_at,boss_code,max_upgrade_cost,max_level) "
                    "VALUES(?,?,?,?,?,?,?,?,?,?,?,1,?,?,?,?)",
                    (user.id, boss['name'], boss['power'], boss['max_hp'], boss['max_hp'],
                     boss['guard_max'], boss['guard_max'], boss['daily_uses'], boss['attack_phrase'],
                     boss['level'], boss['dialogues'], now, code, int(boss.get('max_upgrade_cost',200000)), int(boss.get('max_level',20)))
                )
                new_id = cur.lastrowid
                c.execute(
                    "INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                    (f'boss_choice_{user.id}_{event_id}', json.dumps({
                        'prev_id': prev_id, 'prev_name': prev_name,
                        'new_id': new_id, 'new_name': boss['name'],
                    }, ensure_ascii=False))
                )
        if already:
            try:
                await msg.reply_to_message.reply_text(f'🎁 باس <b>{html.escape(boss_name)}</b> رو از قبل داشتی؛ به‌جاش <b>{duplicate_reward:,} سکه</b> گرفتی.',parse_mode='HTML')
            except Exception:
                await msg.reply_text(f'🎁 باس رو از قبل داشتی؛ {duplicate_reward:,} سکه گرفتی.')
        else:
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton('🛡 نگه داشتن باس قبلی', callback_data=user_cb(user.id, f'boss_keep_{event_id}')),
                 InlineKeyboardButton('🔄 عوض کردن با باس جدید', callback_data=user_cb(user.id, f'boss_swap_{event_id}'))]
            ])
            try:
                await msg.reply_to_message.reply_text(kill_text, parse_mode='HTML', reply_markup=kb)
            except Exception:
                await msg.reply_text(kill_text, parse_mode='HTML', reply_markup=kb)
        await msg.reply_text(
            f"🏆 <b>{html.escape(user.full_name)}</b> ضربه نهایی را زد!\n💥 آسیب نهایی: <b>{actual_damage:,}</b>",
            parse_mode='HTML')
    else:
        await sync_boss_messages(context.bot, event_id)
        counter=0
        if counter_fixed > 0 and random.random() > 0.22:
            counter=counter_fixed
            skin=min(70,int(p.get('dragon_skin',0)))
            counter=max(0,int(counter*(100-skin)/100))
        new_player_hp=max(0,int(p['hp'])-counter)
        defeated_by_boss=new_player_hp<=0
        update_player(user.id,hp=new_player_hp,dead_until=(now+PVP_RESPAWN_SECONDS if defeated_by_boss else p['dead_until']))
        dialogue_template=get_dragon_dialogue(p['dragon_key'])
        dragon_dialogue=render_battle_dialogue(
            dialogue_template or 'اسم_باس به اسم_حریف اسم_اژدهای_حریف حمله کرد !',
            target_name=user.full_name, attacker_name=boss_name, dragon_name=p['dragon_name'], boss_name=boss_name)
        atk_line=(
            f"⚔️ <b>{html.escape(user.full_name)}</b> با اژدهای <b>{html.escape(p['dragon_name'])}</b> به باس <b>{html.escape(boss_name)}</b> حمله کرد!\n"
            f"💥 میزان آسیب: <b>{actual_damage:,}</b>\n"
            f"❤️ جان باقی‌مانده: <b>{hp:,}/{max_hp:,}</b>"
        )
        if hp * 4 <= max_hp:
            atk_line += f"\n⚠️ <b>{html.escape(boss_name)}</b> به مرز نابودی رسیده...\nآیا می‌تواند از این نبرد مرگبار جان سالم به در ببرد؟"
        if counter > 0:
            atk_line += f"\n💢 ضدحمله باس: <b>{counter:,}</b> | {hp_remaining_text(new_player_hp,p['max_hp'],'جان تو')}"
        elif counter_fixed > 0:
            atk_line += "\n🌪 باس این بار ضدحمله نزد!"
        if defeated_by_boss:
            atk_line += f"\n☠️ {html.escape(user.full_name)} مرده و 5 دقیقه دیگه می‌تونه حمله کنه."
        else:
            atk_line += f"\n🐉 {dragon_dialogue}"
        await msg.reply_text(atk_line, parse_mode='HTML')
        await award_xp_with_title_notice(context.bot,user.id,5,chat.id)



async def owner_send_boss(update,context):
    if not is_owner(update.effective_user) or update.effective_chat.type!='private': return
    clear_owner_state(update.effective_user.id)
    set_owner_state(update.effective_user.id,'boss_photo', reset=True)
    prompt='🐉 ساخت باس جدید\nاول عکس باس را بفرست.\n(اگر نمی‌خواهی عکس داشته باشد بنویس «بدون عکس»)'
    if update.callback_query:
        await edit_panel(update.callback_query,prompt,InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
    else:
        await update.effective_message.reply_text(prompt)

async def owner_boss_manage(q):
    with db() as c: rows=c.execute('SELECT id,name,max_hp,boss_code,drop_chance FROM boss_templates ORDER BY id DESC').fetchall()
    if not rows:
        await edit_panel(q,'هنوز باس ذخیره‌شده‌ای وجود ندارد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]])); return
    buttons=[[InlineKeyboardButton(f"🐉 {r['name']} | {int(r['drop_chance'] or 0) or 'عادی'}",callback_data=f"owner_boss_edit_{r['id']}")] for r in rows]
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
    await edit_panel(q,'برای مشاهده، ویرایش یا حذف باس، انتخابش کن. کد و درصد شانس در جزئیات نمایش داده می‌شود:',InlineKeyboardMarkup(buttons))

async def owner_boss_send_all(q,context):
    with db() as c:
        templates=c.execute('SELECT id,name,max_hp,drop_chance,boss_code FROM boss_templates ORDER BY id DESC').fetchall()
    if not templates:
        await edit_panel(q,'هنوز هیچ باسی ذخیره نشده؛ اول یک باس بساز.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]])); return
    body='📤 <b>ارسال باس‌های ذخیره‌شده</b>\n'+'\n'.join(f'• {html.escape(str(r["name"]))} — شانس: {int(r["drop_chance"] or 0) or "عادی"}'+('%' if int(r["drop_chance"] or 0) else '')+f' | HP {int(r["max_hp"]):,}' for r in templates)
    kb=InlineKeyboardMarkup([[InlineKeyboardButton('📤 ارسال همه باس‌ها',callback_data='owner_boss_send_all_confirm')],[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]])
    await edit_panel(q,body,kb,parse_mode='HTML')

async def owner_boss_send_all_confirm(q,context):
    with db() as c:
        templates=[dict(r) for r in c.execute('SELECT * FROM boss_templates ORDER BY id DESC').fetchall()]
        groups=[dict(r) for r in c.execute('SELECT chat_id,title FROM groups_seen WHERE active=1 ORDER BY seen_at DESC').fetchall()]
    if not groups:
        await edit_panel(q,'هنوز گروهی ثبت نشده؛ ربات باید در گروه‌ها پیام دریافت کند.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_boss_send_all')]])); return
    sent=failed=0; now=int(time.time())
    for template in templates:
        for group in groups:
            chance=int(template.get('drop_chance') or 0)
            if chance>0 and random.randint(1,100)>min(100,chance):
                continue
            expires=now+max(3600,int(template.get('expires_at') or 86400))
            with db() as c:
                cur=c.execute(
                    "INSERT INTO boss_events(name,bio,hp,max_hp,photo,active,created_at,boss_code,dialogues,power,attack_phrase,daily_uses,guard_hp,guard_max,expires_at,level,owner_id,reward_coins) "
                    "VALUES(?,?,?,?,?,1,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (template['name'],template['bio'],template['max_hp'],template['max_hp'],template.get('photo'),now,template['boss_code'],
                     template.get('dialogues') or '[]',template.get('power',100),template.get('attack_phrase') or 'حمله',
                     template.get('daily_uses',2),template.get('guard_hp',0),template.get('guard_max',0),expires,
                     template.get('level',1),template.get('owner_id',0),template.get('reward_coins',5000)))
                event_id=cur.lastrowid
                c.execute('UPDATE boss_events SET counter_damage=?,max_upgrade_cost=?,max_level=? WHERE id=?',(int(template.get('counter_damage') or 0),int(template.get('max_upgrade_cost',200000)),int(template.get('max_level',20)),event_id))
            boss={'name':template['name'],'bio':template['bio'],'hp':template['max_hp'],'max_hp':template['max_hp'],
                  'expires_at':expires,'attack_phrase':template.get('attack_phrase') or 'حمله','guard_hp':template.get('guard_hp',0),
                  'guard_max':template.get('guard_max',0),'power':template.get('power',100),'daily_uses':template.get('daily_uses',2),'level':template.get('level',1)}
            caption=boss_caption(boss,event_id)
            try:
                if template.get('photo'):
                    if media_is_document(template['photo']): message=await context.bot.send_document(chat_id=group['chat_id'],document=media_file_id(template['photo']),caption=caption,parse_mode='HTML')
                    else: message=await context.bot.send_photo(chat_id=group['chat_id'],photo=template['photo'],caption=caption,parse_mode='HTML')
                else:
                    message=await context.bot.send_message(chat_id=group['chat_id'],text=caption,parse_mode='HTML')
                with db() as c:
                    c.execute('INSERT OR REPLACE INTO boss_messages(event_id,chat_id,message_id) VALUES(?,?,?)',(event_id,group['chat_id'],message.message_id))
                sent+=1
            except Exception as exc:
                with db() as c: c.execute('UPDATE boss_events SET active=0 WHERE id=?',(event_id,))
                failed+=1; log.warning('bulk saved boss send failed %s: %s',group['chat_id'],exc)
    await edit_panel(q,f'📤 ارسال باس‌های ذخیره‌شده تمام شد.\nموفق: {sent} پیام\nناموفق: {failed} پیام',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_boss_send_all')],[InlineKeyboardButton('⬅️ پنل مالک',callback_data='owner_home')]]),parse_mode='HTML')

async def owner_boss_send_template(q,context,template_id):
    with db() as c:
        template=c.execute('SELECT * FROM boss_templates WHERE id=?',(int(template_id),)).fetchone()
    if not template:
        await edit_panel(q,'این باس ذخیره‌شده پیدا نشد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_boss_send_all')]])); return
    if q.data.startswith('owner_boss_send_') and not q.data.startswith('owner_boss_send_confirm_'):
        chance=int(template['drop_chance'] or 0)
        body=(f'🐦‍🔥 <b>{html.escape(template["name"])}</b>\n❤️ جان: {int(template["max_hp"]):,}\n🎲 شانس: {str(chance)+"%" if chance else "عادی"}\n🧬 کد: <code>{html.escape(template["boss_code"])}</code>\n\nآماده‌ای این باس به گروه‌ها ارسال شود؟')
        kb=InlineKeyboardMarkup([[InlineKeyboardButton('📤 ارسال',callback_data=f'owner_boss_send_confirm_{template_id}')],[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_boss_send_all')]])
        await edit_panel(q,body,kb,parse_mode='HTML'); return
    with db() as c:
        groups=c.execute('SELECT chat_id,title FROM groups_seen WHERE active=1 ORDER BY seen_at DESC').fetchall()
    if not groups:
        await edit_panel(q,'هنوز گروهی ثبت نشده؛ ربات باید در گروه‌ها پیام دریافت کند.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]])); return
    sent=failed=0; now=int(time.time())
    photo = None
    try:
        photo = template['photo'] if 'photo' in template.keys() else None
    except Exception:
        photo = None
    for group in groups:
        chance=int(template['drop_chance'] or 0) if 'drop_chance' in template.keys() else 0
        if chance>0 and random.randint(1,100)>min(100,chance):
            continue
        expires=now+max(3600,int(template['expires_at'] or 86400))
        with db() as c:
            cur=c.execute(
                "INSERT INTO boss_events(name,bio,hp,max_hp,photo,active,created_at,boss_code,dialogues,power,attack_phrase,daily_uses,guard_hp,guard_max,expires_at,level,owner_id,reward_coins) "
                "VALUES(?,?,?,?,?,1,?,?,?,?,?,?,?,?,?,?,?,?)",
                (template['name'], template['bio'], template['max_hp'], template['max_hp'], photo, now, template['boss_code'],
                 template['dialogues'] or '[]', template['power'], template['attack_phrase'] or 'حمله',
                 template['daily_uses'], template['guard_hp'], template['guard_max'], expires,
                 template['level'], template['owner_id'],
                 int(template['reward_coins'] if ('reward_coins' in template.keys() and template['reward_coins'] is not None) else 5000))
            )
            event_id=cur.lastrowid
        try:
            cd = int(template['counter_damage']) if 'counter_damage' in template.keys() else 0
            with db() as c2:
                c2.execute('UPDATE boss_events SET counter_damage=?,max_upgrade_cost=?,max_level=? WHERE id=?', (cd,int(template['max_upgrade_cost'] or 200000),int(template['max_level'] or 20),event_id))
        except Exception:
            pass
        boss={'name':template['name'],'bio':template['bio'],'hp':template['max_hp'],'max_hp':template['max_hp'],
              'expires_at':expires,'attack_phrase':template['attack_phrase'] or 'حمله',
              'guard_hp':template['guard_hp'],'guard_max':template['guard_max'],
              'power':template['power'],'daily_uses':template['daily_uses'],'level':template['level']}
        caption = boss_caption(boss, event_id)
        try:
            if photo:
                if media_is_document(photo): message = await context.bot.send_document(chat_id=group['chat_id'], document=media_file_id(photo), caption=caption, parse_mode='HTML')
                else: message = await context.bot.send_photo(chat_id=group['chat_id'], photo=photo, caption=caption, parse_mode='HTML')
            else:
                message = await context.bot.send_message(chat_id=group['chat_id'], text=caption, parse_mode='HTML')
            with db() as c:
                c.execute('INSERT OR REPLACE INTO boss_messages(event_id,chat_id,message_id) VALUES(?,?,?)',
                          (event_id, group['chat_id'], message.message_id))
            sent += 1
        except Exception as exc:
            failed += 1
            with db() as c:
                c.execute('UPDATE boss_events SET active=0 WHERE id=?', (event_id,))
            log.warning('Could not send saved boss %s to %s: %s', template_id, group['chat_id'], exc)
    await edit_panel(q, f'📣 ارسال باس «{html.escape(template["name"])}» تمام شد.\nموفق: {sent} گروه\nناموفق: {failed} گروه',
                     InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ باس‌های ذخیره‌شده', callback_data='owner_boss_send_all')],
                                           [InlineKeyboardButton('⬅️ پنل مالک', callback_data='owner_home')]]), parse_mode='HTML')



async def owner_text(update,context):
    if not is_owner(update.effective_user): return
    flow,payload=owner_state(update.effective_user.id)
    if is_main_owner(update.effective_user.id) and flow:
        detail=f'flow={flow}; input={(update.message.text or "[media]")[:120]}'
        with db() as c:
            c.execute('INSERT INTO owner_audit(owner_id,action,details,created_at) VALUES(?,?,?,?)',(update.effective_user.id,'text_input',detail,int(time.time())))
            live=c.execute("SELECT value FROM settings WHERE key='owner_live_reports'").fetchone()
        if live and str(live['value'])=='1':
            try: await context.bot.send_message(chat_id=int(OWNER_ID),text=f'🧾 ورودی پنل مالک: {flow}')
            except Exception: pass
    if flow=='explore_text':
        value=(update.message.text or '').strip()[:900]
        if not value:
            await update.message.reply_text('متن نمی‌تواند خالی باشد.'); return
        with db() as c: c.execute("INSERT INTO settings(key,value) VALUES('explore_text',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(value,))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('متن کاوش ذخیره شد.')
        return
    if flow=='clan_cost':
        try: cost=normalize_user_integer(update.message.text)
        except ValueError:
            await update.message.reply_text('فقط عدد صحیح بفرست؛ برای رایگان بودن 0.'); return
        if cost>100000000:
            await update.message.reply_text('هزینه بیش از حد مجاز است.'); return
        with db() as c: c.execute("INSERT INTO settings(key,value) VALUES('clan_creation_cost',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(str(cost),))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ هزینه ساخت قبیله روی {cost:,} سکه تنظیم شد.')
        return
    if flow in ('pvp_reward_min','pvp_reward_max'):
        try: amount=normalize_user_integer(update.message.text)
        except ValueError:
            await update.message.reply_text('❌ فقط عدد صحیح بفرست؛ مثال: 60')
            return
        if amount<0 or amount>1000000:
            await update.message.reply_text('❌ مقدار باید بین 0 تا 1,000,000 باشد.')
            return
        current_min,current_max=pvp_hit_reward_bounds()
        if flow=='pvp_reward_min' and amount>current_max:
            await update.message.reply_text(f'حداقل نمی‌تواند از حداکثر فعلی ({current_max}) بیشتر باشد.')
            return
        if flow=='pvp_reward_max' and amount<current_min:
            await update.message.reply_text(f'حداکثر نمی‌تواند از حداقل فعلی ({current_min}) کمتر باشد.')
            return
        key='pvp_hit_reward_min' if flow=='pvp_reward_min' else 'pvp_hit_reward_max'
        with db() as c:
            c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(key,str(amount)))
        clear_owner_state(update.effective_user.id)
        new_min=amount if flow=='pvp_reward_min' else current_min
        new_max=amount if flow=='pvp_reward_max' else current_max
        await update.message.reply_text(f'✅ پاداش هر ضربه تنظیم شد: {new_min:,} تا {new_max:,} سکه شانسی.')
        return
    if flow=='broadcast_content' and update.message.text and update.message.text.strip() in ('گروه‌ها','خصوصی'):
        scope='groups' if update.message.text.strip()=='گروه‌ها' else 'users'
        set_owner_state(update.effective_user.id,'broadcast_content',broadcast_scope=scope)
        await update.message.reply_text('محدوده ارسال تنظیم شد. حالا متن یا رسانه را بفرست.')
        return
    if flow=='broadcast_resend' and update.message.text and update.message.text.strip()=='تأیید ارسال':
        _,pl=owner_state(update.effective_user.id)
        await perform_broadcast(context.bot,update.effective_user.id,pl['broadcast_source_chat'],pl['broadcast_source_message'],pl.get('broadcast_scope','all'),update.message.chat_id)
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ عملیات ارسال مجدد پایان یافت.')
        return
    if flow in ('owner_add','owner_remove'):
        await owner_asset_text(update,flow); return
    if flow=='owner_ban_reason':
        uid=int(payload.get('ban_target_uid') or 0)
        reason=(update.message.text or '').strip()[:500] or 'بدون دلیل'
        if not uid:
            clear_owner_state(update.effective_user.id); await update.message.reply_text('شناسه کاربر برای بن پیدا نشد؛ عملیات لغو شد.'); return
        with db() as c:
            row=c.execute('SELECT username,display_name FROM players WHERE user_id=?',(uid,)).fetchone()
            username=(row['username'] if row else '') or ''
            first_name=(row['display_name'] if row and row['display_name'] else username)
            c.execute('INSERT INTO banned_users(user_id,username,first_name,banned_by,banned_at,reason) VALUES(?,?,?,?,?,?) ON CONFLICT(user_id) DO UPDATE SET username=excluded.username,first_name=excluded.first_name,banned_by=excluded.banned_by,banned_at=excluded.banned_at,reason=excluded.reason',
                      (uid,username,first_name,update.effective_user.id,int(time.time()),reason))
            c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(update.effective_user.id,'ban',uid,reason,int(time.time())))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ کاربر {uid} بن شد.\nدلیل: {reason}')
        return
    if flow in ('owner_ban_target','owner_unban_target'):
        raw=update.message.text.strip()
        uid=resolve_player_id(raw)
        if not uid and raw.isdigit(): uid=int(raw)
        if not uid:
            await update.message.reply_text('کاربر پیدا نشد؛ شناسه عددی یا یوزرنیم ثبت‌شده را بفرست.')
            return
        if is_owner_id(uid):
            await update.message.reply_text('⛔ امکان بن یا آنبن مالک وجود ندارد.')
            return
        if flow=='owner_ban_target':
            set_owner_state(update.effective_user.id,'owner_ban_reason',ban_target_uid=uid,ban_target_raw=raw)
            await update.message.reply_text(f'دلیل بن کردن کاربر {uid} را بفرست (برای بدون دلیل «ندارد» بنویس).')
            return
        else:
            with db() as c:
                cur=c.execute('DELETE FROM banned_users WHERE user_id=?',(uid,))
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(update.effective_user.id,'unban',uid,'',int(time.time())))
            verb='از فهرست بن خارج شد و اطلاعات بازی او حفظ شده است.' if cur.rowcount else 'این کاربر در فهرست بن نبود.'
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ کاربر {uid} {verb}')
        return
    if flow=='owner_add_admin':
        raw_input=update.message.text.strip()
        remove=raw_input.startswith('-') and raw_input[1:].isdigit()
        target=None
        if raw_input.lstrip('-').isdigit():
            target=abs(int(raw_input))
        else:
            uname=raw_input.lstrip('@').strip().lower()
            if uname:
                with db() as c:
                    found=c.execute('SELECT user_id FROM players WHERE lower(username)=? OR lower(username)=?',(uname,'@'+uname)).fetchone()
                if found: target=int(found['user_id'])
        if not target:
            await update.message.reply_text('کاربر پیدا نشد. آیدی عددی بفرست یا مطمئن شو کاربر با همین یوزرنیم قبلاً ربات را استارت کرده است.'); return
        if target==int(OWNER_ID):
            await update.message.reply_text('این شناسه مالک اصلی است و قابل تغییر نیست.'); return
        ids=get_owner_ids()
        try: revoked=set(int(x) for x in json.loads(get_setting('owner_revoked_ids') or '[]'))
        except Exception: revoked=set()
        if remove:
            ids.discard(target); revoked.add(target); verb='از فهرست مالکان حذف شد'
            try: pm=json.loads(get_setting('owner_permissions') or '{}')
            except Exception: pm={}
            pm.pop(str(target),None)
            with db() as c:
                c.execute("INSERT INTO settings(key,value) VALUES('owner_ids',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(sorted(ids)),))
                c.execute("INSERT INTO settings(key,value) VALUES('owner_revoked_ids',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(sorted(revoked)),))
                c.execute("INSERT INTO settings(key,value) VALUES('owner_permissions',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(pm),))
        else:
            ids.add(target); revoked.discard(target); verb='به فهرست مالکان اضافه شد؛ فعلاً هیچ مجوزی ندارد و باید مجوزهایش را جداگانه فعال کنی'
            with db() as c:
                c.execute("INSERT INTO settings(key,value) VALUES('owner_ids',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(sorted(ids)),))
                c.execute("INSERT INTO settings(key,value) VALUES('owner_revoked_ids',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(sorted(revoked)),))
        clear_owner_state(update.effective_user.id); await update.message.reply_text(f'✅ {target} {verb}.'); return
    if flow=='dragon_dialogues':
        lines=[line.strip() for line in update.message.text.splitlines() if line.strip()]
        if not 1<=len(lines)<=30:
            await update.message.reply_text('بین 1 تا 30 دیالوگ بفرست؛ هرکدام در یک خط.'); return
        key=payload.get('dialogue_key')
        with db() as c:
            c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',
                      ('dragon_dialogues_'+str(key),json.dumps(lines,ensure_ascii=False)))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ 7 دیالوگ این نژاد ذخیره شد. در حمله‌ها به‌صورت تصادفی استفاده می‌شوند.')
        return
    if flow=='button_label':
        label=update.message.text.strip()[:60]
        if not label: await update.message.reply_text('نام دکمه نمی‌تواند خالی باشد.'); return
        _,pl=owner_state(update.effective_user.id); action=pl.get('button_action')
        allowed={key for group in MAIN_BUTTONS for key,_ in group}
        if action not in allowed: clear_owner_state(update.effective_user.id); await update.message.reply_text('دکمه معتبر نیست.'); return
        with db() as c: c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',('button_label_'+action,label))

        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ نام دکمه ذخیره شد.')
        return

    if flow=='art_claim_text':
        raw=' '.join((update.message.text or '').strip().split())
        if raw in ('پیش‌فرض','پیش فرض','default'):
            with db() as c: c.execute("DELETE FROM settings WHERE key='art_claim_prompt'")
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text('✅ متن دریافت آرت به متن پیش‌فرض برگشت.')
            return
        if not raw:
            await update.message.reply_text('متن نمی‌تواند خالی باشد؛ دوباره بفرست یا «پیش‌فرض» بنویس.')
            return
        raw=raw[:180]
        with db() as c:
            c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',('art_claim_prompt',raw))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ متن راهنمای دریافت آرت ذخیره شد. دستور /dragon به‌صورت جداگانه و قابل کپی روی آرت نمایش داده می‌شود.')
        return
    if flow=='owner_set_level_target':
        raw=update.message.text.strip(); uid=resolve_player_id(raw)
        if not uid and raw.isdigit(): uid=int(raw)
        if not uid:
            await update.message.reply_text('آیدی عددی معتبر یا بازیکن از فهرست را انتخاب کن.'); return
        with db() as c:
            c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(uid,str(uid)))
            row=c.execute('SELECT level,display_name,username FROM players WHERE user_id=?',(uid,)).fetchone()
        set_owner_state(update.effective_user.id,'owner_set_level_value',target_uid=uid)
        await update.message.reply_text(f'سطح فعلی بازیکن {uid}: {int(row["level"] or 1)}\nسطح جدید را بفرست (1 تا 2000).')
        return
    if flow=='owner_set_level_value':
        try: new_level=normalize_user_integer(update.message.text.strip())
        except ValueError:
            await update.message.reply_text('سطح باید عدد صحیح باشد.'); return
        if not 1<=new_level<=2000:
            await update.message.reply_text('سطح باید بین 1 تا 2000 باشد.'); return
        _,pl=owner_state(update.effective_user.id); uid=int(pl.get('target_uid') or 0)
        if not uid:
            clear_owner_state(update.effective_user.id); await update.message.reply_text('بازیکن انتخاب نشده؛ دوباره شروع کن.'); return
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            old=c.execute('SELECT level FROM players WHERE user_id=?',(uid,)).fetchone()
            c.execute('UPDATE players SET level=?,xp=0 WHERE user_id=?',(new_level,uid))
            # Player level is independent from the dragon's own level; do not overwrite dragon progress.
            eq=c.execute("SELECT item FROM player_equipment WHERE user_id=? AND slot='weapon'",(uid,)).fetchone()
            locked_item=''
            if eq:
                meta=weapon_meta(eq['item'])
                required=setting_int(f'weapon_unlock_{eq["item"]}',int((meta or {}).get('level',1)),1,2000)
                if new_level<required:
                    locked_item=eq['item']; c.execute("DELETE FROM player_equipment WHERE user_id=? AND slot='weapon'",(uid,))
            c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(update.effective_user.id,'set_player_level',uid,f'{int(old["level"] or 1) if old else 1}->{new_level}',int(time.time())))
        create_local_backup(force=True); clear_owner_state(update.effective_user.id)
        suffix='\nسلاح تجهیزشده‌ای که سطح لازم را نداشت قفل و از حالت تجهیز خارج شد؛ در inventory باقی ماند.' if locked_item else ''
        await update.message.reply_text(f'✅ سطح بازیکن <code>{uid}</code> از {int(old["level"] or 1) if old else 1} به <b>{new_level}</b> تغییر کرد. آیتم‌هایی که سطح بازشدنشان بیشتر از سطح جدید باشد در فروشگاه قفل می‌مانند و با رسیدن به سطح لازم باز می‌شوند.{suffix}',parse_mode='HTML')
        return
    if flow=='owner_give_item_target':
        raw=update.message.text.strip(); uid=resolve_player_id(raw)
        if not uid and raw.isdigit(): uid=int(raw)
        if not uid: await update.message.reply_text('آیدی عددی معتبر یا بازیکن از فهرست را انتخاب کن.'); return
        with db() as c: c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(uid,str(uid)))
        set_owner_state(update.effective_user.id,'owner_give_item_choose',target_uid=uid)
        buttons=[]
        for k,m in WEAPON_CATALOG.items(): buttons.append([InlineKeyboardButton('🎁 '+str(m['name'])[:45],callback_data=f'owner_grant_item_{k}')])
        buttons.append([InlineKeyboardButton('⬅️ لغو',callback_data='owner_home')])
        await update.message.reply_text(f'آیتمی که می‌خواهی به بازیکن {uid} بدهی انتخاب کن:',reply_markup=InlineKeyboardMarkup(buttons)); return
    if flow=='owner_created_item_code_lookup':
        code=''.join((update.message.text or '').strip().split()).upper()
        with db() as c:
            art=c.execute('SELECT * FROM art_templates WHERE art_code=? COLLATE NOCASE',(code,)).fetchone()
            boss=c.execute('SELECT * FROM boss_templates WHERE boss_code=? COLLATE NOCASE',(code,)).fetchone()
            dragon=c.execute('SELECT * FROM custom_dragons WHERE dragon_code=? COLLATE NOCASE',(code,)).fetchone()
        clear_owner_state(update.effective_user.id)
        if art:
            caption=f'🖼 <b>{html.escape(art["name"])}</b>\n🧬 کد: <code>{html.escape(art["art_code"])}</code>\n🎲 شانس: {int(art["drop_chance"] or 0) or "عادی"}{"%" if int(art["drop_chance"] or 0) else ""}\nنوع: {"اختصاصی" if ("exclusive" in art.keys() and int(art["exclusive"] or 0)) else "عمومی"}\n\n{html.escape(art["bio"] or "")}'
            if art['photo']:
                try: await reply_asset(update.message,art['photo'],caption=f'🖼 {html.escape(art["name"])} · <code>{html.escape(art["art_code"])}</code>',parse_mode='HTML')
                except Exception: pass
            await update.message.reply_text(caption,parse_mode='HTML')
            return
        if boss:
            caption=f'🐦‍🔥 <b>{html.escape(boss["name"])}</b>\n🧬 کد: <code>{html.escape(boss["boss_code"])}</code>\n❤️ جان: {int(boss["max_hp"]):,}\n⚔️ قدرت: {int(boss["power"] or 0):,}\n💰 بودجه ارتقا: {int(boss["max_upgrade_cost"] or 0):,}\nسطح نهایی: {int(boss["max_level"] or 20)}\n🛡 گارد: {int(boss["guard_max"] or 0):,}\n🔁 حمله روزانه: {int(boss["daily_uses"] or 0)}\n💢 عبارت حمله: {html.escape(boss["attack_phrase"] or "")}\n🛡 دمیج ضدحمله: {int(boss["counter_damage"] or 0):,}\n🎁 پاداش: {int(boss["reward_coins"] or 0):,} سکه\n⏳ زمان انقضا: {int(boss["expires_at"] or 0)}\n🗨 دیالوگ‌ها: {html.escape(str(boss["dialogues"] or "[]"))}\n\n{html.escape(boss["bio"] or "")}'
            if boss['photo']:
                try: await reply_asset(update.message,boss['photo'],caption=f'🐦‍🔥 {html.escape(boss["name"])} · <code>{html.escape(boss["boss_code"])}</code>',parse_mode='HTML')
                except Exception: pass
            await update.message.reply_text(caption,parse_mode='HTML')
            return
        if dragon:
            caption=f'🐉 <b>{html.escape(dragon["name"])}</b>\n🧬 کد: <code>{html.escape(dragon["dragon_code"])}</code>\nکمیابی: {html.escape(dragon["rarity"] or "") }\nعنصر: {html.escape(dragon["element"] or "")}\nقدرت: {int(dragon["power"] or 0):,}\nجان: {int(dragon["hp"] or 0):,}\nمهارت: {html.escape(dragon["skill"] or "")}\nغذا: {html.escape(dragon["food"] or "")}\nدفاع: {int(dragon["defense"] or 0):,}\nسطح نهایی: {int(dragon["max_level"] or 0)}\nهزینه ارتقای کل: {int(dragon["upgrade_max_cost"] or 0):,}\nموجودی باقی‌مانده: {int(dragon["stock_remaining"] if dragon["stock_remaining"] is not None else -1)}\nسهمیه هدیه باقی‌مانده: {int(dragon["gift_remaining"] if dragon["gift_remaining"] is not None else -1)}\nنوع: {"اختصاصی" if int(dragon["exclusive"] or 0) else "کاوش"}'
            with db() as c:
                stage_assets=c.execute('SELECT stage_index,file_id FROM dragon_assets WHERE dragon_key=? ORDER BY stage_index',(dragon['dragon_key'],)).fetchall()
            sent_stage=False
            for stage_asset in stage_assets:
                if stage_asset['file_id']:
                    try:
                        stage_label=('تخم','بچه','بالغ')[max(0,min(2,int(stage_asset['stage_index'])))]
                        await reply_asset(update.message,stage_asset['file_id'],caption=f'🐉 {html.escape(dragon["name"])} · {stage_label}',parse_mode='HTML')
                        sent_stage=True
                    except Exception: pass
            if not sent_stage and dragon['photo']:
                try: await reply_asset(update.message,dragon['photo'],caption=f'🐉 {html.escape(dragon["name"])} · <code>{html.escape(dragon["dragon_code"])}</code>',parse_mode='HTML')
                except Exception: pass
            await update.message.reply_text(caption,parse_mode='HTML')
            return
        await update.message.reply_text('❌ هیچ آرت، باس یا اژدهایی با این کد پیدا نشد.'); return

    if flow=='art_name':
        name=update.message.text.strip()[:60]
        if len(name)<1:
            await update.message.reply_text('نام خالی نباشد.'); return
        set_owner_state(update.effective_user.id,'art_bio',art_name=name)
        await update.message.reply_text('بیوگرافی آرت را بفرست (همان متن ساده، بدون برچسب).'); return
    if flow=='art_bio':
        bio=update.message.text.strip()[:2000]
        set_owner_state(update.effective_user.id,'art_photo',art_bio=bio)
        await update.message.reply_text('عکس آرت را بفرست.'); return
    if flow=='art_code':
        code=''.join((update.message.text or '').strip().split())[:64].upper()
        if not code or len(code)<2:
            await update.message.reply_text('کد باید حداقل 2 نویسه باشد؛ یک کد یکتا بفرست.')
            return
        _,pl=owner_state(update.effective_user.id)
        with db() as c:
            existing=c.execute('SELECT id FROM art_templates WHERE art_code=?',(code,)).fetchone()
        set_owner_state(update.effective_user.id,'art_drop_chance',art_code=code,art_existing_id=int(existing['id']) if existing else 0)
        await update.message.reply_text('شانس ظاهر شدن این آرت در هر گروه چند درصد باشد؟\nاز 1 تا 100؛ برای حالت عادی بنویس «عادی». آرت اختصاصی حتی با این درصد هم در ارسال عمومی/رندوم قرار نمی‌گیرد و فقط با واگذاری مستقیم استفاده می‌شود.')
        return
    if flow=='art_drop_chance':
        raw=(update.message.text or '').strip().lower()
        if raw in ('عادی','پیش فرض','پیش‌فرض','default','0','0'):
            chance=0
        else:
            try: chance=int(raw.replace('%',''))
            except ValueError:
                await update.message.reply_text('درصد را بین 1 تا 100 بفرست یا «عادی» بنویس.')
                return
            if not 1<=chance<=100:
                await update.message.reply_text('درصد باید بین 1 تا 100 باشد؛ برای حالت عادی «عادی» بنویس.')
                return
        _,pl=owner_state(update.effective_user.id)
        name=pl.get('art_name') or 'آرت'; bio=pl.get('art_bio') or ''; photo=pl.get('art_photo'); code=pl.get('art_code')
        existing_id=int(pl.get('art_existing_id') or 0)
        with db() as c:
            if existing_id:
                c.execute('UPDATE art_templates SET name=?,bio=?,photo=?,active=1,drop_chance=?,exclusive=?,exclusive_owner_id=? WHERE id=? AND art_code=?',
                          (name,bio,photo,chance,int(pl.get('art_exclusive') or 0),int(update.effective_user.id if pl.get('art_exclusive') else 0),existing_id,code))
                art_id=existing_id
            else:
                cur=c.execute('INSERT INTO art_templates(name,bio,photo,active,created_at,art_code,drop_chance,exclusive,exclusive_owner_id) VALUES(?,?,?,1,?,?,?,?,?)',
                              (name,bio,photo,int(time.time()),code,chance,int(pl.get('art_exclusive') or 0),int(update.effective_user.id if pl.get('art_exclusive') else 0)))
                art_id=cur.lastrowid
            c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',
                      (update.effective_user.id,'create_art',art_id,f'code={code}; chance={chance}',int(time.time())))
        clear_owner_state(update.effective_user.id)
        create_local_backup(force=True)
        await update.message.reply_text(
            f'✅ آرت «{html.escape(name)}» ذخیره شد.\nکد ثابت: <code>{html.escape(code)}</code>\n'
            f'شانس ظاهر شدن: {"عادی" if not chance else str(chance)+"%"}\n'
            f'{"آرت قبلی با همین کد بازیابی شد و مالکیت‌ها حفظ شدند." if existing_id else "آرت جدید ساخته شد."}',parse_mode='HTML')
        return

    if flow=='art_edit_name':
        name=update.message.text.strip()[:60]
        set_owner_state(update.effective_user.id,'art_edit_bio',art_name=name)
        await update.message.reply_text('بیوگرافی جدید را بفرست.'); return
    if flow=='art_edit_bio':
        bio=update.message.text.strip()[:2000]
        set_owner_state(update.effective_user.id,'art_edit_photo',art_bio=bio)
        await update.message.reply_text('عکس جدید را بفرست (یا بنویس نگه دار).'); return
    if flow=='art_edit_photo':
        txt=(update.message.text or '').strip()
        if txt in ('نگه دار','نگهدار','skip','همان'):
            _, pl = owner_state(update.effective_user.id)
            aid = int(pl.get('art_id') or 0)
            with db() as c:
                c.execute('UPDATE art_templates SET name=COALESCE(?,name), bio=COALESCE(?,bio) WHERE id=?',
                          (pl.get('art_name'), pl.get('art_bio'), aid))
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text('✅ آرت بدون تغییر عکس به‌روزرسانی شد.'); return
        await update.message.reply_text('عکس بفرست یا بنویس نگه دار.'); return
    if flow=='art_auto_hours':
        try: hours=float(update.message.text.strip().replace(',','.'))
        except ValueError:
            await update.message.reply_text('عدد ساعت بفرست.'); return
        if hours<=0 or hours>720:
            await update.message.reply_text('بین 0.1 تا 720.'); return
        with db() as c:
            c.execute("INSERT INTO scheduled_content(kind,interval_hours,enabled,last_sent) VALUES('art',?,1,0) ON CONFLICT(kind) DO UPDATE SET interval_hours=excluded.interval_hours",(hours,))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ فاصله خودکار آرت: {hours:g} ساعت'); return
    if flow=='boss_auto_hours':
        try: hours=float(update.message.text.strip().replace(',','.'))
        except ValueError:
            await update.message.reply_text('عدد ساعت بفرست.'); return
        if hours<=0 or hours>720:
            await update.message.reply_text('بین 0.1 تا 720.'); return
        with db() as c:
            c.execute("INSERT INTO scheduled_content(kind,interval_hours,enabled,last_sent) VALUES('boss',?,1,0) ON CONFLICT(kind) DO UPDATE SET interval_hours=excluded.interval_hours",(hours,))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ فاصله خودکار باس: {hours:g} ساعت'); return


    if flow=='egg_sell_set':
        try: val=int(update.message.text.strip().replace(',','').replace('٬',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        if val<0 or val>50_000_000:
            await update.message.reply_text('نامعتبر.'); return
        _, pl = owner_state(update.effective_user.id)
        rarity=(pl.get('egg_rarity') or 'common').lower()
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(f'egg_sell_max_{rarity}',str(val)))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ سقف فروش تخم {rarity} = 0 تا {val:,}'); return
    if flow=='upgrade_set_base':
        try: val=int(update.message.text.strip().replace(',',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('upgrade_base_cost',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(str(val),))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ پایه ارتقا = {val:,}'); return
    if flow=='upgrade_set_per':
        try: val=int(update.message.text.strip().replace(',',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('upgrade_per_level',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(str(val),))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ افزایش هر سطح = {val:,}'); return
    if flow=='upgrade_set_max':
        try: val=int(update.message.text.strip().replace(',',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('upgrade_global_max_cost',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(str(val),))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ سقف کلی ارتقا = {val:,}'); return
    if flow.startswith('black_magic_cfg_'):
        field=flow[len('black_magic_cfg_'):]
        if field=='text':
            value=(update.message.text or '').strip()[:1000]
            if not value: await update.message.reply_text('متن خالی نباشد.'); return
            key='black_magic_text'
        else:
            try: value=normalize_user_integer(update.message.text)
            except ValueError: await update.message.reply_text('فقط عدد صحیح بفرست.'); return
            bounds={'hits':(1,20),'min':(1,100000),'max':(1,100000),'interval':(1,3600),'level':(1,2000)}
            lo,hi=bounds[field]
            if not lo<=value<=hi: await update.message.reply_text(f'مقدار باید بین {lo} تا {hi} باشد.'); return
            if field=='min' and value>setting_int('black_magic_damage_max',70,1): await update.message.reply_text('حداقل دمیج نمی‌تواند از حداکثر بیشتر باشد.'); return
            if field=='max' and value<setting_int('black_magic_damage_min',20,1): await update.message.reply_text('حداکثر دمیج نمی‌تواند از حداقل کمتر باشد.'); return
            key={'hits':'black_magic_hits','min':'black_magic_damage_min','max':'black_magic_damage_max','interval':'black_magic_interval','level':'weapon_unlock_black_magic'}[field]
        with db() as c: c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(key,str(value)))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('تنظیم جادوی سیاه ذخیره شد.'); return
    if flow.startswith('weapon_cfg_global_'):
        key=flow[len('weapon_cfg_global_'):]
        if key in ('ice_hit_text','ice_block_text'):
            value=(update.message.text or '').strip()[:500]
            if not value: await update.message.reply_text('متن خالی نباشد.'); return
        else:
            try: value=normalize_user_integer(update.message.text)
            except ValueError: await update.message.reply_text('فقط عدد صحیح بفرست.'); return
            bounds={'ice_freeze_seconds':(1,3600),'ice_debuff_minutes':(1,1440),'ice_cooldown_bonus':(0,3600)}
            lo,hi=bounds[key]
            if not lo<=value<=hi: await update.message.reply_text(f'مقدار باید بین {lo} تا {hi} باشد.'); return
        with db() as c: c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(key,str(value)))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('تنظیم تیر یخی ذخیره شد.'); return
    if flow.startswith('weapon_cfg_'):
        field=flow.rsplit('_',1)[1]; key=payload.get('weapon_item')
        if key not in WEAPON_CATALOG or WEAPON_CATALOG[key].get('slot')!='weapon':
            clear_owner_state(update.effective_user.id); await update.message.reply_text('وسیله پیدا نشد؛ عملیات لغو شد.'); return
        raw=(update.message.text or '').strip()
        if field in ('text','hittext'):
            setting_key=f'weapon_upgrade_text_{key}' if field=='text' else f'weapon_hit_text_{key}'
            with db() as c:
                if raw=='لغو': c.execute('DELETE FROM settings WHERE key=?',(setting_key,))
                else: c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(setting_key,raw[:1200]))
            clear_owner_state(update.effective_user.id); await update.message.reply_text('متن سفارشی ذخیره/پاک شد.'); return
        if field=='name':
            value=raw[:60]
            if not value: await update.message.reply_text('نام خالی نباشد.'); return
            setting=f'shop_label_{key}'
        else:
            try: value=normalize_user_integer(raw)
            except ValueError: await update.message.reply_text('فقط عدد صحیح بفرست.'); return
            bounds={'damage':(0,500),'hit':(1,99),'level':(1,2000),'guard':(0,100),'cost':(0,50_000_000),'max':(1,1000),'arrowprice':(0,50_000_000),'capacitycost':(0,50_000_000)}
            if field not in bounds or not bounds[field][0]<=value<=bounds[field][1]:
                lo,hi=bounds.get(field,(0,0)); await update.message.reply_text(f'مقدار باید بین {lo} تا {hi} باشد.'); return
            if field=='level': setting=f'weapon_unlock_{key}'
            elif field=='cost': setting=f'weapon_upgrade_base_{key}'
            elif field=='max': setting=f'weapon_max_level_{key}'
            elif field=='arrowprice': setting=f'arrow_price_{key}'
            elif field=='capacitycost': setting=f'arrow_capacity_cost_{key}'
            else: setting=f'weapon_{field}_{key}'
        with db() as c: c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(setting,str(value)))
        clear_owner_state(update.effective_user.id); create_local_backup(force=True)
        await update.message.reply_text(f'✅ تنظیم {weapon_meta(key)["name"]} ذخیره شد و از همین لحظه اعمال می‌شود.')
        return
    if flow=='shop_set_label':
        label=update.message.text.strip()[:60]
        if not label:
            await update.message.reply_text('نام خالی نباشد.'); return
        key=payload.get('shop_item')
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(f'shop_label_{key}',label))
        clear_owner_state(update.effective_user.id); create_local_backup(force=True)
        await update.message.reply_text(f'✅ نام کالا ذخیره شد: {label}'); return
    if flow=='shop_set_price':
        try:
            price=normalize_user_integer(update.message.text)
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        if price<0 or price>50_000_000:
            await update.message.reply_text('قیمت نامعتبر است.'); return
        key=payload.get('shop_item')
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(f'shop_price_{key}',str(price)))
        clear_owner_state(update.effective_user.id); create_local_backup(force=True)
        await update.message.reply_text(f'✅ قیمت «{key}» = {price:,} سکه'); return
    if flow=='explore_set_cd':
        try:
            hours=float(update.message.text.strip().replace(',','.'))
        except ValueError:
            await update.message.reply_text('یک عدد معتبر بفرست (مثلاً 0 یا 2.5).'); return
        if hours<0 or hours>168:
            await update.message.reply_text('ساعت باید بین 0 تا 168 باشد.'); return
        tier=payload.get('explore_tier','normal')
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(f'explore_cd_hours_{tier}',str(hours)))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ کول‌داون کاوش {tier} = {hours:g} ساعت.')
        return
    if flow=='explore_set_cost':
        try:
            cost=int(update.message.text.strip().replace(',','').replace('٬',''))
        except ValueError:
            await update.message.reply_text('یک عدد صحیح بفرست.'); return
        if cost<0 or cost>10_000_000:
            await update.message.reply_text('هزینه نامعتبر است.'); return
        tier=payload.get('explore_tier','normal')
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(f'explore_cost_{tier}',str(cost)))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ هزینه کاوش {tier} = {cost:,} سکه.')
        return
    if flow=='owner_player_search':
        raw=(update.message.text or '').strip()
        uid=resolve_player_id(raw)
        if not uid and raw.lstrip('-').isdigit(): uid=int(raw)
        if not uid:
            with db() as c:
                r=c.execute('SELECT user_id FROM players WHERE username=? OR username=? COLLATE NOCASE OR display_name LIKE ? ORDER BY rowid DESC LIMIT 1',(raw,raw.lstrip('@'),f'%{raw}%')).fetchone()
            uid=int(r['user_id']) if r else None
        if not uid:
            await update.message.reply_text('بازیکنی با این آیدی یا یوزرنیم پیدا نشد؛ دوباره امتحان کن.')
            return
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'بازیکن پیدا شد: <code>{uid}</code>',parse_mode='HTML',reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton('👤 مشاهده و مدیریت بازیکن',callback_data=f'owner_player_{uid}')],[InlineKeyboardButton('🔎 جستجوی دوباره',callback_data='owner_player_search')]]))
        return
    if flow=='owner_player_dragon_edit':
        parts=(update.message.text or '').replace(',',' ').split()
        if len(parts)!=3:
            await update.message.reply_text('قالب درست: قدرت جان سطح — مثلاً 500 3000 12')
            return
        try: power,hp,level=map(int,parts)
        except ValueError:
            await update.message.reply_text('هر سه مقدار باید عدد صحیح باشند.'); return
        if power<1 or hp<1 or level<1 or level>2000:
            await update.message.reply_text('قدرت، جان و سطح باید مثبت باشند؛ سطح حداکثر 2000 است.'); return
        uid=int(payload.get('player_target_uid') or 0); key=payload.get('player_dragon_key')
        with db() as c:
            cur=c.execute('UPDATE dragon_owned SET power=?,hp=?,max_hp=?,level=? WHERE user_id=? AND dragon_key=?',(power,hp,hp,level,uid,key))
            active=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND is_active=1 LIMIT 1',(uid,key)).fetchone()
        if active: sync_active_to_player(uid,active)
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ مشخصات اژدها به‌روزرسانی شد.' if cur.rowcount else 'اژدهای موردنظر پیدا نشد.')
        return
    if flow=='start_button_label':
        key=payload.get('start_label_key')
        if key not in ('help','channel','support'):
            clear_owner_state(update.effective_user.id); await update.message.reply_text('کلید دکمه نامعتبر بود.'); return
        label=' '.join((update.message.text or '').split())[:60]
        if not label:
            await update.message.reply_text('نام دکمه خالی نباشد.'); return
        with db() as c: c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(f'start_btn_{key}_label',label))
        clear_owner_state(update.effective_user.id); await update.message.reply_text(f'✅ نام دکمه ذخیره شد: {label}'); return
    if flow=='start_button_channel':
        value=(update.message.text or '').strip()
        if value in ('حذف','غیرفعال','خاموش'):
            value=''
        elif value.lstrip('-').isdigit():
            try:
                ch=await context.bot.get_chat(int(value))
                if getattr(ch,'username',None): value='https://t.me/'+ch.username
                else: value=await context.bot.export_chat_invite_link(ch.id)
                if not value: raise ValueError('no invite link')
            except Exception:
                await update.message.reply_text('❌ چنل پیدا نشد یا لینک عمومی/دعوت قابل ساخت نیست. لینک دعوت را بفرست.'); return
        elif value.startswith('@'):
            value='https://t.me/'+value[1:]
        elif not (value.startswith('https://t.me/') or value.startswith('http://t.me/')):
            await update.message.reply_text('لینک معتبر t.me، آیدی عددی یا @username بفرست.'); return
        with db() as c: c.execute("INSERT INTO settings(key,value) VALUES('start_btn_channel',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(value,))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ تنظیم چنل Vargal ذخیره شد.'); return
    if flow=='start_button_support':
        value=(update.message.text or '').strip()
        if value in ('خودم','مالک','owner'):
            value='owner'
        elif value in ('حذف','غیرفعال','خاموش'):
            value='disabled'
        elif value.startswith('@'):
            value=value[1:]
        elif not value.lstrip('-').isdigit() and not re.fullmatch(r'[A-Za-z0-9_]{5,32}',value):
            await update.message.reply_text('آیدی عددی، @یوزرنیم یا «خودم» بفرست.'); return
        with db() as c: c.execute("INSERT INTO settings(key,value) VALUES('start_btn_support',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(value,))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ مقصد پشتیبانی ذخیره شد.'); return
    if flow=='start_help_content':
        # Text version; media is handled by owner_photo or the all-message router.
        set_owner_state(update.effective_user.id,'start_help_confirm',help_source_chat=update.effective_chat.id,help_source_message=update.effective_message.message_id,help_source_text=(update.effective_message.text or update.effective_message.caption or ''),help_source_media=bool(update.effective_message.photo or update.effective_message.document or update.effective_message.video or update.effective_message.animation or update.effective_message.audio or update.effective_message.voice))
        await update.message.reply_text('پیام راهنما دریافت شد. اگر پیام را ویرایش کنی، همان نسخه نهایی ذخیره می‌شود.\nوقتی آماده بودی «آره، ذخیره کن» را بزن؛ اگر هنوز می‌خواهی تغییر بدهی «نه، صبر کن» را بزن.',reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton('✅ آره، ذخیره کن',callback_data='owner_help_confirm')],[InlineKeyboardButton('⏳ نه، صبر کن',callback_data='owner_help_wait')]]))
        return
    if flow=='start_help_confirm':
        # Owner may send another message instead of editing the original; use the newest one.
        set_owner_state(update.effective_user.id,'start_help_confirm',help_source_chat=update.effective_chat.id,help_source_message=update.effective_message.message_id,help_source_text=(update.effective_message.text or update.effective_message.caption or ''),help_source_media=bool(update.effective_message.photo or update.effective_message.document or update.effective_message.video or update.effective_message.animation or update.effective_message.audio or update.effective_message.voice))
        await update.message.reply_text('نسخه جدید دریافت شد؛ همین پیام آخر ذخیره می‌شود. برای تأیید از دکمه آره استفاده کن.')
        return
    if flow=='start_private_text':
        text=update.message.text
        if text.strip()=='/skip':
            with db() as c: c.execute("DELETE FROM settings WHERE key='start_private_text'")
            clear_owner_state(update.effective_user.id); await update.message.reply_text('متن استارت پیوی به پیش‌فرض برگشت.'); return
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('start_private_text',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(text,))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ متن استارت پیوی ذخیره شد.'); return
    if flow=='start_group_text':
        text=update.message.text
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('start_group_text',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(text,))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ متن استارت گروه ذخیره شد.'); return
    if flow=='force_join_text':
        text=update.message.text
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('force_join_text',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(text,))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ متن جوین اجباری ذخیره شد.'); return
    if flow=='force_join_add':
        text=(update.message.text or '').strip()
        items=get_force_joins()
        chat_id=None; title=''; link=''
        if text.lstrip('-').isdigit():
            chat_id=int(text)
            try:
                ch=await context.bot.get_chat(chat_id)
                title=ch.title or ch.username or str(chat_id)
                if getattr(ch,'username',None): link='https://t.me/'+ch.username
                else:
                    try: link=await context.bot.export_chat_invite_link(chat_id)
                    except Exception: link=''
                if not link:
                    set_owner_state(update.effective_user.id,'force_join_add_forward',forward_chat_id=chat_id,forward_title=title)
                    await update.message.reply_text(f'چت «{title}» پیدا شد؛ لینک دعوت خصوصی آن را هم بفرست تا روی دکمه قرار بگیرد.')
                    return
            except Exception:
                await update.message.reply_text('❌ این چنل یا گروه پیدا نشد یا ربات به آن دسترسی ندارد. یک آیدی معتبر، لینک یا فوروارد پیام بفرست.')
                return
        elif text.startswith('@') or 't.me/' in text or 'telegram.me/' in text:
            if text.startswith('@'): text='https://t.me/'+text[1:]
            link=text
            path_part=text.split('://',1)[-1].split('/',1)[-1]
            segments=[part.split('?',1)[0] for part in path_part.strip('/').split('/') if part]
            first=segments[0] if segments else ''
            if first.startswith('+') or first=='joinchat':
                await update.message.reply_text('🔒 لینک دعوت خصوصی دریافت شد؛ برای بررسی عضویت، یک پیام از همان چنل/گروه هم فوروارد کن.')
                set_owner_state(update.effective_user.id,'force_join_add_forward',force_join_link=link)
                return
            if first=='c':
                await update.message.reply_text('🔒 این لینک پیام خصوصی است؛ پیام را فوروارد کن و لینک دعوت عضویت را هم بفرست.')
                set_owner_state(update.effective_user.id,'force_join_add',reset=True)
                return
            uname=(segments[1] if first=='s' and len(segments)>1 else first).lstrip('@')
            if not uname:
                await update.message.reply_text('لینک کامل چنل/گروه را بفرست.'); return
            try:
                ch=await context.bot.get_chat('@'+uname)
                chat_id=ch.id; title=ch.title or uname
                link='https://t.me/'+uname
            except Exception:
                await update.message.reply_text('❌ این چنل یا گروه وجود ندارد یا ربات نمی‌تواند آن را پیدا کند. لینک دیگری بفرست یا یک پیام از آن فوروارد کن.')
                return
        else:
            await update.message.reply_text('❌ ورودی معتبر نیست. آیدی عددی، لینک t.me یا فوروارد پیام چنل/گروه بفرست.')
            return
        items=[it for it in items if int(it.get('chat_id') or 0)!=int(chat_id)]
        items.append({'chat_id':int(chat_id),'title':title or str(chat_id),'invite_link':link or ''})
        save_force_joins(items)
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ «{title}» با شناسه {chat_id} به جوین اجباری اضافه شد.')
        return
    if flow=='force_join_add_forward':
        text=(update.message.text or '').strip()
        if not (text.startswith('https://t.me/') or text.startswith('http://t.me/') or text.startswith('https://telegram.me/') or text.startswith('http://telegram.me/')):
            await update.message.reply_text('لینک دعوت خصوصی را بفرست یا پیام کانال/گروه را فوروارد کن.')
            return
        _,pl=owner_state(update.effective_user.id)
        chat_id=int(pl.get('forward_chat_id') or 0); title=pl.get('forward_title') or str(chat_id)
        if not chat_id:
            await update.message.reply_text('شناسه چت از فوروارد پیدا نشد؛ دوباره پیام را فوروارد کن.')
            return
        items=get_force_joins(); items=[it for it in items if int(it.get('chat_id') or 0)!=chat_id]
        items.append({'chat_id':chat_id,'title':title,'invite_link':text})
        save_force_joins(items); clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ «{title}» به جوین اجباری اضافه شد.')
        return
    if flow=='exclusive_dragon_name':
        name=update.message.text.strip()[:40]
        if len(name)<2:
            await update.message.reply_text('نام حداقل 2 نویسه.'); return
        if name.lower() in ('common','rare','epic','legendary','لغو','انصراف'):
            await update.message.reply_text('این نام معتبر نیست؛ یک اسم واقعی بفرست.'); return
        set_owner_state(update.effective_user.id,'exclusive_dragon_rarity', reset=True, exclusive_name=name)
        await update.message.reply_text('✅ نام ثبت شد.\nکمیابی را بفرست: Common / Rare / Epic / Legendary'); return
    if flow=='exclusive_dragon_rarity':
        rarity=update.message.text.strip().title()
        if rarity not in ('Common','Rare','Epic','Legendary'):
            await update.message.reply_text('یکی از: Common, Rare, Epic, Legendary'); return
        set_owner_state(update.effective_user.id,'exclusive_dragon_power',exclusive_rarity=rarity)
        await update.message.reply_text('قدرت پایه اژدها را به عدد بفرست.'); return
    if flow=='exclusive_dragon_power':
        try: power=int(update.message.text.strip().replace(',',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        if power<1:
            await update.message.reply_text('قدرت باید مثبت باشد.'); return
        set_owner_state(update.effective_user.id,'exclusive_dragon_hp',exclusive_power=power)
        await update.message.reply_text('جان پایه را بفرست.'); return
    if flow=='exclusive_dragon_hp':
        try: hp=int(update.message.text.strip().replace(',',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        if hp<1:
            await update.message.reply_text('جان باید مثبت باشد.'); return
        set_owner_state(update.effective_user.id,'exclusive_dragon_stock',exclusive_hp=hp)
        await update.message.reply_text('چند بار بتوانی این اژدهای اختصاصی را هدیه بدهی؟ عدد 1 تا 100 بفرست یا «نامحدود».'); return
    if flow=='exclusive_dragon_stock':
        raw=update.message.text.strip()
        if raw in ('نامحدود','unlimited','-1','∞'):
            stock=-1
        else:
            try: stock=normalize_user_integer(raw)
            except ValueError: await update.message.reply_text('عدد بین 1 تا 100 یا «نامحدود» بفرست.'); return
            if not 1<=stock<=100: await update.message.reply_text('عدد سهمیه باید بین 1 تا 100 باشد.'); return
        set_owner_state(update.effective_user.id,'exclusive_dragon_max_level',exclusive_stock=stock)
        await update.message.reply_text('سقف سطح این اژدها چند باشد؟ (مثلاً 15)'); return
    if flow=='exclusive_dragon_max_level':
        try: mx=int(update.message.text.strip().replace(',',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        if not 5<=mx<=2000:
            await update.message.reply_text('بین 5 تا 2000.'); return
        set_owner_state(update.effective_user.id,'exclusive_dragon_upg_cost',exclusive_max_level=mx)
        await update.message.reply_text('حداکثر هزینه ارتقا چند سکه باشد؟ (مثلاً 700)'); return
    if flow=='exclusive_dragon_upg_cost':
        try: upg=int(update.message.text.strip().replace(',','').replace('٬',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        if not 1<=upg<=50_000_000:
            await update.message.reply_text('مبلغ نامعتبر.'); return
        set_owner_state(update.effective_user.id,'exclusive_dragon_images',exclusive_upgrade_max=upg,dragon_images=[])
        await update.message.reply_text('سه عکس را به‌ترتیب بفرست: 1) تخم  2) بچه  3) بالغ'); return
    if flow=='custom_edit_rarity':
        rarity=(update.message.text or '').strip().title()
        if rarity not in ('Common','Rare','Epic','Legendary'):
            await update.message.reply_text('یکی از این چهار مورد را وارد کن: Common / Rare / Epic / Legendary')
            return
        key=payload.get('custom_key')
        with db() as c:
            cur=c.execute('UPDATE custom_dragons SET rarity=? WHERE dragon_key=?',(rarity,key))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ کمیابی اژدها تغییر کرد.' if cur.rowcount else 'اژدها پیدا نشد.')
        return
    if flow=='custom_edit_name':

        name=update.message.text.strip()[:80]
        if not name: await update.message.reply_text('نام خالی است.'); return
        set_owner_state(update.effective_user.id,'custom_edit_power',custom_name_new=name)
        await update.message.reply_text('قدرت جدید را به عدد بفرست.')
        return
    if flow=='custom_edit_power':
        try: power=int(update.message.text.strip().replace(',',''))
        except ValueError: await update.message.reply_text('قدرت باید عدد باشد.'); return
        if power<1: await update.message.reply_text('قدرت باید بیشتر از صفر باشد.'); return
        set_owner_state(update.effective_user.id,'custom_edit_hp',custom_power_new=power)
        await update.message.reply_text('جان جدید (HP) را به عدد بفرست.')
        return
    if flow=='custom_edit_hp':
        try: hp=int(update.message.text.strip().replace(',',''))
        except ValueError: await update.message.reply_text('جان باید عدد باشد.'); return
        if hp<1: await update.message.reply_text('جان باید بیشتر از صفر باشد.'); return
        _,pl=owner_state(update.effective_user.id); key=pl.get('custom_key')
        with db() as c: c.execute('UPDATE custom_dragons SET name=?,power=?,hp=? WHERE dragon_key=?',(pl.get('custom_name_new'),pl.get('custom_power_new'),hp,key))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ نام، قدرت و جان اژدها به‌روزرسانی شد.')
        return
    if flow=='custom_dragon_name':
        try:
            name=(update.message.text or '').strip()[:80]
            if not name:
                await update.message.reply_text('نام خالی است؛ دوباره بفرست.'); return
            if name.lower() in ('common','rare','epic','legendary','لغو','انصراف','cancel'):
                await update.message.reply_text('این یک نام معتبر برای اژدها نیست. یک اسم واقعی بفرست (مثلاً اژدهای آتش).'); return
            set_owner_state(update.effective_user.id,'custom_dragon_rarity', reset=True, custom_name=name)
            await update.message.reply_text(
                f'✅ نام «{name}» ثبت شد.\n'
                f'حالا کمیابی را بنویس دقیقاً یکی از این‌ها:\n'
                f'Common\nRare\nEpic\nLegendary'
            )
        except Exception as exc:
            log.exception('custom_dragon_name failed: %s', exc)
            try:
                await update.message.reply_text(f'خطا در ثبت نام: {exc}\nدوباره بفرست یا /start بزن.')
            except Exception:
                pass
        return
    if flow=='custom_dragon_rarity':
        rarity=update.message.text.strip().title()
        if rarity not in ('Common','Rare','Epic','Legendary'):
            await update.message.reply_text('یکی از این چهار مورد را وارد کن: Common / Rare / Epic / Legendary'); return
        _, pl = owner_state(update.effective_user.id)
        set_owner_state(
            update.effective_user.id, 'custom_dragon_element', reset=True,
            custom_name=pl.get('custom_name'), custom_rarity=rarity
        )
        await update.message.reply_text(f'✅ کمیابی {rarity} ثبت شد.\nعنصر اژدها را بنویس (مثلاً آتش، یخ، سایه).')
        return
    if flow=='custom_dragon_element':
        element=update.message.text.strip()[:80]
        if not element: await update.message.reply_text('عنصر خالی است.'); return
        set_owner_state(update.effective_user.id,'custom_dragon_power',custom_element=element)
        await update.message.reply_text('قدرت اژدها را به عدد بفرست.')
        return
    if flow=='custom_dragon_power':
        try: power=int(update.message.text.strip().replace(',',''))
        except ValueError: await update.message.reply_text('قدرت باید عدد باشد.'); return
        if not 1<=power<=10000000: await update.message.reply_text('قدرت باید بین 1 تا 10٬000٬000 باشد.'); return
        set_owner_state(update.effective_user.id, 'custom_dragon_hp', custom_power=power)
        await update.message.reply_text('جان (HP) اژدها را به عدد بفرست.')
        return
    if flow=='custom_dragon_hp':
        try: hp=int(update.message.text.strip().replace(',',''))
        except ValueError: await update.message.reply_text('جان باید عدد باشد.'); return
        if not 1<=hp<=100000000: await update.message.reply_text('جان باید بین 1 تا 100٬000٬000 باشد.'); return
        set_owner_state(update.effective_user.id, 'custom_dragon_stock', custom_hp=hp)
        await update.message.reply_text('تعداد کل این اژدها در بازی چند تا باشد؟\nعدد بفرست یا بنویس «نامحدود».')
        return
    if flow=='custom_dragon_stock':
        raw=update.message.text.strip()
        if raw in ('نامحدود','unlimited','-1','∞'):
            stock=-1
        else:
            try: stock=normalize_user_integer(raw)
            except ValueError:
                await update.message.reply_text('عدد یا «نامحدود» بفرست.'); return
            if stock<1:
                await update.message.reply_text('حداقل 1 یا نامحدود.'); return
        set_owner_state(update.effective_user.id, 'custom_dragon_max_level', custom_stock=stock)
        await update.message.reply_text('سقف سطح این اژدها چند باشد؟ (مثلاً 15)\nدر سطح 5 بچه و در سطح 10 بالغ می‌شود.')
        return
    if flow=='custom_dragon_max_level':
        try: mx=int(update.message.text.strip().replace(',',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        if not 5<=mx<=2000:
            await update.message.reply_text('سقف سطح بین 5 تا 2000 باشد.'); return
        set_owner_state(update.effective_user.id, 'custom_dragon_upg_cost', custom_max_level=mx)
        await update.message.reply_text(
            'حداکثر هزینه ارتقا چند سکه باشد؟ (مثلاً 700)\n'
            'هزینه از کم شروع می‌شود و با بالا رفتن سطح تا همین عدد می‌رسد.'
        )
        return
    if flow=='custom_dragon_upg_cost':
        try: upg=int(update.message.text.strip().replace(',','').replace('٬',''))
        except ValueError:
            await update.message.reply_text('عدد بفرست.'); return
        if not 1<=upg<=50_000_000:
            await update.message.reply_text('مبلغ نامعتبر است.'); return
        _, pl = owner_state(update.effective_user.id)
        with db() as c:
            key=None
            for _ in range(20):
                candidate='custom_'+str(int(time.time()))+'_'+str(random.randint(100000,999999))
                if not c.execute('SELECT 1 FROM custom_dragons WHERE dragon_key=?',(candidate,)).fetchone():
                    key=candidate
                    break
            if key is None:
                await update.message.reply_text('❌ ساخت کلید یکتا ناموفق بود؛ دوباره تلاش کن.')
                return
        set_owner_state(
            update.effective_user.id, 'custom_dragon_images', reset=True,
            custom_name=pl.get('custom_name'), custom_rarity=pl.get('custom_rarity'),
            custom_element=pl.get('custom_element'), custom_power=pl.get('custom_power'),
            custom_hp=pl.get('custom_hp'), custom_stock=pl.get('custom_stock'),
            custom_max_level=pl.get('custom_max_level'), custom_upgrade_max=upg,
            custom_key=key, dragon_images=[]
        )
        await update.message.reply_text('✅ مشخصات ثبت شد.\nحالا 3 عکس را جداگانه بفرست (آلبوم نفرست):\n1) تخم\n2) بچه‌اژدها\n3) اژدهای بالغ')
        return
    if flow=='owner_give_boss_target':
        raw_target=update.message.text.strip()
        uid=resolve_player_id(raw_target)
        if not uid and raw_target.isdigit(): uid=int(raw_target)
        if not uid: await update.message.reply_text('یوزرنیم پیدا نشد؛ شناسه عددی تلگرام را بفرست یا از کاربر بخواه یک‌بار به ربات پیام بدهد.'); return
        with db() as c:
            c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(uid,raw_target if raw_target.startswith('@') else str(uid)))
        with db() as c: templates=c.execute('SELECT id,name FROM boss_templates ORDER BY id DESC').fetchall()
        if not templates: await update.message.reply_text('هنوز باس ذخیره‌شده‌ای وجود ندارد.'); return
        set_owner_state(update.effective_user.id,'owner_give_boss_choose',grant_uid=uid)
        kb=InlineKeyboardMarkup([[InlineKeyboardButton('🐦‍🔥 '+r['name'],callback_data=f'owner_give_boss_{r["id"]}')] for r in templates]+[[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]])
        await update.message.reply_text('باس موردنظر برای این بازیکن را انتخاب کن:',reply_markup=kb); return
    if flow=='owner_give_art_target':
        raw_target=update.message.text.strip()
        uid=resolve_player_id(raw_target)
        if not uid and raw_target.isdigit(): uid=int(raw_target)
        if not uid:
            await update.message.reply_text('بازیکن پیدا نشد؛ آیدی عددی یا یوزرنیم معتبر بفرست. برای یوزرنیم، کاربر باید قبلاً ربات را /start کرده باشد.')
            return
        with db() as c:
            c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(uid,raw_target if raw_target.startswith('@') else str(uid)))
            arts=c.execute('SELECT id,name,art_code FROM art_templates WHERE active=1 ORDER BY id DESC').fetchall()
        if not arts:
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text('هنوز آرت فعالی ذخیره نشده است؛ ابتدا از بخش ساخت آرت، آرت بساز.')
            return
        set_owner_state(update.effective_user.id,'owner_give_art_choose',grant_uid=uid)
        kb=InlineKeyboardMarkup([[InlineKeyboardButton('🖼 '+str(a['name'])[:40],callback_data=f'owner_give_art_{a["id"]}')] for a in arts]+[[InlineKeyboardButton('لغو',callback_data='owner_home')]])
        await update.message.reply_text(f'آرت موردنظر برای بازیکن {uid} را انتخاب کن:',reply_markup=kb)
        return
    if flow=='owner_give_target':
        raw_target=update.message.text.strip()
        uid=resolve_player_id(raw_target)
        if not uid and raw_target.isdigit(): uid=int(raw_target)
        if not uid:
            await update.message.reply_text('یوزرنیم پیدا نشد؛ شناسه عددی تلگرام را بفرست یا از کاربر بخواه یک‌بار به ربات پیام بدهد.')
            return
        with db() as c:
            c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(uid,raw_target if raw_target.startswith('@') else str(uid)))
        set_owner_state(update.effective_user.id,'owner_give_choose', reset=False, grant_uid=uid)
        choices = all_dragon_choices(include_inactive=False)
        with db() as c:
            custom_rows=c.execute('SELECT dragon_key,name,rarity,exclusive,gift_remaining,gift_limit,stock_remaining FROM custom_dragons WHERE active=1 ORDER BY created_at DESC').fetchall()
        stock_map={r['dragon_key']:dict(r) for r in custom_rows}
        if int(payload.get('exclusive_only') or 0):
            choices={r['dragon_key']:{'name':r['name'],'rarity':r['rarity']} for r in custom_rows if int(r['exclusive'] or 0)==1}
        buttons=[]
        for key,d in choices.items():
            label=str(d.get('name') or key)[:40]
            sr=stock_map.get(key)
            if sr and custom_gift_stock_left(sr)==0:
                label='❌ '+''.join(ch+'̶' for ch in label)+' · محدود بود، تمام شد'
            # callback_data must stay under 64 bytes
            cb=f'owner_give_{key}'
            if len(cb.encode('utf-8'))>64:
                cb=owner_fusion_token(update.effective_user.id, f'owner_give_{key}')
            buttons.append([InlineKeyboardButton(label, callback_data=cb)])
        if not buttons:
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text('هنوز اژدهایی ساخته نشده؛ اول از پنل مالک «ساخت اژدهای جدید» را کامل کن.')
            return
        await update.message.reply_text(f'اژدهایی که می‌خواهی به بازیکن {uid} بدهی را انتخاب کن:', reply_markup=InlineKeyboardMarkup(buttons))
        return
    if flow=='owner_fusion_name':
        name=update.message.text.strip()[:80]
        if not name: await update.message.reply_text('نام نمی‌تواند خالی باشد.'); return
        _,pl=owner_state(update.effective_user.id)
        set_owner_state(update.effective_user.id,'owner_fusion_power',fusion_name=name)
        await update.message.reply_text('قدرت پایه اژدهای تکامل‌یافته را به عدد بفرست.')
        return
    if flow=='owner_fusion_power':
        try: power=int(update.message.text.strip().replace(',',''))
        except ValueError: await update.message.reply_text('قدرت باید عدد باشد.'); return
        if not 1<=power<=10000000: await update.message.reply_text('قدرت باید بین 1 تا 10٬000٬000 باشد.'); return
        set_owner_state(update.effective_user.id,'owner_fusion_hp',fusion_power=power)
        await update.message.reply_text('مقدار جان (HP) اژدهای تکامل‌یافته را بفرست.')
        return
    if flow=='owner_fusion_hp':
        try: hp=int(update.message.text.strip().replace(',',''))
        except ValueError: await update.message.reply_text('جان باید عدد باشد.'); return
        if not 1<=hp<=100000000: await update.message.reply_text('جان باید بین 1 تا 100٬000٬000 باشد.'); return
        set_owner_state(update.effective_user.id,'owner_fusion_photo',fusion_hp=hp)
        await update.message.reply_text('حالا عکس اژدهای تکامل‌یافته را بفرست.')
        return
    if flow=='schedule_interval':
        try: hours=float(update.message.text.strip().replace(',','.'))
        except ValueError: await update.message.reply_text('عدد ساعت معتبر نیست.'); return
        if hours<0 or hours>720: await update.message.reply_text('عدد باید بین 0 تا 720 ساعت باشد.'); return
        _,pl=owner_state(update.effective_user.id); kind=pl.get('schedule_kind','art')
        with db() as c: c.execute('INSERT INTO scheduled_content(kind,interval_hours,enabled,last_sent) VALUES(?,?,?,0) ON CONFLICT(kind) DO UPDATE SET interval_hours=excluded.interval_hours,enabled=excluded.enabled',(kind,max(hours,0.01),1 if hours>0 else 0))
        clear_owner_state(update.effective_user.id); await update.message.reply_text(f'✅ زمان‌بندی {kind} تنظیم شد: {hours:g} ساعت؛ '+('فعال' if hours>0 else 'خاموش'))
        return
    if flow=='panel_asset_upload' and update.message.text.strip()=='حذف':
        _,pl=owner_state(update.effective_user.id); key=pl.get('panel_key','')
        with db() as c: c.execute('DELETE FROM panel_assets WHERE panel_key=?',(key,))
        clear_owner_state(update.effective_user.id); await update.message.reply_text(f'عکس بخش {key} حذف شد؛ پنل بدون عکس نمایش داده می‌شود.'); return
    if flow=='boss_edit_chance':
        raw=(update.message.text or '').strip().lower()
        if raw in ('عادی','پیش فرض','پیش‌فرض','default','0','0'):
            chance=0
        else:
            try: chance=int(raw.replace('%',''))
            except ValueError:
                await update.message.reply_text('درصد را بین 1 تا 100 بفرست یا «عادی» بنویس.'); return
            if not 1<=chance<=100:
                await update.message.reply_text('درصد باید بین 1 تا 100 باشد؛ برای حالت معمولی «عادی» بفرست.'); return
        tid=int(payload.get('boss_template_id') or 0)
        with db() as c: cur=c.execute('UPDATE boss_templates SET drop_chance=? WHERE id=?',(chance,tid))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ شانس ظهور باس تغییر کرد.' if cur.rowcount else 'باس پیدا نشد.')
        return
    if flow=='boss_edit_power':
        try: value=int(update.message.text.strip().replace(',',''))
        except ValueError: await update.message.reply_text('قدرت باید عدد باشد.'); return
        if value<1: await update.message.reply_text('قدرت باید بیشتر از صفر باشد.'); return
        set_owner_state(update.effective_user.id,'boss_edit_uses',boss_power_new=value)
        await update.message.reply_text('تعداد استفاده روزانه هر بازیکن را بفرست.')
        return
    if flow=='boss_edit_uses':
        try: value=int(update.message.text.strip())
        except ValueError: await update.message.reply_text('تعداد باید عدد باشد.'); return
        if not 1<=value<=100: await update.message.reply_text('تعداد باید بین 1 تا 100 باشد.'); return
        set_owner_state(update.effective_user.id,'boss_edit_guard',boss_uses_new=value)
        await update.message.reply_text('گارد جدید را به عدد بفرست؛ برای بدون گارد 0.')
        return
    if flow=='boss_edit_guard':
        try: value=int(update.message.text.strip().replace(',',''))
        except ValueError: await update.message.reply_text('گارد باید عدد باشد.'); return
        if value<0: await update.message.reply_text('گارد نمی‌تواند منفی باشد.'); return
        set_owner_state(update.effective_user.id,'boss_edit_duration',boss_guard_new=value)
        await update.message.reply_text('مدت حضور باس را به ساعت بفرست (1 تا 720).')
        return
    if flow=='boss_edit_duration':
        try: hours=float(update.message.text.strip().replace(',','.'))
        except ValueError: await update.message.reply_text('مدت باید عدد ساعت باشد.'); return
        if not 1<=hours<=720: await update.message.reply_text('مدت باید بین 1 تا 720 ساعت باشد.'); return
        set_owner_state(update.effective_user.id,'boss_edit_phrase',boss_duration_new=int(hours*3600))
        await update.message.reply_text('عبارت حمله جدید را بفرست.')
        return
    if flow=='boss_edit_phrase':
        phrase=' '.join(update.message.text.strip().split())[:50]
        if not phrase: await update.message.reply_text('عبارت خالی نباشد.'); return
        set_owner_state(update.effective_user.id,'boss_edit_dialogues',boss_phrase_new=phrase)
        await update.message.reply_text('10 دیالوگ جدید را بفرست؛ هرکدام در یک خط.')
        return
    if flow=='boss_edit_dialogues':
        lines=[x.strip() for x in update.message.text.splitlines() if x.strip()]
        if not 1<=len(lines)<=30: await update.message.reply_text('بین 1 تا 30 دیالوگ بفرست؛ هرکدام در یک خط.'); return
        _,pl=owner_state(update.effective_user.id); tid=int(pl.get('boss_template_id',0))
        with db() as c:
            c.execute('UPDATE boss_templates SET power=?,daily_uses=?,guard_hp=?,guard_max=?,expires_at=?,attack_phrase=?,dialogues=?,level=? WHERE id=?',
                      (pl.get('boss_power_new',100),pl.get('boss_uses_new',2),pl.get('boss_guard_new',0),pl.get('boss_guard_new',0),
                       pl.get('boss_duration_new',86400),pl.get('boss_phrase_new','باس حمله'),json.dumps(lines,ensure_ascii=False),
                       max(1,int(pl.get('boss_power_new',100))//100),tid))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ تنظیمات نبرد و دیالوگ‌های باس به‌روزرسانی شد.')
        return
    if flow=='boss_template_dialogues':
        lines=[x.strip() for x in update.message.text.splitlines() if x.strip()]
        if not 1<=len(lines)<=30: await update.message.reply_text('بین 1 تا 30 دیالوگ بفرست؛ هرکدام در یک خط.'); return
        _,pl=owner_state(update.effective_user.id); tid=int(pl.get('boss_template_id',0))
        with db() as c: c.execute('UPDATE boss_templates SET dialogues=? WHERE id=?',(json.dumps(lines,ensure_ascii=False),tid))
        clear_owner_state(update.effective_user.id); await update.message.reply_text('✅ دیالوگ‌های باس ذخیره شد.')
        return
    if flow == 'gift_code_text':
        code = ''.join((update.message.text or '').strip().split()).upper()[:40]
        if len(code) < 3:
            await update.message.reply_text('کد حداقل باید 3 نویسه باشد.'); return
        with db() as c:
            exists=c.execute('SELECT 1 FROM gift_codes WHERE code=?',(code,)).fetchone()
        if exists:
            await update.message.reply_text('این کد از قبل وجود دارد؛ کد دیگری انتخاب کن.'); return
        set_owner_state(update.effective_user.id,'gift_code_uses',gift_code=code)
        await update.message.reply_text('این کد چند بار قابل استفاده باشد؟ فقط تعداد دفعات را بفرست (1 تا 10000).')
        return
    if flow == 'gift_code_uses':
        try: uses=int(update.message.text.strip())
        except ValueError:
            await update.message.reply_text('تعداد مصرف باید عدد باشد.'); return
        if not 1<=uses<=10000:
            await update.message.reply_text('تعداد مصرف باید بین 1 تا 10000 باشد.'); return
        _,pl=owner_state(update.effective_user.id)
        set_owner_state(update.effective_user.id,'gift_code_select_dragon',gift_uses=uses)
        kb,count=gift_dragon_keyboard(update.effective_user.id)
        if not count:
            await update.message.reply_text('هیچ اژدهای اختصاصی فعالی پیدا نشد. اول از پنل مالک یک اژدهای اختصاصی بساز.',reply_markup=kb); return
        await update.message.reply_text('حالا اژدهای اختصاصی‌ای را که می‌خواهی به این کد وصل شود انتخاب کن:',reply_markup=kb)
        return
    if flow == 'gift_bind_code':
        code=''.join((update.message.text or '').strip().split()).upper()
        with db() as c: row=c.execute('SELECT * FROM gift_codes WHERE code=? COLLATE NOCASE',(code,)).fetchone()
        if not row:
            await update.message.reply_text('کد پیدا نشد.'); return
        code=row['code']
        set_owner_state(update.effective_user.id,'gift_bind_select_dragon',gift_code=code)
        kb,count=gift_dragon_keyboard(update.effective_user.id)
        if not count:
            await update.message.reply_text('اژدهای اختصاصی فعالی وجود ندارد.',reply_markup=kb); return
        await update.message.reply_text('اژدهای اختصاصی موردنظر را انتخاب کن:',reply_markup=kb)
        return
    if flow == 'gift_code_rename':
        _,pl=owner_state(update.effective_user.id); old=pl.get('gift_code')
        new=''.join((update.message.text or '').strip().split()).upper()[:40]
        if len(new)<3:
            await update.message.reply_text('کد جدید حداقل 3 نویسه باشد.'); return
        with db() as c:
            if c.execute('SELECT 1 FROM gift_codes WHERE code=?',(new,)).fetchone():
                await update.message.reply_text('این کد از قبل وجود دارد.'); return
            c.execute('UPDATE gift_codes SET code=?,updated_at=? WHERE code=?',(new,int(time.time()),old))
            c.execute('UPDATE gift_code_claims SET code=? WHERE code=?',(new,old))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ کد تغییر کرد. کد قبلی <code>{html.escape(old)}</code> دیگر کار نمی‌کند؛ کد جدید: <code>{html.escape(new)}</code>',parse_mode='HTML')
        return

    if flow == 'boss_photo':
        # Text fallback: owner may type «بدون عکس»
        txt = (update.message.text or '').strip()
        if txt in ('بدون عکس', 'بدون', 'skip', 'رد'):
            set_owner_state(update.effective_user.id, 'boss_name', boss_photo=None)
            await update.message.reply_text('عکس ثبت نشد.\nحالا نام باس را بفرست.')
        else:
            await update.message.reply_text('در این مرحله عکس باس را بفرست یا بنویس «بدون عکس».')
        return
    if flow == 'boss_name':
        name = update.message.text.strip()[:100]
        if not name:
            await update.message.reply_text('نام باس خالی است؛ فقط نام باس را بفرست.'); return
        set_owner_state(update.effective_user.id, 'boss_code', boss_name=name)
        await update.message.reply_text(f'نام ثبت شد: <b>{html.escape(name)}</b>\nحالا یک کد یکتای باس وارد کن (مثلاً BOSS-DRAGON-01).', parse_mode='HTML')
        return
    if flow == 'boss_code':
        code=''.join((update.message.text or '').upper().split())[:48]
        if not re.fullmatch(r'[A-Z0-9_-]{3,48}',code):
            await update.message.reply_text('کد فقط می‌تواند شامل حروف انگلیسی، عدد، خط تیره و زیرخط باشد؛ حداقل 3 کاراکتر.')
            return
        with db() as c:
            duplicate=c.execute('SELECT 1 FROM boss_templates WHERE boss_code=? COLLATE NOCASE',(code,)).fetchone()
        if duplicate:
            await update.message.reply_text('این کد قبلاً برای یک باس ثبت شده؛ کد دیگری انتخاب کن.')
            return
        set_owner_state(update.effective_user.id,'boss_bio',boss_code=code)
        await update.message.reply_text(f'کد <code>{html.escape(code)}</code> ثبت شد. حالا بیوگرافی باس را بفرست.',parse_mode='HTML')
        return
    if flow == 'boss_bio':
        bio = update.message.text.strip()[:3000]
        if not bio:
            await update.message.reply_text('بیوگرافی نمی‌تواند خالی باشد.'); return
        set_owner_state(update.effective_user.id, 'boss_hp', boss_bio=bio)
        await update.message.reply_text('حالا جان اولیه (HP) باس را به عدد بفرست.')
        return
    if flow == 'boss_hp':
        raw = update.message.text.strip().replace(',', '').replace('٬', '')
        try:
            hp = int(raw)
        except ValueError:
            await update.message.reply_text('جان باید عدد صحیح باشد.'); return
        if hp < 1 or hp > 1_000_000_000:
            await update.message.reply_text('جان باید بین 1 تا 1٬000٬000٬000 باشد.'); return
        set_owner_state(update.effective_user.id, 'boss_user_power', boss_hp=hp)
        await update.message.reply_text(
            'قدرت حمله‌ای که صاحب باس (وقتی باس را گرفت) می‌تواند به دیگران بزند را بفرست.\n'
            'این عدد حداکثر قدرت در سطح 20 است. از سطح 1 به تدریج تا سطح 20 به این مقدار می‌رسد.'
        )
        return
    if flow == 'boss_user_power':
        try:
            power = int(update.message.text.strip().replace(',', '').replace('٬', ''))
        except ValueError:
            await update.message.reply_text('قدرت باید عدد باشد.'); return
        if power < 1:
            await update.message.reply_text('قدرت باید بیشتر از صفر باشد.'); return
        set_owner_state(update.effective_user.id, 'boss_uses', boss_user_power=power)
        await update.message.reply_text('صاحب باس روزانه چند بار بتواند با این باس به دیگران حمله کند؟ (عدد)\nاین محدودیت فقط برای حملهٔ صاحب باس است؛ حمله به باس گروهی در گپ محدود نمی‌شود.')
        return
    if flow == 'boss_uses':
        try:
            uses = int(update.message.text.strip())
        except ValueError:
            await update.message.reply_text('تعداد استفاده باید عدد باشد.'); return
        if not 1 <= uses <= 50:
            await update.message.reply_text('تعداد باید بین 1 تا 50 باشد.'); return
        set_owner_state(update.effective_user.id, 'boss_reward', boss_uses=uses)
        await update.message.reply_text(
            'مجموع سکه جایزه این باس چقدر باشد؟\n'
            'این مبلغ بین همه ضربه‌زننده‌ها تقسیم می‌شود؛ 3 نفر برتر و قاتل سهم بیشتری می‌گیرند.\n'
            'مثلاً: 10000'
        )
        return
    if flow == 'boss_reward':
        try:
            reward = int(update.message.text.strip().replace(',', '').replace('٬', ''))
        except ValueError:
            await update.message.reply_text('مبلغ سکه باید عدد باشد.'); return
        if reward < 0 or reward > 100_000_000:
            await update.message.reply_text('مبلغ نامعتبر است.'); return
        set_owner_state(update.effective_user.id, 'boss_counter', boss_reward_coins=reward)
        await update.message.reply_text(
            'ضدحمله باس (وقتی کسی به باس گروه حمله می‌کند) را بفرست.\n'
            'اگر نمی‌خواهی ضدحمله داشته باشد 0 بفرست.\n'
            'اگر عدد بفرستی، دقیقاً همان مقدار به مهاجم وارد می‌شود؛ گاهی هم ممکن است ضدحمله نزند.'
        )
        return
    if flow == 'boss_counter':
        try:
            counter = int(update.message.text.strip().replace(',', '').replace('٬', ''))
        except ValueError:
            await update.message.reply_text('ضدحمله باید عدد باشد (0 برای بدون ضدحمله).'); return
        if counter < 0:
            await update.message.reply_text('ضدحمله نمی‌تواند منفی باشد.'); return
        set_owner_state(update.effective_user.id, 'boss_phrase', boss_counter=counter)
        await update.message.reply_text(
            'عبارت فعال‌سازی حمله را بفرست (مثلاً: حمله).\n'
            'این عبارت به صورت تک‌فاصله در پیام باس نمایش داده می‌شود و با ریپلای روی پیام باس کار می‌کند.\n'
            'می‌توانی بعداً استیکر هم تنظیم کنی.'
        )
        return
    if flow == 'boss_phrase':
        phrase = ' '.join(update.message.text.strip().split())[:60] or 'حمله'
        set_owner_state(update.effective_user.id,'boss_drop_chance',boss_attack_phrase=phrase)
        await update.message.reply_text('شانس ظاهر شدن این باس در هر گروه چند درصد باشد؟\nاز 1 تا 100؛ اگر مثل بقیه باس‌ها باشد «عادی» بفرست.')
        return
    if flow == 'boss_drop_chance':
        raw_chance=(update.message.text or '').strip().lower()
        if raw_chance in ('عادی','پیش فرض','پیش‌فرض','خالی','default'):
            chance=0
        else:
            try: chance=int(raw_chance.replace('%',''))
            except ValueError:
                await update.message.reply_text('درصد را بین 1 تا 100 بفرست یا «عادی» بنویس.'); return
            if not 1<=chance<=100:
                await update.message.reply_text('درصد باید بین 1 تا 100 باشد؛ برای حالت معمولی «عادی» بفرست.'); return
        set_owner_state(update.effective_user.id,'boss_upgrade_budget',boss_drop_chance=chance)
        await update.message.reply_text('سقف کل هزینه ارتقای باس از سطح 1 تا Max چقدر باشد؟ (مثلاً 200000 سکه)\nاین مبلغ بین تمام ارتقاها تا سطح 20 تقسیم می‌شود و مجموع هزینه‌ها از آن بیشتر نمی‌شود.')
        return
    if flow == 'boss_upgrade_budget':
        raw=(update.message.text or '').strip().replace(',','').replace('٬','').replace('،','')
        try: budget=int(raw)
        except ValueError:
            await update.message.reply_text('مبلغ را به عدد صحیح بفرست؛ مثلاً 200000.'); return
        if not 190 <= budget <= 2_000_000_000:
            await update.message.reply_text('سقف کل ارتقا باید بین 190 تا 2,000,000,000 سکه باشد.'); return
        _, pl = owner_state(update.effective_user.id)
        chance=max(0,min(100,int(pl.get('boss_drop_chance',0) or 0)))
        phrase=pl.get('boss_attack_phrase','حمله')
        max_power = int(pl.get('boss_user_power', 100))
        base_power = max(1, max_power // 20)
        draft = {
            'name': pl.get('boss_name', 'باس'),
            'boss_code': pl.get('boss_code',''),
            'reward_coins': int(pl.get('boss_reward_coins',5000)),
            'bio': pl.get('boss_bio', ''),
            'hp': int(pl.get('boss_hp', 1000)),
            'photo': pl.get('boss_photo'),
            'power': max_power,  # max power at level 20 for owned boss
            'base_power': base_power,
            'daily_uses': int(pl.get('boss_uses', 2)),
            'guard_hp': 0,
            'guard_max': 0,
            'counter_damage': int(pl.get('boss_counter', 0)),
            'duration': 86400,
            'attack_phrase': phrase,
            'drop_chance': chance,
            'dialogues': '[]',
            'template_id': None,
            'level': 1,
            'max_upgrade_cost': budget,
            'max_level': 20,
            'owner_id': update.effective_user.id,
        }
        set_owner_state(update.effective_user.id, '', boss_draft=draft)
        photo_note = '🖼 عکس: دارد' if draft.get('photo') else '🖼 عکس: ندارد'
        preview = (
            f"پیش‌نمایش باس:\n"
            f"🐉 <b>{html.escape(draft['name'])}</b>\n"
            f"🧬 کد: <code>{html.escape(draft.get('boss_code',''))}</code>\n"
            f"{photo_note}\n"
            f"❤️ جان: <b>{draft['hp']:,}</b>\n"
            f"📝 {html.escape(draft['bio'][:200])}\n"
            f"⚔️ قدرت صاحب باس (سطح 20): <b>{draft['power']:,}</b> (از {draft['base_power']:,} در سطح 1)\n"
            f"💰 سقف کل هزینه ارتقا تا Max: <b>{draft['max_upgrade_cost']:,}</b> سکه | سطح نهایی: <b>{draft['max_level']}</b>\n"
            f"🔁 استفاده روزانه: <b>{draft['daily_uses']}</b>\n"
            f"🎲 شانس ظاهر شدن: <b>{'عادی' if not chance else str(chance)+'%'}</b>\n"
            f"💢 ضدحمله گروه: <b>{draft['counter_damage']:,}</b>\n"
            f"⌨️ عبارت حمله: <code>{html.escape(draft['attack_phrase'])}</code>\n\n"
            f"اگر اوکی است تأیید کن؛ در غیر این صورت ویرایش را بزن."
        )
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton('✅ اوکیه', callback_data='owner_boss_save'),
             InlineKeyboardButton('✏️ ویرایش', callback_data='owner_boss')],
            [InlineKeyboardButton('❌ لغو', callback_data='owner_cancel')]
        ])
        await update.message.reply_text(preview, parse_mode='HTML', reply_markup=kb)
        return
    if flow in ('boss_details', 'boss_edit_details'):
        parts = update.message.text.split('\n', 2)
        if len(parts) < 3:
            await update.message.reply_text('سه بخش لازم است: نام باس، جان اولیه، بیوگرافی.'); return
        try:
            hp = int(parts[1].strip())
        except ValueError:
            await update.message.reply_text('جان اولیه باید عدد صحیح باشد.'); return
        if hp < 1:
            await update.message.reply_text('جان اولیه باید بیشتر از صفر باشد.'); return
        template_id=payload.get('boss_template_id')
        previous_chance=0
        if template_id:
            with db() as c:
                prev=c.execute('SELECT drop_chance FROM boss_templates WHERE id=?',(int(template_id),)).fetchone()
            if prev: previous_chance=int(prev['drop_chance'] or 0)
        old_template=None
        if template_id:
            with db() as c:
                old_template=c.execute('SELECT boss_code,reward_coins FROM boss_templates WHERE id=?',(int(template_id),)).fetchone()
        draft = {'name': parts[0].strip()[:100], 'bio': parts[2].strip()[:3000], 'hp': hp, 'template_id': template_id, 'drop_chance': previous_chance,
                 'boss_code': old_template['boss_code'] if old_template else '',
                 'reward_coins': int(old_template['reward_coins'] or 5000) if old_template else 5000}
        if not draft['name'] or not draft['bio']:
            await update.message.reply_text('نام و بیوگرافی نباید خالی باشند.'); return
        set_owner_state(update.effective_user.id, '', boss_draft=draft)
        await update.message.reply_text(
            f"پیش‌نمایش باس:\n🐉 {draft['name']}\nجان اولیه: {hp}\nبیو: {draft['bio']}\n\n"
            'این باس ذخیره می‌شود و هنوز به گروه‌ها ارسال نخواهد شد.',
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton('✅ تأیید و ذخیره', callback_data='owner_boss_save'), InlineKeyboardButton('❌ لغو', callback_data='owner_cancel')]])
        )

    # Unknown / stale flow: never stay silent
    if flow:
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(
            f'⚠️ مرحله «{flow}» نامعتبر یا ناتمام بود و لغو شد.\n'
            f'/start بزن و از پنل دوباره شروع کن.'
        )
    return


async def owner_photo(update,context):

    if not is_owner(update.effective_user) or update.effective_chat.type!='private':
        return
    flow, payload = owner_state(update.effective_user.id)
    if update.message.photo:
        fid = update.message.photo[-1].file_id
    elif update.message.document and (update.message.document.mime_type or '').startswith('image/'):
        fid = 'document:' + update.message.document.file_id
    else:
        await update.message.reply_text('لطفاً عکس را به‌صورت تصویر یا فایل تصویری بفرست؛ فایل‌های غیرتصویری پذیرفته نیستند.')
        return

    if flow == 'gift_code_edit_photo':
        key=payload.get('dragon_key')
        if not key:
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text('کلید اژدها پیدا نشد؛ عملیات لغو شد.'); return
        stage_index=max(0,min(2,int(payload.get('stage_index') or 0)))
        with db() as c:
            if stage_index==2:
                c.execute('UPDATE custom_dragons SET photo=? WHERE dragon_key=? AND exclusive=1',(fid,key))
            c.execute('INSERT INTO dragon_assets(dragon_key,stage_index,file_id) VALUES(?,?,?) ON CONFLICT(dragon_key,stage_index) DO UPDATE SET file_id=excluded.file_id',(key,stage_index,fid))
        clear_owner_state(update.effective_user.id)
        stage_name=('تخم','بچه‌اژدها','بالغ')[stage_index]
        await update.message.reply_text(f'✅ عکس مرحله «{stage_name}» اژدهای اختصاصی تغییر کرد. اژدهای دارندگان قبلی حفظ شد.')
        return

    if flow == 'art_photo':
        _, pl = owner_state(update.effective_user.id)
        set_owner_state(update.effective_user.id,'art_code',art_photo=fid)
        await update.message.reply_text(
            '✅ عکس آرت دریافت شد.\nحالا کد اختصاصی و ثابت این آرت را بفرست.\n'
            'اگر بعداً آرت را حذف و دوباره با همین کد بسازی، همان آرت قبلی و مالکیت‌های قبلی حفظ می‌شوند؛ کد جدید یعنی آرت جدید.'
        )
        return
    if flow == 'art_edit_photo':
        _, pl = owner_state(update.effective_user.id)
        aid = int(pl.get('art_id') or 0)
        name = pl.get('art_name')
        bio = pl.get('art_bio')
        with db() as c:
            c.execute('UPDATE art_templates SET name=COALESCE(?,name), bio=COALESCE(?,bio), photo=? WHERE id=?',
                      (name, bio, fid, aid))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ آرت به‌روزرسانی شد.')
        return
    if flow == 'start_private_photo':

        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('start_private_photo',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(fid,))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ عکس استارت پیوی ذخیره شد.')
        return

    if flow == 'exclusive_dragon_images':
        images = list(payload.get('dragon_images') or [])
        images.append(fid)
        set_owner_state(update.effective_user.id, 'exclusive_dragon_images', dragon_images=images)
        create_local_backup(force=True)
        stage_names = ['تخم', 'بچه‌اژدها', 'بالغ']
        if len(images) < 3:
            await update.message.reply_text(
                f'✅ عکس {stage_names[len(images)-1]} دریافت شد ({len(images)}/3).\nحالا عکس «{stage_names[len(images)]}» را بفرست.'
            )
            return
        _, pl = owner_state(update.effective_user.id)
        name = pl.get('exclusive_name') or payload.get('exclusive_name')
        rarity = pl.get('exclusive_rarity') or 'Legendary'
        power = int(pl.get('exclusive_power') or 100)
        hp = int(pl.get('exclusive_hp') or 500)
        exclusive_stock=int(pl.get('exclusive_stock',-1) if pl.get('exclusive_stock') is not None else -1)
        if not name:
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text('اطلاعات ناقص بود؛ دوباره از «اژدهاسازی اختصاصی» شروع کن.')
            return
        key = 'ex_' + re.sub(r'[^a-zA-Z0-9_]+', '_', name)[:20].strip('_').lower() + '_' + str(random.randint(100000,999999))
        if not key or key.startswith('ex__'):
            key = f'ex_{int(time.time())}_{random.randint(100000,999999)}'
        with db() as c:
            while c.execute('SELECT 1 FROM custom_dragons WHERE dragon_key=?',(key,)).fetchone():
                key = f'ex_{int(time.time())}_{random.randint(100000,999999)}'
        try:
            with db() as c:
                dragon_code='DRG-'+hashlib.sha1((key+str(time.time_ns())).encode()).hexdigest()[:10].upper()
                c.execute(
                    'INSERT INTO custom_dragons(dragon_key,name,rarity,element,power,hp,defense,skill,food,photo,active,created_at,stock,stock_remaining,exclusive,max_level,upgrade_max_cost,dragon_code,gift_limit,gift_remaining) '
                    'VALUES(?,?,?,?,?,?,0,?,?,?,1,?,?,?,1,?,?,?,?,?) '
                    'ON CONFLICT(dragon_key) DO UPDATE SET name=excluded.name,rarity=excluded.rarity,power=excluded.power,hp=excluded.hp,photo=excluded.photo,active=1,exclusive=1,max_level=excluded.max_level,upgrade_max_cost=excluded.upgrade_max_cost',
                    (key, name, rarity, 'اختصاصی', power, hp, 'قدرت ویژه', 'خوراک ویژه', images[2], int(time.time()), -1, -1,
                     int(payload.get('exclusive_max_level') or payload.get('custom_max_level') or 2000),
                     int(payload.get('exclusive_upgrade_max') or payload.get('custom_upgrade_max') or 0),dragon_code,exclusive_stock,exclusive_stock)
                )
                for stage_index, image_id in enumerate(images[:3]):
                    c.execute('INSERT OR REPLACE INTO dragon_assets(dragon_key,stage_index,file_id) VALUES(?,?,?)',
                              (key, stage_index, image_id))
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',
                          (update.effective_user.id, 'create_exclusive_dragon', None, key, int(time.time())))
            create_local_backup(force=True)
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text(
                f'✅ اژدهای اختصاصی «{name}» ساخته شد.\nکلید: <code>{html.escape(key)}</code>\nوارد کاوش نمی‌شود؛ با دادن به بازیکن یا کد هدیه از تخم شروع می‌شود.',
                parse_mode='HTML'
            )
        except Exception as exc:
            await update.message.reply_text(f'❌ ذخیره خطا داد: {exc}')
        return

    if flow == 'boss_photo':
        set_owner_state(update.effective_user.id, 'boss_name', boss_photo=fid)
        await update.message.reply_text('✅ عکس باس ثبت شد.\nحالا نام باس را بفرست.')
        return

    if flow == 'custom_dragon_images':
        images = list(payload.get('dragon_images') or [])
        images.append(fid)
        # Persist after every photo so adult stage is never lost.
        set_owner_state(update.effective_user.id, 'custom_dragon_images', dragon_images=images)
        create_local_backup(force=True)
        stage_names = ['تخم', 'بچه‌اژدها', 'بالغ']
        if len(images) < 3:
            await update.message.reply_text(
                f'✅ عکس {stage_names[len(images)-1]} دریافت شد ({len(images)}/3).\nحالا عکس «{stage_names[len(images)]}» را بفرست.'
            )
            return
        key = payload.get('custom_key')
        name = payload.get('custom_name')
        rarity = payload.get('custom_rarity') or 'Common'
        element = payload.get('custom_element') or 'نامشخص'
        try:
            power = int(payload.get('custom_power') or 100)
            hp = int(payload.get('custom_hp') or 500)
        except Exception:
            power, hp = 100, 500
        if not key or not name:
            # Re-read fresh state in case payload was stale
            _, fresh = owner_state(update.effective_user.id)
            key = key or fresh.get('custom_key')
            name = name or fresh.get('custom_name')
            rarity = fresh.get('custom_rarity') or rarity
            element = fresh.get('custom_element') or element
            power = int(fresh.get('custom_power') or power)
            hp = int(fresh.get('custom_hp') or hp)
            images = list(fresh.get('dragon_images') or images)
        if not key or not name:
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text('❌ اطلاعات ساخت ناقص بود. از پنل مالک دوباره «ساخت اژدهای جدید» را بزن.')
            return
        try:
            with db() as c:
                stock = int(payload.get('custom_stock', -1) if payload.get('custom_stock') is not None else -1)
                try:
                    _, fresh2 = owner_state(update.effective_user.id)
                    stock = int(fresh2.get('custom_stock', stock))
                except Exception:
                    pass
                dragon_code='DRG-'+hashlib.sha1((key+str(time.time_ns())).encode()).hexdigest()[:10].upper()
                c.execute(
                    'INSERT INTO custom_dragons(dragon_key,name,rarity,element,power,hp,defense,skill,food,photo,active,created_at,stock,stock_remaining,exclusive,max_level,upgrade_max_cost,dragon_code,gift_limit,gift_remaining) '
                    'VALUES(?,?,?,?,?,?,0,?,?,?,1,?,?,?,0,?,?,?,?,?) '
                    'ON CONFLICT(dragon_key) DO UPDATE SET name=excluded.name,rarity=excluded.rarity,element=excluded.element,'
                    'power=excluded.power,hp=excluded.hp,photo=excluded.photo,active=1,stock=excluded.stock,stock_remaining=excluded.stock_remaining,exclusive=0,max_level=excluded.max_level,upgrade_max_cost=excluded.upgrade_max_cost',
                    (key, name, rarity, element, power, hp, 'قدرت ویژه', 'خوراک متناسب', images[2], int(time.time()), stock, stock,
                     int(payload.get('custom_max_level') or 2000), int(payload.get('custom_upgrade_max') or 0),dragon_code,stock,stock)
                )
                for stage_index, image_id in enumerate(images[:3]):
                    c.execute('INSERT OR REPLACE INTO dragon_assets(dragon_key,stage_index,file_id) VALUES(?,?,?)',
                              (key, stage_index, image_id))
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',
                          (update.effective_user.id, 'create_dragon', None, key, int(time.time())))
            create_local_backup(force=True)
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text(f'✅ اژدهای «{name}» ساخته شد.\n📸 تخم + بچه + بالغ ذخیره شد و در کاوش فعال است.')
        except Exception as exc:
            await update.message.reply_text(f'❌ ذخیره اژدها خطا داد: {exc}\nعکس بالغ را دوباره بفرست یا ساخت را از اول شروع کن.')
        return

    if flow == 'custom_edit_single_photo':
        key=payload.get('custom_key'); stage_idx=int(payload.get('stage_index',-1))
        if not key or stage_idx not in (0,1,2):
            clear_owner_state(update.effective_user.id); await update.message.reply_text('مرحله یا اژدها نامعتبر بود.'); return
        with db() as c:
            exists=c.execute('SELECT 1 FROM custom_dragons WHERE dragon_key=?',(key,)).fetchone()
            if not exists: clear_owner_state(update.effective_user.id); await update.message.reply_text('اژدها پیدا نشد.'); return
            c.execute('INSERT INTO dragon_assets(dragon_key,stage_index,file_id) VALUES(?,?,?) ON CONFLICT(dragon_key,stage_index) DO UPDATE SET file_id=excluded.file_id',(key,stage_idx,fid))
            if stage_idx==2: c.execute('UPDATE custom_dragons SET photo=? WHERE dragon_key=?',(fid,key))
        create_local_backup(force=True)
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ عکس {("تخم","بچه","بالغ")[stage_idx]} اژدها به‌روزرسانی شد.')
        return

    if flow == 'custom_edit_photos':
        images = list(payload.get('dragon_images') or [])
        images.append(fid)
        set_owner_state(update.effective_user.id, 'custom_edit_photos', dragon_images=images)
        if len(images) < 3:
            await update.message.reply_text(f'عکس مرحله {len(images)} ثبت شد ({len(images)}/3)؛ عکس بعدی را بفرست.')
            return
        key = payload.get('custom_key')
        if not key:
            clear_owner_state(update.effective_user.id)
            await update.message.reply_text('❌ کلید اژدها پیدا نشد.')
            return
        with db() as c:
            c.execute('UPDATE custom_dragons SET photo=? WHERE dragon_key=?', (images[2], key))
            for idx, image_id in enumerate(images[:3]):
                c.execute('INSERT OR REPLACE INTO dragon_assets(dragon_key,stage_index,file_id) VALUES(?,?,?)', (key, idx, image_id))
        create_local_backup(force=True)
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ هر سه تصویر اژدها به‌روزرسانی شد.')
        return

    if flow == 'owner_fusion_photo':
        parent_a = payload.get('fusion_a'); parent_b = payload.get('fusion_b'); name = payload.get('fusion_name')
        power = int(payload.get('fusion_power', 100)); hp = int(payload.get('fusion_hp', 500))
        key = 'fusion_' + re.sub(r'[^a-zA-Z0-9_]+', '_', str(parent_a) + '_' + str(parent_b))[:45]
        with db() as c:
            c.execute(
                'INSERT INTO fusion_templates(parent_a,parent_b,name,dragon_key,power,hp,photo,created_at) VALUES(?,?,?,?,?,?,?,?) '
                'ON CONFLICT(dragon_key) DO UPDATE SET name=excluded.name,power=excluded.power,hp=excluded.hp,photo=excluded.photo,active=1',
                (parent_a, parent_b, name, key, power, hp, fid, int(time.time()))
            )
            c.execute('INSERT OR REPLACE INTO dragon_assets(dragon_key,stage_index,file_id) VALUES(?,?,?)', (key, 2, fid))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ دستور تکامل «{name}» ذخیره شد.')
        return

    if flow == 'panel_asset_upload':
        key = payload.get('panel_key', '')
        with db() as c:
            c.execute('INSERT INTO panel_assets(panel_key,file_id) VALUES(?,?) ON CONFLICT(panel_key) DO UPDATE SET file_id=excluded.file_id', (key, fid))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text(f'✅ عکس بخش {key} ذخیره شد.')
        return

    if flow == 'explore_image':
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('explore_photo',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value", (fid,))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ عکس کاوش تغییر کرد.')
        return

    if flow == 'welcome_image':
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('welcome_photo',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value", (fid,))
        clear_owner_state(update.effective_user.id)
        await update.message.reply_text('✅ عکس پیام خوش‌آمدگویی ذخیره شد.')
        return

    await update.message.reply_text('برای این عکس مرحله‌ای فعال نیست؛ از پنل مالک عملیات موردنظر را دوباره انتخاب کن.')


async def save_boss_template(update,context):
    q=update.callback_query; _,state=owner_state(q.from_user.id); draft=state.get('boss_draft')
    if not draft:
        await q.message.reply_text('اطلاعات باس پیدا نشد. دوباره تلاش کن.'); return
    with db() as c:
        if draft.get('template_id'):
            c.execute(
                "UPDATE boss_templates SET name=?,bio=?,max_hp=?,boss_code=?,power=?,attack_phrase=?,daily_uses=?,"
                "guard_hp=?,guard_max=?,expires_at=?,level=?,dialogues=?,photo=?,counter_damage=?,base_power=?,user_power=?,drop_chance=?,reward_coins=?,max_upgrade_cost=?,max_level=? WHERE id=?",
                (draft['name'], draft['bio'], draft['hp'], draft.get('boss_code',''), draft.get('power',100),
                 draft.get('attack_phrase','حمله'), draft.get('daily_uses',2),
                 draft.get('guard_hp',0), draft.get('guard_max',0), draft.get('duration',86400),
                 draft.get('level',1), draft.get('dialogues','[]'), draft.get('photo'),
                 draft.get('counter_damage',0), draft.get('base_power',10),
                 draft.get('power',100), int(draft.get('drop_chance') or 0), int(draft.get('reward_coins',5000)), int(draft.get('max_upgrade_cost',200000)), int(draft.get('max_level',20)), draft['template_id'])
            )
            result = '✅ مشخصات باس ذخیره‌شده ویرایش شد.'
        else:
            c.execute(
                "INSERT INTO boss_templates(name,bio,max_hp,created_at,boss_code,power,attack_phrase,daily_uses,"
                "guard_hp,guard_max,expires_at,level,owner_id,dialogues,photo,counter_damage,base_power,user_power,drop_chance,reward_coins,max_upgrade_cost,max_level) "
                "VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (draft['name'], draft['bio'], draft['hp'], int(time.time()), draft.get('boss_code',''),
                 draft.get('power',100), draft.get('attack_phrase','حمله'), draft.get('daily_uses',2),
                 draft.get('guard_hp',0), draft.get('guard_max',0), draft.get('duration',86400),
                 draft.get('level',1), draft.get('owner_id', q.from_user.id),
                 draft.get('dialogues','[]'), draft.get('photo'),
                 draft.get('counter_damage',0), draft.get('base_power',10), draft.get('power',100), int(draft.get('drop_chance') or 0), int(draft.get('reward_coins',5000)), int(draft.get('max_upgrade_cost',200000)), int(draft.get('max_level',20)))
            )
            result = '✅ باس با موفقیت ذخیره شد. برای ارسال از «ارسال باس‌های ذخیره‌شده» استفاده کن.'
        c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',
                  (q.from_user.id, 'save_boss', draft.get('template_id'), draft.get('name',''), int(time.time())))
    clear_owner_state(q.from_user.id)
    create_local_backup(force=True)
    await q.message.reply_text(result)



def player_profile_html(user, p):
    if not p.get('has_dragon'):
        # A collection row is the durable source of truth; repair the legacy cache before claiming no dragon.
        fixed=ensure_battle_dragon(int(p.get('user_id') or getattr(user,'id',0)))
        if fixed: p=fixed
    if not p.get('has_dragon'):
        return (f'<b>🐉 پنل اژدها</b>\nاین بخش در دسترس نیست\n'
                f'🪙 سکه: <b>{int(p.get("coins",0)):,}</b> | 💎 الماس: <b>{int(p.get("diamonds",0)):,}</b>\n'
                f'⚡ انرژی: <b>{int(p.get("energy",0)):,}/{int(p.get("energy_capacity",2000)):,}</b>')
    d=dragon_meta(p.get('dragon_key'))
    dragon_level=int(p.get('level',1))
    try:
        with db() as c:
            dl=c.execute('SELECT level FROM dragon_owned WHERE user_id=? AND is_active=1 LIMIT 1',(int(p.get('user_id') or getattr(user,'id',0)),)).fetchone()
        if dl: dragon_level=int(dl['level'])
    except Exception: pass
    raw_name=str(d.get('name') or p.get('dragon_name') or 'Dragon')
    name=html.escape(raw_name)
    stage=str(p.get('dragon_stage') or 'adult').lower()
    stage_label={'egg':'egg','baby':'baby','adult':'adult'}.get(stage,stage)
    title=title_text(p.get('level',1))
    title_line=f'👑 لقب: <b>{html.escape(title)}</b>\n' if title and title!='بی‌لقب' else ''
    return (f'<b>🐉 پنل اژدها</b>\n<b>{name} ( {stage_label} )</b>\n\n'
            f'- سطح کاراکتر: <b>{int(p.get("level",1))}</b>\n'
            f'- سطح اژدها: <b>{dragon_level}</b>\n'
            f'- لقب: <b>{html.escape(title if title and title!="بی‌لقب" else "فعلا لقب فعالی نداره")}</b>\n\n'
            f'❤️ وضعیت سلامتی <b>{int(p.get("hp",0)):,}/{int(p.get("max_hp",0)):,}</b>\n'
            f'⚡ انرژی <b>{int(p.get("energy",0)):,} / {int(p.get("energy_capacity",2000)):,}</b>\n'
            f'🎖️ تجربه (XP): <b>{int(p.get("xp",0)):,}</b>\n'
            f'⚔️ قدرت: <b>{int(p.get("power",0)):,}</b>')


async def show_titles(q, uid, p):
    current,next_item,pct,bar=title_progress(p['level'])
    lines=[]
    for required,name in DRAGON_TITLES:
        if p['level']>=required:
            lines.append(f"🔓 <b>{html.escape(name)}</b> — سطح {required}")
        else:
            lines.append(f"🔒 <b>{html.escape(name)}</b> — سطح {required}")
    if next_item:
        remaining=max(0,int(next_item[0])-int(p.get('level',1)))
        line=f'{remaining} کیل دیگه تا {html.escape(next_item[1])}'
        next_text=f'<b>{line} !</b>' if remaining<=12 else line
    else:
        next_text='🎉 تمام لقب‌ها را باز کرده‌ای!'
    count=sum(1 for required,_ in DRAGON_TITLES if p['level']>=required)
    current_name=f"<b>{html.escape(current[1])}</b>" if current else 'هنوز لقبی نداری'
    body=(f"🏅 <b>لقب‌های بازشده: {count}</b> از 20\n"
          f"{current_name}\n\n"
          f"پیشرفت: {bar} {pct}%\n{next_text}\n\n" + '\n'.join(lines))
    await edit_panel(q,body,back_keyboard(uid),parse_mode='HTML')

HELP_TEXT = ("📖 <b>راهنمای DRAGON REALM</b>\n\n"
             "🧭 <b>کاوشگری:</b> با خرج سکه، تخم اژدها پیدا کن.\n"
             "🥚 <b>تخم‌ها:</b> زمان باقی‌مانده تا تولد اژدها را ببین.\n"
             "🐉 <b>اژدهای من:</b> سطح، جان، قدرت و مشخصات اژدها را نمایش می‌دهد.\n"
             "🧪 <b>آزمایشگاه:</b> ارتقا و ترکیب اژدهاها؛ تکامل ترکیبی با 50٬000 سکه و زمان یک دقیقه انجام می‌شود.\n"
             "⚔️ <b>نبرد گروهی:</b> روی پیام باس ریپلای کن و «اژدها حمله» بنویس؛ هر گروه باس مستقل خودش را دارد.\n"
             "🏅 <b>لقب‌ها:</b> با بالا رفتن سطح تا 2000، لقب‌ها به‌ترتیب باز می‌شوند.\n"
             "👤 <b>من:</b> پروفایل، سطح، لقب و مهارتت را نشان می‌دهد.\n"
             "📯 <b>تجهیزگاه:</b> آیتم‌هایت را ببین.\n"
             "🏪 <b>فروشگاه:</b> اقتصاد بازی بر پایه سکه و الماس است.\n"
             "🏰 <b>قبیله‌ها:</b> قبیله بساز، عضو شو و مأموریت روزانه انجام بده.\n"
             "🔋 <b>استراحت:</b> انرژی را بازیابی کن.\n\n"
             "💡 برای نبرد با بازیکن، روی پیام او ریپلای کن و «اژدها حمله» بنویس.")


async def show_help(q,uid):
    await edit_panel(q,HELP_TEXT,back_keyboard(uid),parse_mode='HTML')


async def show_rest(q, user):
    p=player_for(user); cap=max(1,int(p.get('energy_capacity',2000))); energy=int(p['energy'])
    started=int(p.get('sleep_started',0) or 0); now=int(time.time())
    if started and int(p.get('sleep_until',0) or 0)>now:
        elapsed=max(0,now-started); pct=min(100,int(energy*100/cap))
        remaining=max(0,int(p.get('sleep_until',now) or now)-now)
        body=f'💤 <b>اژدها در حال استراحت است</b>\n⚡ انرژی: <b>{energy:,}/{cap:,}</b>\n⏳ زمان باقی‌مانده: <b>{remaining//60}</b> دقیقه'
        buttons=[]
        if elapsed>=1200: buttons.append([InlineKeyboardButton('🌤 بیدار کردن اژدها',callback_data=user_cb(user.id,'rest_stop'))])
        buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'home'))])
        await edit_panel_no_media(q,body,InlineKeyboardMarkup(buttons),parse_mode='HTML')
    elif energy*100 < cap*60:
        buttons=[[InlineKeyboardButton('💤 استراحت کردن',callback_data=user_cb(user.id,'rest_sleep'))],
                 [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'home'))]]
        await edit_panel_no_media(q,'اژدهات کمی خسته‌س',InlineKeyboardMarkup(buttons))
    else:
        await edit_panel_no_media(q,'فعلا اژدهات سرحاله.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'home'))]]))

async def start_sleep(update, context):
    user=update.effective_user; p=player_for(user); now=int(time.time()); cap=max(1,int(p.get('energy_capacity',2000)))
    if int(p.get('sleep_started',0) or 0) and int(p.get('sleep_until',0) or 0)>now:
        await update.effective_message.reply_text('💤 اژدها از قبل خوابیده است؛ از پنل استراحت وضعیتش را ببین.')
        return
    if int(p['energy'])>=int(p.get('energy_capacity',2000)):
        await update.effective_message.reply_text('⚡ انرژی اژدها همین حالا کامل است.')
        return
    duration=max(1, int(((cap-int(p['energy']))*3600 + cap-1)//cap)); update_player(user.id,sleep_started=now,sleep_until=now+duration,sleep_energy_start=int(p['energy']))
    await update.effective_message.reply_text('💤 اژدها به خواب رفت؛ زمان استراحت متناسب با انرژی ازدست‌رفته محاسبه می‌شود. پس از کامل‌شدن انرژی خودکار بیدار می‌شود.')

# ---------------- DRAGON REALM V5 EXTENSIONS ----------------
def active_collection(uid):
    with db() as c:
        return c.execute("SELECT * FROM dragon_owned WHERE user_id=? AND is_active=1 ORDER BY rowid DESC LIMIT 1",(uid,)).fetchone()

def collection_rows(uid):
    with db() as c:
        return c.execute("SELECT * FROM dragon_owned WHERE user_id=? ORDER BY is_active DESC,level DESC,rowid DESC",(uid,)).fetchall()

def egg_rows(uid):
    with db() as c:
        return c.execute("SELECT * FROM user_eggs WHERE user_id=? AND hatched=0 ORDER BY acquired_at DESC",(uid,)).fetchall()


def ensure_battle_dragon(uid):
    """Make sure players row matches an owned baby/adult dragon before combat.
    Fixes false 'no dragon' when collection has dragons but players.has_dragon drifted."""
    uid = int(uid)
    with db() as c:
        p = c.execute('SELECT * FROM players WHERE user_id=?', (uid,)).fetchone()
        if not p:
            return None
        p = dict(p)
        stage = str(p.get('dragon_stage') or '')
        has = int(p.get('has_dragon') or 0) == 1
        key = str(p.get('dragon_key') or '')
        # Already battle-ready. Recreate a missing collection row from the durable legacy player row;
        # this prevents a temporary collection/catalog mismatch from making the dragon disappear.
        if has and key and stage in ('baby', 'adult') and int(p.get('power') or 0) > 0:
            owned = c.execute("SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?",(uid,key,stage)).fetchone()
            if not owned:
                c.execute("INSERT OR IGNORE INTO dragon_owned(user_id,dragon_key,stage,level,xp,power,hp,max_hp,energy,is_active,agility,flame,dragon_skin,energy_capacity) VALUES(?,?,?,?,?,?,?,?,?,1,?,?,?,?)",
                          (uid,key,stage,int(p.get('level') or 1),int(p.get('xp') or 0),int(p.get('power') or 1),int(p.get('hp') or 1),int(p.get('max_hp') or 1),int(p.get('energy') or 0),int(p.get('agility') or 0),int(p.get('flame') or 0),int(p.get('dragon_skin') or 0),int(p.get('energy_capacity') or 2000)))
                owned=c.execute("SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?",(uid,key,stage)).fetchone()
            if owned:
                # Normalize legacy rows every time: exactly one collection entry may be active.
                c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?', (uid,))
                c.execute(
                    "UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?",
                    (uid, key, stage)
                )
                return p
        # Prefer currently marked active non-egg
        active = c.execute(
            "SELECT * FROM dragon_owned WHERE user_id=? AND is_active=1 AND stage IN ('baby','adult') LIMIT 1",
            (uid,)
        ).fetchone()
        if not active:
            active = c.execute(
                "SELECT * FROM dragon_owned WHERE user_id=? AND stage IN ('baby','adult') "
                "ORDER BY CASE stage WHEN 'adult' THEN 0 ELSE 1 END, level DESC, power DESC LIMIT 1",
                (uid,)
            ).fetchone()
        if active:
            c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?', (uid,))
            c.execute(
                "UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?",
                (uid, active['dragon_key'], active['stage'])
            )
            # sync outside this connection to reuse update_player
            row = dict(active)
        else:
            return None
    sync_active_to_player(uid, row)
    with db() as c:
        p2 = c.execute('SELECT * FROM players WHERE user_id=?', (uid,)).fetchone()
        return dict(p2) if p2 else None


def can_battle_dragon(p):
    """True if player dict is ready for PvP/boss attacks."""
    if not p:
        return False
    if int(p.get('has_dragon') or 0) != 1:
        return False
    stage = str(p.get('dragon_stage') or '')
    if stage not in ('baby', 'adult'):
        return False
    if not p.get('dragon_key'):
        return False
    return True



def art_caption(name, bio, claimable=True):
    # Keep the command on the same instruction line so Telegram displays it as copyable code.
    text = f"<b>{html.escape(str(name))}</b>\n\n{html.escape(str(bio or '').strip())}"
    if claimable:
        prompt=get_setting('art_claim_prompt') or 'برای دریافت این آرت، دستور زیر را در پاسخ به همین پیام بفرست:'
        prompt=' '.join(str(prompt).split())
        text += f"\n\n{html.escape(prompt)} <code>/dragon</code>\n⏳ فقط 24 ساعت برای دریافت فرصت داری."
    return text


def media_file_id(value):
    value=str(value or '')
    return value[9:] if value.startswith('document:') else value


def media_is_document(value):
    return str(value or '').startswith('document:')


async def reply_asset(target, file_id, caption=None, reply_markup=None, parse_mode='HTML'):
    if caption is not None:
        caption=str(caption).translate(str.maketrans('۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩','01234567890123456789'))
        if str(parse_mode).upper().endswith('HTML'):
            caption=bold_visible_numbers(caption)
    fid=media_file_id(file_id)
    if media_is_document(file_id):
        return await target.reply_document(fid,caption=caption,reply_markup=reply_markup,parse_mode=parse_mode)
    return await target.reply_photo(fid,caption=caption,reply_markup=reply_markup,parse_mode=parse_mode)


async def send_art_to_chat(bot, chat_id, art_row, event_expire=True):
    """Send art to a group and register claim message. Returns message_id or None."""
    caption = bold_visible_numbers('<b>🫟 یه آرت جدید افتاد تو گروه !</b>\n\n' + art_caption(art_row['name'], art_row['bio'], claimable=True))
    try:
        if art_row.get('photo'):
            if media_is_document(art_row['photo']):
                msg = await bot.send_document(chat_id, media_file_id(art_row['photo']), caption=caption, parse_mode='HTML')
            else:
                msg = await bot.send_photo(chat_id, art_row['photo'], caption=caption, parse_mode='HTML')
        else:
            msg = await bot.send_message(chat_id, caption, parse_mode='HTML')
    except Exception as exc:
        log.warning('send art failed %s: %s', chat_id, exc)
        return None
    expires = int(time.time()) + 24 * 3600
    with db() as c:
        c.execute(
            'INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',
            (f'art_msg_{chat_id}_{msg.message_id}', json.dumps({'art_id': art_row['id'], 'expires': expires}))
        )
    return msg.message_id


def get_art_claim(chat_id, message_id):
    raw = get_setting(f'art_msg_{chat_id}_{message_id}')
    if not raw:
        return None
    try:
        data = json.loads(raw)
        if int(data.get('expires') or 0) < int(time.time()):
            return None
        return data
    except Exception:
        return None


def get_art_drop_claimer(chat_id, message_id):
    with db() as c:
        row=c.execute('SELECT claimer_name,user_id,art_id FROM art_drop_claims WHERE chat_id=? AND message_id=?',(int(chat_id),int(message_id))).fetchone()
    return dict(row) if row else None

def mark_art_drop_claimed(chat_id, message_id, claimer_name, art_name):
    # Kept for compatibility with older call sites; the claim itself is recorded atomically in claim_art().
    with db() as c:
        c.execute('UPDATE art_drop_claims SET claimer_name=? WHERE chat_id=? AND message_id=?',(str(claimer_name),int(chat_id),int(message_id)))


def custom_gift_stock_left(row):
    vals=[]
    for key in ('stock_remaining','gift_remaining'):
        try: v=int(row[key])
        except Exception: v=-1
        if v>=0: vals.append(v)
    return min(vals) if vals else -1

def art_progress_bar(total):
    total=max(0,min(100,int(total)))
    filled=min(10,max(1,total//10) if total>0 else 0)
    return '▰'*filled+'▱'*(10-filled)

def art_claim_success_text(art_name, claimer_name, total):
    return (f'<b>🎉 {html.escape(str(claimer_name))} 👑 فن‌آرت «{html.escape(str(art_name))}» رو گرفت!</b>\n\n'
            f'📦 {art_progress_bar(total)} {total}/100\n'
            f'برای دیدن کالکشن کاملت: <code>آرت من</code>')

def art_claim_taken_text(art_name, claimer_name):
    return (f'<b>🫟 این آرت رو {html.escape(str(claimer_name))} زودتر از تو گرفته !</b>\n'
            f'دفه بعد سریع‌تر باش')

def claim_art(user_id, art_id, chat_id=None, message_id=None, claimer_name='بازیکن'):
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        art=c.execute('SELECT * FROM art_templates WHERE id=? AND active=1',(int(art_id),)).fetchone()
        if not art: return None,'این آرت دیگر در دسترس نیست.'
        owned=c.execute('SELECT 1 FROM art_owned WHERE user_id=? AND art_id=?',(int(user_id),int(art_id))).fetchone()
        if owned: return None,f"{art['name']} از قبل تو کالکشنته !\nبا «آرت من» می‌تونی ببینیش."
        total=int(c.execute('SELECT COUNT(*) FROM art_owned WHERE user_id=?',(int(user_id),)).fetchone()[0])
        if total>=100: return None,'ظرفیت کالکشن آرتت پر شده؛ حداکثر 100 آرت می‌توانی داشته باشی.'
        if chat_id is not None and message_id is not None:
            prior=c.execute('SELECT claimer_name,user_id FROM art_drop_claims WHERE chat_id=? AND message_id=?',(int(chat_id),int(message_id))).fetchone()
            if prior:
                return None,'TAKEN:'+str(prior['claimer_name'] or prior['user_id'])
            c.execute('INSERT INTO art_drop_claims(chat_id,message_id,user_id,art_id,claimer_name,claimed_at) VALUES(?,?,?,?,?,?)',
                      (int(chat_id),int(message_id),int(user_id),int(art_id),str(claimer_name),int(time.time())))
        c.execute('INSERT INTO art_owned(user_id,art_id,acquired_at) VALUES(?,?,?)',(int(user_id),int(art_id),int(time.time())))
        c.execute('INSERT INTO player_profile_art(user_id,art_id) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET art_id=excluded.art_id',(int(user_id),int(art_id)))
        art_dict=dict(art); art_dict['collection_total']=total+1
    create_local_backup(force=True)
    return art_dict,None


def user_profile_art_id(uid):
    with db() as c:
        r = c.execute('SELECT art_id FROM player_profile_art WHERE user_id=?', (int(uid),)).fetchone()
        return int(r['art_id']) if r else None


def set_profile_art(uid, art_id):
    with db() as c:
        own = c.execute('SELECT 1 FROM art_owned WHERE user_id=? AND art_id=?', (int(uid), int(art_id))).fetchone()
        if not own:
            return False
        c.execute('INSERT INTO player_profile_art(user_id,art_id) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET art_id=excluded.art_id',
                  (int(uid), int(art_id)))
        return True


def get_art_template(art_id):
    with db() as c:
        r = c.execute('SELECT * FROM art_templates WHERE id=?', (int(art_id),)).fetchone()
        return dict(r) if r else None



def sync_active_to_player(uid, row):
    """Atomically mirror exactly one active owned dragon into the legacy players row."""
    if not row:
        with db() as c:
            c.execute("UPDATE dragon_owned SET is_active=0 WHERE user_id=?",(int(uid),))
            c.execute("UPDATE players SET has_dragon=0,dragon_key='',dragon_name='',dragon_stage='',power=0,hp=0,max_hp=0 WHERE user_id=?",(int(uid),))
        return
    stage=row['stage'] or 'adult'
    name=dragon_meta(row['dragon_key']).get('name',row['dragon_key']) + (' بچه' if stage=='baby' else '')
    with db() as c:
        c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?',(int(uid),))
        c.execute('UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?',(int(uid),row['dragon_key'],stage))
        c.execute('''UPDATE players SET has_dragon=1,dragon_key=?,dragon_name=?,dragon_stage=?,
                     power=?,hp=?,max_hp=?,level=?,xp=?,energy=?,agility=?,flame=?,dragon_skin=?,energy_capacity=?
                     WHERE user_id=?''',
                  (row['dragon_key'],name,stage,row['power'],row['hp'],row['max_hp'],row['level'],row['xp'],row['energy'],
                   row['agility'] if 'agility' in row.keys() else 0,
                   row['flame'] if 'flame' in row.keys() else 0,
                   row['dragon_skin'] if 'dragon_skin' in row.keys() else 0,
                   row['energy_capacity'] if 'energy_capacity' in row.keys() else 2000,int(uid)))

def dragon_meta(key):
    base=DRAGONS.get(key)
    with db() as c: custom=c.execute('SELECT * FROM custom_dragons WHERE dragon_key=?',(key,)).fetchone()
    if base and custom:
        merged=dict(base); merged.update(dict(custom)); return merged
    if base: return base
    if custom: return dict(custom)
    # A fused dragon already owned by a player must remain resolvable even if its
    # template is later disabled for new fusion/discovery.
    with db() as c: row=c.execute('SELECT name,power,hp,parent_a,parent_b FROM fusion_templates WHERE dragon_key=?',(key,)).fetchone()
    if row: return {'name':row['name'],'power':row['power'],'hp':row['hp'],'rarity':'Fusion','element':'تکامل‌یافته','defense':0,'skill':'قدرت ترکیبی'}
    return {'name':key,'power':100,'hp':500,'rarity':'Unknown','element':'نامشخص','defense':0,'skill':''}

def panel_asset(key):
    with db() as c:
        r=c.execute('SELECT file_id FROM panel_assets WHERE panel_key=?',(key,)).fetchone()
    return r['file_id'] if r else None

async def edit_panel_asset(q, text, markup, key, parse_mode='HTML'):
    if text is not None:
        text=str(text).translate(str.maketrans('۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩','01234567890123456789'))
        if str(parse_mode).upper().endswith('HTML'):
            text=bold_visible_numbers(text)
    photo=panel_asset(key)
    if not photo:
        await edit_panel(q,text,markup,parse_mode=parse_mode); return
    from telegram import InputMediaPhoto
    try:
        if media_is_document(photo):
            await q.message.reply_document(media_file_id(photo),caption=text,parse_mode=parse_mode,reply_markup=markup)
        elif q.message.photo:
            await q.edit_message_media(media=InputMediaPhoto(photo,caption=text,parse_mode=parse_mode),reply_markup=markup)
        else:
            await q.message.reply_photo(photo,caption=text,parse_mode=parse_mode,reply_markup=markup)
    except Exception:
        await edit_panel(q,text,markup,parse_mode=parse_mode)

async def show_collection(q, uid):
    rows=collection_rows(uid); eggs=egg_rows(uid)
    buttons=[]
    for r in rows:
        name=dragon_meta(r['dragon_key']).get('name',r['dragon_key'])
        suffix='فعال' if r['is_active'] else ('بچه' if r['stage']=='baby' else 'بالغ')
        buttons.append([InlineKeyboardButton(f"🐉 {name} · {suffix}",callback_data=user_cb(uid,f"dragon_item_{r['dragon_key']}_{r['stage']}"))])
    for e in eggs:
        name=dragon_meta(e['dragon_key']).get('name',e['dragon_key'])
        buttons.append([InlineKeyboardButton(f"🥚 تخم {name}",callback_data=user_cb(uid,f"egg_item_{e['id']}"))])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))])
    body='🥚 <b>تخم‌ها + اژدهایان</b>\nهر اژدها مستقل ذخیره می‌شود؛ برای دیدن عکس و انتخاب، روی نامش بزن.'
    if not rows and not eggs: body+='\n\nهنوز تخم یا اژدهایی نداری؛ کاوش کن.'
    await edit_panel_asset(q,body,InlineKeyboardMarkup(buttons),'eggs',parse_mode='HTML')

async def show_dragon_item(q, uid, key, stage):
    with db() as c:
        row = c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?', (uid, key, stage)).fetchone()
        asset = c.execute(
            'SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=?',
            (key, {'egg': 0, 'baby': 1, 'adult': 2}.get(stage, 2))
        ).fetchone()
    if not row:
        await edit_panel(q, 'این اژدها در مجموعه‌ات نیست.', back_keyboard(uid)); return
    d = dragon_meta(key)
    name = d.get('name', key)
    level = int(row['level'] or 1)
    max_level, _ = dragon_upgrade_params(key)
    cost = calc_upgrade_cost(level, key)
    body = (
        f"🐉 <b>{html.escape(name)}</b>\n"
        f"مرحله: {stage} | سطح: <b>{level}</b>/{max_level}{' (Max)' if level>=max_level else ''}\n"
        f"⚔️ قدرت: {int(row['power']):,}\n❤️ جان: {int(row['hp']):,}/{int(row['max_hp']):,}\n"
        f"⚡ انرژی: {int(row['energy']):,}\n"
        f"💰 هزینه ارتقا بعدی: <b>{cost:,}</b> سکه\n"
        + ('⭐ اژدهای فعال توست.' if row['is_active'] else 'برای استفاده، سوییچ کن.')
    )
    buttons = []
    if stage != 'egg' and level < max_level:
        buttons.append([InlineKeyboardButton(f'⬆️ ارتقا ({cost:,} سکه)', callback_data=user_cb(uid, f'drag_up_{key}_{stage}'))])
    buttons.append([InlineKeyboardButton('🔁 سوییچ', callback_data=user_cb(uid, f'switch_{key}_{stage}'))])
    buttons.append([InlineKeyboardButton('🗑 حذف اژدها', callback_data=user_cb(uid, f'drag_delask_{key}_{stage}'))])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن', callback_data=user_cb(uid, 'eggs'))])
    kb = InlineKeyboardMarkup(buttons)
    try:
        if asset and asset['file_id']:
            if media_is_document(asset['file_id']):
                await q.message.reply_document(media_file_id(asset['file_id']),caption=body,parse_mode='HTML',reply_markup=kb)
            elif q.message.photo:
                from telegram import InputMediaPhoto
                await q.edit_message_media(InputMediaPhoto(asset['file_id'], caption=body, parse_mode='HTML'), reply_markup=kb)
            else:
                await q.message.reply_photo(asset['file_id'], caption=body, parse_mode='HTML', reply_markup=kb)
                try: await q.message.delete()
                except Exception: pass
            return
    except Exception:
        pass
    await edit_panel(q, body, kb, parse_mode='HTML')



async def hatch_inventory_egg(q, uid, egg_id):
    with db() as c:
        egg=c.execute('SELECT * FROM user_eggs WHERE id=? AND user_id=? AND hatched=0',(egg_id,uid)).fetchone()
        if not egg:
            await edit_panel(q,'این تخم قبلاً باز شده یا دیگر وجود ندارد.',back_keyboard(uid)); return
        key=egg['dragon_key']; d=dragon_meta(key)
        baby_power=max(20,int(d['power']*.35)); baby_hp=max(100,int(d['hp']*.55))
        existing=c.execute("SELECT 1 FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage='baby'",(uid,key)).fetchone()
        c.execute('UPDATE user_eggs SET hatched=1 WHERE id=?',(egg_id,))
        if existing:
            c.execute("UPDATE dragon_owned SET xp=xp+50,level=level+1,power=power+10,max_hp=max_hp+50,hp=MIN(max_hp+50,hp+50) WHERE user_id=? AND dragon_key=? AND stage='baby'",(uid,key))
        else:
            c.execute("INSERT INTO dragon_owned(user_id,dragon_key,stage,level,xp,power,hp,max_hp,energy,is_active) VALUES(?,?, 'baby',1,0,?,?,?,2000,0)",(uid,key,baby_power,baby_hp,baby_hp))
        active=c.execute('SELECT 1 FROM dragon_owned WHERE user_id=? AND is_active=1',(uid,)).fetchone()
        if not active: c.execute("UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage='baby'",(uid,key))
        active_row=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND is_active=1 LIMIT 1',(uid,)).fetchone()
    if active_row: sync_active_to_player(uid,active_row)
    ensure_battle_dragon(uid)
    await edit_panel(q,f"🐣 تخم <b>{html.escape(d['name'])}</b> باز شد و بچه‌اژدها به مجموعه‌ات اضافه شد.",InlineKeyboardMarkup([[InlineKeyboardButton('🐉 دیدن اژدهایان',callback_data=user_cb(uid,'eggs'))],[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]]),parse_mode='HTML')

async def show_lab(q, uid):
    rows=collection_rows(uid)
    buttons=[[InlineKeyboardButton('⬆️ ارتقای اژدهای فعال',callback_data=user_cb(uid,'upgrade'))],
             [InlineKeyboardButton('🧬 ترکیب دو اژدها',callback_data=user_cb(uid,'fusion_start'))],
             [InlineKeyboardButton('🐉 انتخاب اژدهای فعال',callback_data=user_cb(uid,'eggs'))],
             [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]]
    await edit_panel_asset(q,'🧪 <b>آزمایشگاه قلمرو</b>\nارتقاهای هر اژدها جداگانه ذخیره می‌شود. برای تکامل ترکیبی، دو اژدهای موجود در مجموعه را انتخاب کن.',InlineKeyboardMarkup(buttons),'lab',parse_mode='HTML')

async def fusion_choose(q, uid, first=None):
    rows=collection_rows(uid)
    buttons=[]
    for r in rows:
        key=r['dragon_key']; stage=r['stage']; name=dragon_meta(key).get('name',key)
        if first and key==first[0] and stage==first[1]: continue
        action=f'fusion_second:{first[0]}:{first[1]}:{key}:{stage}' if first else f'fusion_first_{key}_{stage}'
        buttons.append([InlineKeyboardButton(f'🐉 {name} · {stage}',callback_data=user_cb(uid,action))])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'lab'))])
    await edit_panel(q,'🧬 اژدهای اول انتخاب شد؛ حالا اژدهای دوم را انتخاب کن.' if first else '🧬 اژدهای اول ترکیب را انتخاب کن:',InlineKeyboardMarkup(buttons))

async def complete_pending_fusion(bot, pending_id):
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        job=c.execute('SELECT * FROM pending_fusions WHERE id=? AND completed=0 AND finish_at<=?',(pending_id,int(time.time()))).fetchone()
        if not job: return False
        # Remember whether one of the ingredients was active before consuming them.
        ingredient_active=c.execute("SELECT 1 FROM dragon_owned WHERE user_id=? AND is_active=1 AND ((dragon_key=? AND stage=?) OR (dragon_key=? AND stage=?)) LIMIT 1",
                                    (job['user_id'],job['parent_a'],job['parent_a_stage'],job['parent_b'],job['parent_b_stage'])).fetchone()
        if job['parent_a'] and job['parent_a_stage']:
            c.execute('DELETE FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(job['user_id'],job['parent_a'],job['parent_a_stage']))
        if job['parent_b'] and job['parent_b_stage']:
            c.execute('DELETE FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(job['user_id'],job['parent_b'],job['parent_b_stage']))
        c.execute("INSERT OR REPLACE INTO dragon_owned(user_id,dragon_key,stage,level,xp,power,hp,max_hp,energy,is_active) VALUES(?,?, 'adult',1,0,?,?,?,2000,0)",(job['user_id'],job['dragon_key'],job['power'],job['hp'],job['hp']))
        active=c.execute('SELECT 1 FROM dragon_owned WHERE user_id=? AND is_active=1',(job['user_id'],)).fetchone()
        if not active or ingredient_active:
            c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?',(job['user_id'],))
            c.execute("UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage='adult'",(job['user_id'],job['dragon_key']))
        active_row=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND is_active=1 LIMIT 1',(job['user_id'],)).fetchone()
        c.execute('UPDATE pending_fusions SET completed=1 WHERE id=?',(pending_id,))
    if active_row: sync_active_to_player(job['user_id'],active_row)
    try: await bot.send_message(job['user_id'],f"✨ تکامل کامل شد! اژدهای <b>{html.escape(job['name'])}</b> به مجموعه‌ات اضافه شد.",parse_mode='HTML')
    except Exception as exc: log.warning('Fusion notification failed: %s',exc)
    return True

async def run_fusion(q, uid, first, second, bot):
    if first==second:
        await edit_panel(q,'برای ترکیب باید دو اژدهای متفاوت انتخاب کنی.',back_keyboard(uid)); return
    with db() as c:
        pending=c.execute('SELECT 1 FROM pending_fusions WHERE user_id=? AND completed=0 LIMIT 1',(uid,)).fetchone()
        if pending:
            await edit_panel(q,'⏳ یک فرایند تکامل در حال انجام داری؛ تا پایان آن نمی‌توانی ترکیب دیگری شروع کنی.',back_keyboard(uid))
            return
        recipe=c.execute('SELECT * FROM fusion_templates WHERE active=1 AND ((parent_a=? AND parent_b=?) OR (parent_a=? AND parent_b=?))',(first[0],second[0],second[0],first[0])).fetchone()
        a=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(uid,*first)).fetchone()
        b=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(uid,*second)).fetchone()
        pl=c.execute('SELECT coins FROM players WHERE user_id=?',(uid,)).fetchone()
        if not a or not b:
            await edit_panel(q,'یکی از اژدهاها دیگر در مجموعه‌ات نیست.',back_keyboard(uid)); return
        if not recipe:
            await edit_panel(q,'برای این ترکیب هنوز دستور تکامل توسط مالک ساخته نشده است.',back_keyboard(uid)); return
        cost=50000+max(0,int(a['power'])+int(b['power']))*10
        if not pl or int(pl['coins'])<cost:
            await edit_panel(q,f'🪙 برای این تکامل به {cost:,} سکه نیاز داری.',back_keyboard(uid)); return
        c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(cost,uid,cost))
    # Keep both dragons available throughout the 60-second fusion animation.
    finish_at=int(time.time())+60
    with db() as c:
        cur=c.execute('''INSERT INTO pending_fusions(
            user_id,dragon_key,name,power,hp,finish_at,completed,parent_a,parent_a_stage,parent_b,parent_b_stage
        ) VALUES(?,?,?,?,?,?,0,?,?,?,?)''',
        (uid,recipe['dragon_key'],recipe['name'],recipe['power'],recipe['hp'],finish_at,first[0],first[1],second[0],second[1]))
        pending_id=cur.lastrowid
    await edit_panel(q,'🧬 <b>فرایند تکامل آغاز شد!</b>\nدو اژدها وارد محفظه شدند.\n⏳ زمان: 60 ثانیه\n🪙 هزینه: '+f'{cost:,}',back_keyboard(uid),parse_mode='HTML')
    for elapsed in range(5,61,5):
        await asyncio.sleep(5)
        left=max(0,60-elapsed); filled=elapsed//5
        bar='🟩'*filled+'⬜'*(12-filled)
        try: await edit_panel(q,f'🧬 <b>در حال تکامل...</b>\n{bar} {elapsed*100//60}%\n⏳ {left} ثانیه باقی‌مانده',back_keyboard(uid),parse_mode='HTML')
        except Exception: pass
    await complete_pending_fusion(bot,pending_id)
    await edit_panel(q,f'✨ <b>تکامل کامل شد!</b>\nاژدهای <b>{html.escape(recipe["name"])}</b> به مجموعه‌ات اضافه شد.',InlineKeyboardMarkup([[InlineKeyboardButton('🐉 دیدن اژدهایان',callback_data=user_cb(uid,'eggs'))],[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]]),parse_mode='HTML')


async def show_my_bosses(q, uid):
    with db() as c:
        rows=c.execute('SELECT id,name,level,max_level,max_upgrade_cost,power,hp,max_hp,daily_uses,attack_phrase,guard_hp,guard_max FROM player_bosses WHERE owner_id=? AND active=1 ORDER BY id DESC LIMIT 1',(uid,)).fetchall()
        day=time.strftime('%Y-%m-%d',time.gmtime(time.time()+3.5*3600))
        used=0
        if rows:
            u=c.execute('SELECT uses FROM player_boss_usage WHERE boss_id=? AND user_id=? AND day=?',(rows[0]['id'],uid,day)).fetchone()
            used=int(u['uses']) if u else 0
    if not rows:
        await edit_panel(q,'🐦‍🔥 <b>باس من</b>\nهنوز باسی نداری؛ باس گروه را شکست بده.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]]),parse_mode='HTML')
        return
    r=rows[0]
    body=(f'🐦‍🔥 <b>{html.escape(r["name"])}</b>\n'
          f'⭐ سطح: <b>{r["level"]}/{r["max_level"]}</b>\n⚔️ قدرت: <b>{r["power"]:,}</b>\n💰 بودجه کل ارتقا: <b>{r["max_upgrade_cost"]:,}</b> سکه\n'
          f'❤️ جان: <b>{r["hp"]:,}/{r["max_hp"]:,}</b>\n'
          f'🛡 گارد: <b>{r["guard_hp"]:,}/{r["guard_max"]:,}</b>\n'
          f'🔁 استفاده امروز: <b>{used}/{r["daily_uses"]}</b>\n'
          f'⌨️ عبارت فعال‌سازی: <code>{html.escape(r["attack_phrase"])}</code>')
    kb=InlineKeyboardMarkup([
        [InlineKeyboardButton('⬆️ ارتقا',callback_data=user_cb(uid,f'my_boss_upgrade_{r["id"]}')),
         InlineKeyboardButton('🗑 حذف',callback_data=user_cb(uid,f'my_boss_delete_{r["id"]}'))],
        [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))]
    ])
    await edit_panel(q,body,kb,parse_mode='HTML')

async def show_my_boss_item(q, uid, boss_id):
    with db() as c:
        r=c.execute('SELECT * FROM player_bosses WHERE id=? AND owner_id=? AND active=1',(boss_id,uid)).fetchone()
    if not r:
        await edit_panel(q,'این باس در مجموعه‌ات پیدا نشد.',back_keyboard(uid)); return
    body=(f'🐦‍🔥 <b>{html.escape(r["name"])}</b>\n'
          f'⭐ سطح: <b>{r["level"]}/{r["max_level"]}</b>\n⚔️ قدرت: <b>{r["power"]:,}</b>\n💰 بودجه کل ارتقا: <b>{r["max_upgrade_cost"]:,}</b> سکه\n'
          f'❤️ جان: <b>{r["hp"]:,}/{r["max_hp"]:,}</b>\n'
          f'🛡 گارد: <b>{r["guard_hp"]:,}/{r["guard_max"]:,}</b>\n'
          f'🔁 استفاده روزانه: <b>{r["daily_uses"]}</b>\n'
          f'⌨️ عبارت فعال‌سازی: <code>{html.escape(r["attack_phrase"])}</code>\n'
          f'برای استفاده، روی پیام هدف ریپلای کن و عبارت بالا را بفرست.')
    kb=InlineKeyboardMarkup([
        [InlineKeyboardButton('⬆️ ارتقای باس',callback_data=user_cb(uid,f'my_boss_upgrade_{boss_id}'))],
        [InlineKeyboardButton('✏️ تغییر عبارت حمله',callback_data=user_cb(uid,f'my_boss_phrase_{boss_id}'))],
        [InlineKeyboardButton('🗑 حذف باس',callback_data=user_cb(uid,f'my_boss_delete_{boss_id}'))],
        [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'my_bosses'))]
    ])
    await edit_panel(q,body,kb,parse_mode='HTML')

async def owned_boss_attack(update, context, boss_row):
    msg=update.effective_message; user=update.effective_user; target=msg.reply_to_message
    if not target:
        await msg.reply_text('برای استفاده از باس، روی پیام بازیکن یا باس گروه ریپلای کن.'); return True
    p=player_for(user); now=int(time.time())
    with db() as c: ice_state=c.execute('SELECT frozen_until,ice_debuff_until,cooldown_bonus FROM pvp_status WHERE user_id=?',(user.id,)).fetchone()
    if ice_state and int(ice_state['frozen_until'])>now:
        await msg.reply_text('<b>'+ice_block_message()+'</b>',parse_mode='HTML'); return True
    if int(p.get('dead_until',0) or 0)>now:
        await msg.reply_text(f'☠️ فعلاً در دوره بازیابی هستی؛ {int(p["dead_until"])-now} ثانیه تا بازگشت مانده است.'); return True
    cooldown=min(30,10+int(p.get('pvp_score',0))//5)
    if ice_state and int(ice_state['ice_debuff_until'])>now: cooldown+=max(0,int(ice_state['cooldown_bonus'] or 5))
    if now-int(p.get('last_attack',0) or 0)<cooldown:
        await msg.reply_text(f'⏳ فعلاً صبر کن؛ {cooldown-(now-int(p.get("last_attack",0) or 0))} ثانیه دیگر می‌توانی دوباره حمله کنی.'); return True
    day=time.strftime('%Y-%m-%d',time.gmtime(now+3.5*3600))
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        fresh=c.execute('SELECT * FROM player_bosses WHERE id=? AND owner_id=? AND active=1',(boss_row['id'],user.id)).fetchone()
        if not fresh:
            await msg.reply_text('این باس دیگر در دسترس نیست.'); return True
        used=c.execute('SELECT uses FROM player_boss_usage WHERE boss_id=? AND user_id=? AND day=?',(fresh['id'],user.id,day)).fetchone()
        count=int(used['uses']) if used else 0
        limit=max(1,int(fresh['daily_uses'] or 1))
        if count>=limit:
            await msg.reply_text(f'⛔ استفاده امروز از این باس تمام شده است ({count}/{limit}).'); return True
        # The usage is consumed only after a valid target is identified.
        linked=c.execute('SELECT event_id FROM boss_messages WHERE chat_id=? AND message_id=?',(update.effective_chat.id,target.message_id)).fetchone()
        if linked:
            ev=c.execute('SELECT * FROM boss_events WHERE id=? AND active=1',(linked['event_id'],)).fetchone()
            if not ev:
                await msg.reply_text('این باس گروه دیگر در دسترس نیست.'); return True
            if int(ev['expires_at'] or 0) and int(ev['expires_at'])<=now:
                await msg.reply_text('⏳ این باس دیگه فعال نیست؛ باید دوباره ظاهر شود.'); return True
            damage=random.randint(max(1,int(fresh['power']*.75)),max(1,int(fresh['power']*1.25)))
            guard=min(int(ev['guard_hp'] or 0),damage); dealt=max(0,damage-guard)
            hp=max(0,int(ev['hp'])-dealt); defeated=hp<=0
            c.execute('UPDATE boss_events SET hp=?,guard_hp=MAX(0,guard_hp-?),active=? WHERE id=?',(hp,guard,0 if defeated else 1,ev['id']))
            c.execute('INSERT INTO boss_hits(event_id,user_id,username,dragon_name,damage) VALUES(?,?,?,?,?) ON CONFLICT(event_id,user_id) DO UPDATE SET damage=damage+excluded.damage',
                      (ev['id'],user.id,user.username or user.full_name,fresh['name'],dealt+guard))
            c.execute('INSERT INTO player_boss_usage(boss_id,user_id,day,uses) VALUES(?,?,?,1) ON CONFLICT(boss_id,user_id,day) DO UPDATE SET uses=uses+1',(fresh['id'],user.id,day))
            c.execute('UPDATE players SET last_attack=? WHERE user_id=?',(now,user.id))
            event_id=ev['id']; event_defeated=defeated; event_hp=hp; event_max=int(ev['max_hp']); target_user=None
        elif target.from_user and not target.from_user.is_bot and target.from_user.id!=user.id:
            target_user=target.from_user
            # Match normal PvP rules: a peace pact cannot be bypassed with a player-owned boss.
            peace=c.execute('''SELECT * FROM peaces WHERE ((user_a=? AND user_b=?) OR (user_a=? AND user_b=?))
                               AND active=1 AND expires_at>? ORDER BY id DESC LIMIT 1''',
                            (user.id,target_user.id,target_user.id,user.id,now)).fetchone()
            if peace:
                penalty=max(0,int(peace['penalty'] or 0))
                attacker_balance=c.execute('SELECT coins FROM players WHERE user_id=?',(user.id,)).fetchone()
                if not attacker_balance or int(attacker_balance['coins'] or 0)<penalty:
                    await msg.reply_text(f'پیمان صلح فعال است؛ برای شکستن آن {penalty:,} سکه جریمه لازم داری.')
                    return True
                c.execute('UPDATE players SET coins=coins-? WHERE user_id=?',(penalty,user.id))
                c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(penalty,target_user.id))
                c.execute('UPDATE peaces SET active=0 WHERE id=?',(peace['id'],))
                cooldown_until=now+3600
                c.execute('INSERT INTO peace_cooldown(user_id,until_at) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET until_at=excluded.until_at',(user.id,cooldown_until))
                c.execute('INSERT INTO peace_cooldown(user_id,until_at) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET until_at=excluded.until_at',(target_user.id,cooldown_until))
            victim=c.execute('SELECT hp,max_hp,dead_until,has_dragon FROM players WHERE user_id=?',(target_user.id,)).fetchone()
            if not victim or not victim['has_dragon']:
                await msg.reply_text('این بازیکن هنوز وارد بازی نشده یا اژدهای فعالی ندارد.'); return True
            if int(victim['dead_until'] or 0)>now:
                await msg.reply_text('این بازیکن فعلاً در دوره بازیابی است.'); return True
            damage=random.randint(max(1,int(fresh['power']*.75)),max(1,int(fresh['power']*1.25)))
            new_hp=max(0,int(victim['hp'])-damage)
            c.execute('UPDATE players SET hp=?,dead_until=? WHERE user_id=?',(new_hp,now+PVP_RESPAWN_SECONDS if new_hp==0 else 0,target_user.id))
            # Keep the active collection copy in sync so switching dragons cannot restore stale HP.
            c.execute("UPDATE dragon_owned SET hp=? WHERE user_id=? AND is_active=1 AND stage IN ('baby','adult')",(new_hp,target_user.id))
            c.execute('INSERT INTO player_boss_usage(boss_id,user_id,day,uses) VALUES(?,?,?,1) ON CONFLICT(boss_id,user_id,day) DO UPDATE SET uses=uses+1',(fresh['id'],user.id,day))
            c.execute('UPDATE players SET last_attack=? WHERE user_id=?',(now,user.id))
            event_id=None; event_defeated=False; event_hp=0; event_max=0
        else:
            await msg.reply_text('هدف معتبر نیست؛ روی پیام بازیکن یا باس فعال گروه ریپلای کن.'); return True
    if event_id is not None:
        await sync_boss_messages(context.bot,event_id,event_defeated,{'user_id':user.id,'username':user.username or user.full_name,'dragon_name':fresh['name']})
        if event_defeated:
            with db() as c:
                evrow=c.execute('SELECT * FROM boss_events WHERE id=?',(event_id,)).fetchone()
                if evrow:
                    owned_code=c.execute('SELECT 1 FROM player_bosses WHERE owner_id=? AND boss_code=? COLLATE NOCASE',(user.id,evrow['boss_code'])).fetchone()
                    if owned_code:
                        bonus=max(500,int(evrow['reward_coins'] or 5000)//10)
                        c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(bonus,user.id))
                    else:
                        c.execute('''INSERT INTO player_bosses(owner_id,name,power,hp,max_hp,guard_hp,guard_max,daily_uses,attack_phrase,level,dialogues,active,created_at,boss_code)
                                     VALUES(?,?,?,?,?,?,?,?,?,?,?,1,?,?)''',
                                  (user.id,evrow['name'],evrow['power'],evrow['max_hp'],evrow['max_hp'],evrow['guard_max'],evrow['guard_max'],
                                   evrow['daily_uses'],evrow['attack_phrase'],evrow['level'],evrow['dialogues'],now,evrow['boss_code']))
        if event_defeated:
            await award_levels_with_title_notice(context.bot,user.id,3,update.effective_chat.id,msg.message_id)
            duplicate_note=(f'\n🎁 این باس رو از قبل داشتی؛ {bonus:,} سکه گرفتی.' if 'bonus' in locals() else '')
            await msg.reply_text(f'🐦‍🔥 باس <b>{html.escape(fresh["name"])}</b> ضربه‌ای سنگین وارد کرد و باس گروه شکست خورد!\n💥 آسیب: <b>{damage:,}</b>{duplicate_note}',parse_mode='HTML')
        else:
            await msg.reply_text(f'🐦‍🔥 <b>{html.escape(fresh["name"])}</b> به باس گروه حمله کرد!\n💥 آسیب: <b>{damage:,}</b> | 🛡 جذب گارد: {guard:,}\n❤️ جان باس: {event_hp:,}/{event_max:,}',parse_mode='HTML')
    else:
        if new_hp==0:
            await award_levels_with_title_notice(context.bot,user.id,1,update.effective_chat.id,msg.message_id)
        await msg.reply_text(f'🐦‍🔥 <b>{html.escape(fresh["name"])}</b> به {html.escape(target_user.full_name)} حمله کرد!\n💥 آسیب: <b>{damage:,}</b>\n❤️ جان باقی‌مانده: <b>{new_hp:,}/{int(victim["max_hp"]):,}</b>'+('\n☠️ هدف برای 5 دقیقه از نبرد خارج شد.' if new_hp==0 else ''),parse_mode='HTML')
    return True

def all_dragon_choices(include_inactive=True):
    choices={k:dragon_meta(k) for k in DRAGONS}
    with db() as c:
        custom_sql='SELECT dragon_key,name,power,hp,rarity,active FROM custom_dragons' + ('' if include_inactive else ' WHERE active=1')
        for r in c.execute(custom_sql).fetchall():
            choices[r['dragon_key']]={'name':r['name'],'power':r['power'],'hp':r['hp'],'rarity':r['rarity'],'active':r['active']}
        fusion_sql='SELECT dragon_key,name,power,hp FROM fusion_templates' + ('' if include_inactive else ' WHERE active=1')
        for r in c.execute(fusion_sql).fetchall():
            choices[r['dragon_key']]={'name':r['name'],'power':r['power'],'hp':r['hp'],'rarity':'Fusion'}
        # For owner management, keep orphaned owned species addressable; game menus can hide inactive ones.
        if include_inactive:
            for r in c.execute("SELECT DISTINCT dragon_key FROM dragon_owned UNION SELECT DISTINCT dragon_key FROM user_eggs").fetchall():
                key=str(r['dragon_key'] or '')
                if key and key not in choices:
                    choices[key]=dragon_meta(key)
    return choices

def owner_fusion_token(uid, action):
    token=hashlib.sha256(f'owner|{uid}|{action}'.encode()).hexdigest()[:16]
    with db() as c:
        c.execute('INSERT INTO callback_tokens(token,user_id,action,created_at) VALUES(?,?,?,?) ON CONFLICT(token) DO UPDATE SET user_id=excluded.user_id,action=excluded.action,created_at=excluded.created_at',
                  (token,int(uid),str(action),int(time.time())))
    return f'owner_fusion_token_{token}'

async def owner_fusion_start(q, uid):
    choices=all_dragon_choices()
    buttons=[[InlineKeyboardButton(str(d['name'])[:60],callback_data=owner_fusion_token(uid,f'owner_fusion_a_{key}'))] for key,d in choices.items()]
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
    await edit_panel(q,'🧬 ساخت دستور تکامل: اژدهای اول را انتخاب کن.',InlineKeyboardMarkup(buttons))


async def owner_buttons_view(q):
    with db() as c:
        settings={r['key']:r['value'] for r in c.execute("SELECT key,value FROM settings WHERE key LIKE 'button_label_%' OR key LIKE 'button_hidden_%'").fetchall()}
    buttons=[]
    for group in MAIN_BUTTONS:
        for action,default_label in group:
            label=settings.get('button_label_'+action) or default_label
            hidden=settings.get('button_hidden_'+action,'0')=='1'
            buttons.append([InlineKeyboardButton(('⚫ ' if hidden else '🟢 ')+label[:45],callback_data=f'owner_button_{action}')])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
    await edit_panel(q,'🔘 مدیریت دکمه‌های پنل بازیکن\nروی هر دکمه بزن تا نام یا وضعیت نمایش آن را تغییر بدهی.',InlineKeyboardMarkup(buttons))

async def owner_begin_panel_asset(q, uid):
    names={'home':'پنل اصلی','explore':'کاوش','lab':'آزمایشگاه','shop':'بازارچه','bag':'تجهیزگاه','eggs':'تخم‌ها و اژدهایان','profile':'پروفایل اژدها','ring':'رینگ اژدها','bank':'صندوقچه','rest':'استراحتگاه','art_market':'بازار آرت','weapon_wood_bow':'تیرکمان چوبی','weapon_ice_bow':'تیرکمان یخی','weapon_fire_bow':'تیرکمان آتشی','weapon_viking_axe':'تبر وایکینگی','weapon_axe_shield':'تبر + سپر','weapon_iron_sword':'شمشیر آهنی','weapon_sword_shield':'شمشیر + سپر','weapon_black_magic':'جادوی سیاه'}
    buttons=[[InlineKeyboardButton('🖼 '+label,callback_data=f'owner_panel_asset_{key}')] for key,label in names.items()]
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
    await edit_panel(q,'بخش موردنظر را انتخاب کن؛ بعد عکس بفرست. برای حذف عکس، عبارت «حذف» را بفرست.',InlineKeyboardMarkup(buttons))


async def owner_schedules(q):
    with db() as c: rows=c.execute("SELECT * FROM scheduled_content WHERE kind='boss'").fetchall()
    vals={r['kind']:r for r in rows}
    body='⏰ زمان‌بندی خودکار\n'
    for k,label in [('boss','باس')]:
        r=vals.get(k); body+=f"\n{label}: {'فعال' if r and r['enabled'] else 'خاموش'} | فاصله: {r['interval_hours'] if r else 24} ساعت"
    kb=InlineKeyboardMarkup([[InlineKeyboardButton('🐦‍🔥 تنظیم باس',callback_data='owner_schedule_boss')],[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]])
    await edit_panel(q,body,kb)

def gift_dragon_keyboard(uid, back='owner_home'):
    with db() as c:
        rows=c.execute("SELECT dragon_key,name,rarity FROM custom_dragons WHERE exclusive=1 AND active=1 ORDER BY name COLLATE NOCASE").fetchall()
    buttons=[]
    for row in rows:
        label=f"🐉 {row['name']} · {row['rarity']}"[:60]
        buttons.append([InlineKeyboardButton(label,callback_data=owner_fusion_token(uid,f"owner_gift_pick_{row['dragon_key']}"))])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=back)])
    return InlineKeyboardMarkup(buttons), len(rows)


def gift_codes_keyboard(uid, expired_only=False):
    with db() as c:
        rows=c.execute('SELECT code,max_uses,used,reward_type,reward_key,is_active,expired_at FROM gift_codes ORDER BY created_at DESC LIMIT 80').fetchall()
    buttons=[]
    for r in rows:
        is_expired=bool(r['expired_at']) or int(r['used'] or 0)>=int(r['max_uses'] or 1)
        if expired_only and not is_expired: continue
        status='منقضی' if is_expired else ('فعال' if int(r['is_active'] or 0) else 'غیرفعال')
        label=f"{r['code']} · {status} · {r['used']}/{r['max_uses']}"[:60]
        buttons.append([InlineKeyboardButton(label,callback_data=owner_fusion_token(uid,f"owner_gift_manage_code_{r['code']}"))])
    buttons.append([InlineKeyboardButton('📜 فقط کدهای منقضی',callback_data='owner_gift_expired')])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
    return InlineKeyboardMarkup(buttons), len(buttons)-2


async def show_gift_code_detail(q, code):
    with db() as c:
        r=c.execute('SELECT * FROM gift_codes WHERE code=?',(code,)).fetchone()
        claims=c.execute('SELECT COUNT(*) AS n FROM gift_code_claims WHERE code=?',(code,)).fetchone()['n']
    if not r:
        await edit_panel(q,'این کد پیدا نشد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ کدها',callback_data='owner_gift_manage')]])); return
    expired=bool(r['expired_at']) or int(r['used'] or 0)>=int(r['max_uses'] or 1)
    status='منقضی' if expired else ('فعال' if int(r['is_active'] or 0) else 'غیرفعال')
    reward=f"{r['reward_type']}:{r['reward_key']}" if r['reward_type']=='dragon' else f"{r['reward_type']}"
    body=(f"🎁 <b>مدیریت کد</b>\nکد: <code>{html.escape(code)}</code>\nوضعیت: {status}\n"
          f"مصرف: {r['used']}/{r['max_uses']}\nجایزه: {html.escape(reward)}\nدارندگان ثبت‌شده: {claims}\n\n"
          'انقضا/غیرفعال‌سازی فقط دریافت‌های بعدی را متوقف می‌کند و اژدهای دارندگان قبلی باقی می‌ماند.')
    buttons=[]
    if not expired:
        buttons.append([InlineKeyboardButton('⏸ غیرفعال‌سازی' if int(r['is_active'] or 0) else '▶️ فعال‌سازی',callback_data=owner_fusion_token(q.from_user.id,f"owner_gift_toggle_{code}")),
                        InlineKeyboardButton('⌛ منقضی‌کردن',callback_data=owner_fusion_token(q.from_user.id,f"owner_gift_expire_{code}"))])
    buttons.append([InlineKeyboardButton('✏️ تغییر متن کد',callback_data=owner_fusion_token(q.from_user.id,f"owner_gift_rename_{code}"))])
    if r['reward_type']=='dragon':
        buttons.append([InlineKeyboardButton('🖼 تغییر عکس اژدها',callback_data=owner_fusion_token(q.from_user.id,f"owner_gift_photo_{code}")),
                        InlineKeyboardButton('🐉 تغییر اژدهای متصل',callback_data=owner_fusion_token(q.from_user.id,f"owner_gift_rebind_{code}"))])
    buttons.append([InlineKeyboardButton('🗑 حذف کد و جایزه‌های همین کد',callback_data=owner_fusion_token(q.from_user.id,f"owner_gift_delete_{code}"))])
    buttons.append([InlineKeyboardButton('⬅️ همه کدها',callback_data='owner_gift_manage')])
    await edit_panel(q,body,InlineKeyboardMarkup(buttons),parse_mode='HTML')


_ANSWERED_CALLBACK_IDS=set()
_ANSWERED_CALLBACK_ORDER=[]
async def safe_callback_answer(q,*args,**kwargs):
    """Answer each Telegram callback at most once; duplicate answer attempts caused panel errors before."""
    qid=getattr(q,'id',None)
    if qid is not None and qid in _ANSWERED_CALLBACK_IDS: return
    await q.answer(*args,**kwargs)
    if qid is not None:
        _ANSWERED_CALLBACK_IDS.add(qid); _ANSWERED_CALLBACK_ORDER.append(qid)
        if len(_ANSWERED_CALLBACK_ORDER)>2000:
            expired=_ANSWERED_CALLBACK_ORDER.pop(0); _ANSWERED_CALLBACK_IDS.discard(expired)

async def callback_impl_refresh_bag(q,uid):
    with db() as c:
        rows=c.execute('SELECT item,amount FROM inventory WHERE user_id=? AND amount>0 ORDER BY item',(uid,)).fetchall()
        eq=c.execute("SELECT e.item,COALESCE(l.level,e.level,1) AS level FROM player_equipment e LEFT JOIN player_weapon_levels l ON l.user_id=e.user_id AND l.item=e.item WHERE e.user_id=? AND e.slot='weapon'",(uid,)).fetchone()
    lines=[]; buttons=[]
    for r in rows:
        base=WEAPON_CATALOG.get(r['item']); meta=weapon_meta(r['item']) if base and base.get('slot')=='weapon' else base
        label=(meta['name'] if meta else {'potion':'معجون هیل کوچک','energy':'شارژ انرژی'}.get(r['item'],r['item']))
        line=f'<b>{html.escape(label)}</b> ×<b>{int(r["amount"])}</b>'
        if meta and meta.get('slot')=='weapon':
            with db() as c: _lv=c.execute('SELECT level FROM player_weapon_levels WHERE user_id=? AND item=?',(uid,r['item'])).fetchone()
            _level=max(1,int(_lv['level']) if _lv else 1)
            _mx=int(meta.get('max_level',15))
            line+=f' · لول <b>{_level}/{_mx}{" (Max)" if _level>=_mx else ""}</b>'
        lines.append(line)
        if meta and meta.get('slot')=='weapon':
            active=bool(eq and eq['item']==r['item'])
            buttons.append([InlineKeyboardButton('ℹ️ '+label,callback_data=user_cb(uid,'weapon_info_'+r['item']))])
            buttons.append([InlineKeyboardButton(('✅ ' if active else '⚔️ ')+label+(' · برداشتن' if active else ' · تجهیز'),callback_data=user_cb(uid,('unequip_weapon' if active else 'equip_'+r['item'])))])
        elif meta and meta.get('slot')=='consumable':
            buttons.append([InlineKeyboardButton('🧪 استفاده از '+label,callback_data=user_cb(uid,'use_'+r['item']))])
    active_name=(weapon_meta(eq['item']) or {}).get('name',eq['item']) if eq else 'هیچ‌کدام'
    body='📯 <b>تجهیزگاه</b>\n'+('\n'.join(lines) if lines else 'فعلا خالیه.')+f'\n\n⚔️ سلاح فعال: <b>{html.escape(active_name)}</b>'
    if eq and eq['item'] in WEAPON_CATALOG and WEAPON_CATALOG[eq['item']].get('slot')=='weapon':
        meta=weapon_meta(eq['item']); mx=int(meta.get('max_level',15)); label=meta['name']
        body+=f'\nسطح {label}: <b>{int(eq["level"])}/{mx}{" (Max)" if int(eq["level"])>=mx else ""}</b>'
        if int(eq['level'])<mx: buttons.append([InlineKeyboardButton('⬆️ ارتقای '+label,callback_data=user_cb(uid,'upgrade_weapon_'+eq['item']))])
    buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))])
    await edit_panel(q,body,InlineKeyboardMarkup(buttons),parse_mode='HTML')

async def callback_impl(update,context):
    q=update.callback_query; data=q.data; user=q.from_user
    if data.startswith('t:'):
        try:
            _,uid_s,token=data.split(':',2); uid=int(uid_s)
        except Exception:
            await safe_callback_answer(q,'دکمه نامعتبر است.',show_alert=False); return
        if uid!=user.id:
            await safe_callback_answer(q,'⛔ این دکمه برای شما نیست.',show_alert=False); return
        with db() as c: tok=c.execute('SELECT action FROM callback_tokens WHERE token=? AND user_id=?',(token,uid)).fetchone()
        if not tok:
            await safe_callback_answer(q,'این دکمه منقضی شده؛ پنل را دوباره باز کن.',show_alert=False); return
        data=f'u:{uid}:{tok["action"]}'
    elif data.startswith('owner_fusion_token_'):
        token=data[len('owner_fusion_token_'):]
        with db() as c: tok=c.execute('SELECT action FROM callback_tokens WHERE token=? AND user_id=?',(token,user.id)).fetchone()
        if not tok or not is_owner(user) or q.message.chat.type!='private':
            await safe_callback_answer(q,'دکمه مالک معتبر نیست.',show_alert=False); return
        data=tok['action']
    # Owner controls are private-only and inaccessible to every other account.
    if data.startswith('owner_'):
        if not is_owner(user) or q.message.chat.type!='private':
            await safe_callback_answer(q,'⛔ این پنل برای شما نیست.',show_alert=False); return
        if not owner_can_action(user.id,data):
            await safe_callback_answer(q,'⛔ این مجوز برای حساب شما فعال نیست.',show_alert=True); return
        if is_main_owner(user.id):
            detail=f'callback={data}'
            with db() as c:
                c.execute('INSERT INTO owner_audit(owner_id,action,details,created_at) VALUES(?,?,?,?)',(user.id,'button_click',detail,int(time.time())))
                live=c.execute("SELECT value FROM settings WHERE key='owner_live_reports'").fetchone()
            if live and str(live['value'])=='1':
                try: await context.bot.send_message(chat_id=int(OWNER_ID),text=f'🧾 اقدام مالک اصلی: {data}')
                except Exception: pass
        if data=='owner_home':
            clear_owner_state(user.id)
            await edit_panel(q,'🛠 پنل مالک DRAGON REALM V5',owner_keyboard(user.id))
        elif data=='owner_explore_text':
            if not is_main_owner(user.id): return
            set_owner_state(user.id,'explore_text',reset=True)
            await q.message.reply_text('متن جدید کاوش را بفرست. برای حفظ قالب HTML می‌توانی از تگ‌های <b> و <i> استفاده کنی.')
        elif data=='owner_clan_cost':
            if not is_main_owner(user.id): return
            set_owner_state(user.id,'clan_cost',reset=True)
            current=get_setting('clan_creation_cost')
            await q.message.reply_text(f'هزینه فعلی ساخت قبیله: {int(current) if current is not None else 5000} سکه. مقدار جدید را بفرست؛ برای رایگان بودن 0 بفرست.')
        elif data=='owner_pvp_reward_cfg':
            if not is_main_owner(user.id): return
            clear_owner_state(user.id)
            reward_min,reward_max=pvp_hit_reward_bounds()
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton('✏️ تغییر حداقل',callback_data='owner_pvp_reward_min'),InlineKeyboardButton('✏️ تغییر حداکثر',callback_data='owner_pvp_reward_max')],
                [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]
            ])
            await edit_panel(q,f'⚔️ <b>پاداش ضربه به بازیکن</b>\n\nبرای هر ضربه‌ای که حریف را نکشد، یک مقدار شانسی بین <b>{reward_min:,}</b> تا <b>{reward_max:,}</b> سکه پرداخت می‌شود.\n\nدر صورت جاخالی حریف، پاداش سکه‌ای داده نمی‌شود.',kb,parse_mode='HTML')
        elif data in ('owner_pvp_reward_min','owner_pvp_reward_max'):
            if not is_main_owner(user.id): return
            flow='pvp_reward_min' if data.endswith('_min') else 'pvp_reward_max'
            set_owner_state(user.id,flow,reset=True)
            bounds=pvp_hit_reward_bounds()
            current=bounds[0 if flow=='pvp_reward_min' else 1]
            label='حداقل' if flow=='pvp_reward_min' else 'حداکثر'
            await q.message.reply_text(f'مقدار {label} پاداش هر ضربه را بفرست. مقدار فعلی: {current:,} سکه. عدد باید بین 0 تا 1,000,000 باشد.')
        elif data=='owner_backup_send':
            if not is_main_owner(user.id): return
            await create_and_send_backup(context.bot,user.id,q.message.chat_id)
        elif data=='owner_backup_import':
            if not is_main_owner(user.id): return
            set_owner_state(user.id,'backup_import_wait',reset=True)
            await q.message.reply_text('📥 فایل بکاپ (.zip یا .sqlite/.db) را همین‌جا بفرست. قبل از جایگزینی، از دیتابیس فعلی هم نسخه پشتیبان اضطراری ساخته می‌شود.')
        elif data=='owner_bot_toggle':
            if not is_main_owner(user.id): return
            new_value='0' if get_setting('maintenance_mode')=='1' else '1'
            with db() as c: c.execute("INSERT INTO settings(key,value) VALUES('maintenance_mode',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(new_value,))
            status='خاموش' if new_value=='1' else 'روشن'
            await edit_panel(q,f'ربات برای کاربران عادی {status} شد. مالک اصلی همچنان می‌تواند پنل را مدیریت و بکاپ را وارد کند.',owner_keyboard(user.id))
        elif data=='owner_admins':
            if not is_main_owner(user.id): return
            ids=sorted(get_owner_ids()-{int(OWNER_ID)})
            buttons=[[InlineKeyboardButton(f'👤 {uid} · مدیریت مجوزها',callback_data=f'owner_manage_{uid}')] for uid in ids]
            buttons.append([InlineKeyboardButton('➕ افزودن مالک با آیدی یا یوزرنیم',callback_data='owner_add_admin_prompt')])
            buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
            await edit_panel(q,'👑 مدیریت مالکان فرعی\nبرای هر مالک می‌توانی مجوزها را جداگانه روشن/خاموش کنی. مالک فرعی اجازه دیدن این فهرست یا حذف مالکان را ندارد.',InlineKeyboardMarkup(buttons))
        elif data=='owner_add_admin_prompt':
            if not is_main_owner(user.id): return
            set_owner_state(user.id,'owner_add_admin',reset=True)
            await edit_panel(q,'شناسه عددی یا @یوزرنیم بازیکن را بفرست. کاربر باید قبلاً ربات را استارت کرده باشد تا یوزرنیمش قابل شناسایی باشد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_admins')]]))
        elif data.startswith('owner_manage_'):
            if not is_main_owner(user.id): return
            target=int(data.rsplit('_',1)[1]); perms=get_owner_permissions(target)
            buttons=[]
            for key,label in OWNER_PERMISSION_LABELS.items():
                mark='✅' if key in perms or 'all' in perms else '⬜'
                buttons.append([InlineKeyboardButton(f'{mark} {label}',callback_data=f'owner_perm_{target}_{key}')])
            buttons.append([InlineKeyboardButton('🗑 حذف مالک فرعی',callback_data=f'owner_remove_admin_{target}')])
            buttons.append([InlineKeyboardButton('⬅️ فهرست مالکان',callback_data='owner_admins')])
            await edit_panel(q,f'🔐 مجوزهای مالک {target}\nبرای تغییر هر مجوز روی آن بزن:',InlineKeyboardMarkup(buttons))
        elif data.startswith('owner_perm_'):
            if not is_main_owner(user.id): return
            parts=data.split('_'); target=int(parts[2]); key='_'.join(parts[3:])
            if key not in OWNER_PERMISSION_LABELS: return
            raw=get_setting('owner_permissions')
            try: perms_map=json.loads(raw or '{}')
            except Exception: perms_map={}
            current=set(perms_map.get(str(target),[]))
            if key in current: current.remove(key)
            else: current.add(key)
            perms_map[str(target)]=sorted(current)
            with db() as c: c.execute("INSERT INTO settings(key,value) VALUES('owner_permissions',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(perms_map,ensure_ascii=False),))
            await edit_panel(q,f'مجوز «{OWNER_PERMISSION_LABELS[key]}» برای {target} به‌روزرسانی شد.',InlineKeyboardMarkup([[InlineKeyboardButton('🔐 ادامه مدیریت مجوزها',callback_data=f'owner_manage_{target}')],[InlineKeyboardButton('⬅️ فهرست مالکان',callback_data='owner_admins')]]))
        elif data.startswith('owner_remove_admin_'):
            if not is_main_owner(user.id): return
            target=int(data.rsplit('_',1)[1])
            if target==int(OWNER_ID): return
            ids=get_owner_ids(); ids.discard(target)
            try: pm=json.loads(get_setting('owner_permissions') or '{}')
            except Exception: pm={}
            try: revoked=set(int(x) for x in json.loads(get_setting('owner_revoked_ids') or '[]'))
            except Exception: revoked=set()
            revoked.add(target); pm.pop(str(target),None)
            with db() as c:
                c.execute("INSERT INTO settings(key,value) VALUES('owner_ids',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(sorted(ids)),))
                c.execute("INSERT INTO settings(key,value) VALUES('owner_revoked_ids',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(sorted(revoked)),))
                c.execute("INSERT INTO settings(key,value) VALUES('owner_permissions',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(json.dumps(pm),))
            await edit_panel(q,f'مالک {target} حذف شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ فهرست مالکان',callback_data='owner_admins')]]))
        elif data=='owner_players':
            with db() as c:
                rows=c.execute('SELECT user_id,username,display_name,level,has_dragon FROM players ORDER BY rowid DESC LIMIT 80').fetchall()
            buttons=[]
            for r in rows:
                label=r['display_name'] or (('@'+r['username'].lstrip('@')) if r['username'] else str(r['user_id']))
                buttons.append([InlineKeyboardButton(f'{label[:28]} · Lv{int(r["level"] or 1)} · {r["user_id"]}',callback_data=f'owner_player_{r["user_id"]}')])
            buttons.append([InlineKeyboardButton('🔎 جستجوی بازیکن با آیدی/یوزرنیم',callback_data='owner_player_search')])
            buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
            await edit_panel(q,f'👥 بازیکنان ثبت‌شده (نمایش 80 نفر آخر): {len(rows)}\nبرای بقیه از جستجو استفاده کن.',InlineKeyboardMarkup(buttons))
        elif data=='owner_player_search':
            set_owner_state(user.id,'owner_player_search',reset=True)
            await q.message.reply_text('آیدی عددی یا یوزرنیم بازیکن را بفرست.')
        elif data.startswith('owner_player_remove_dragon_'):
            rest=data[len('owner_player_remove_dragon_'):]
            try: uid_s,key=rest.split('_',1); target_uid=int(uid_s)
            except Exception: await safe_callback_answer(q,'شناسه نامعتبر است.',show_alert=True); return
            with db() as c:
                c.execute('DELETE FROM dragon_owned WHERE user_id=? AND dragon_key=?',(target_uid,key))
                c.execute('DELETE FROM user_eggs WHERE user_id=? AND dragon_key=?',(target_uid,key))
                active=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND is_active=1 LIMIT 1',(target_uid,)).fetchone()
                if not active:
                    active=c.execute("SELECT * FROM dragon_owned WHERE user_id=? AND stage IN ('baby','adult') ORDER BY is_active DESC,level DESC,rowid DESC LIMIT 1",(target_uid,)).fetchone()
                    if active:
                        c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?',(target_uid,))
                        c.execute('UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?',(target_uid,active['dragon_key'],active['stage']))
                    else:
                        c.execute("UPDATE players SET has_dragon=0,dragon_key='',dragon_name='',dragon_stage='',power=0,hp=0,max_hp=0 WHERE user_id=?",(target_uid,))
            if active: sync_active_to_player(target_uid,active)
            create_local_backup(force=True)
            await edit_panel(q,'✅ اژدها از کالکشن این بازیکن حذف شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازیکن',callback_data=f'owner_player_{target_uid}')]]))
        elif data.startswith('owner_player_edit_dragon_'):
            rest=data[len('owner_player_edit_dragon_'):]
            try: uid_s,key=rest.split('_',1); target_uid=int(uid_s)
            except Exception: await safe_callback_answer(q,'شناسه نامعتبر است.',show_alert=True); return
            set_owner_state(user.id,'owner_player_dragon_edit',player_target_uid=target_uid,player_dragon_key=key,reset=True)
            await q.message.reply_text('سه عدد را در یک خط بفرست: قدرت جان سطح\nمثال: 500 3000 12')
        elif data.startswith('owner_player_ban_'):
            target_uid=int(data.rsplit('_',1)[1])
            set_owner_state(user.id,'owner_ban_reason',ban_target_uid=target_uid,reset=True)
            await q.message.reply_text(f'دلیل بن کردن {target_uid} را بفرست (برای بدون دلیل «ندارد»).')
        elif data.startswith('owner_player_unban_'):
            target_uid=int(data.rsplit('_',1)[1])
            with db() as c: c.execute('DELETE FROM banned_users WHERE user_id=?',(target_uid,))
            await edit_panel(q,'✅ کاربر آنبن شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازیکن',callback_data=f'owner_player_{target_uid}')]]))
        elif data.startswith('owner_player_'):
            try: target_uid=int(data[len('owner_player_'):])
            except ValueError: await safe_callback_answer(q,'شناسه نامعتبر است.',show_alert=True); return
            with db() as c:
                r=c.execute('SELECT * FROM players WHERE user_id=?',(target_uid,)).fetchone()
                dragons=c.execute('SELECT dragon_key,stage,level,power,hp,max_hp,is_active FROM dragon_owned WHERE user_id=? ORDER BY is_active DESC,dragon_key',(target_uid,)).fetchall()
                arts=c.execute('SELECT a.name,a.art_code FROM art_owned o JOIN art_templates a ON a.id=o.art_id WHERE o.user_id=? ORDER BY o.id DESC LIMIT 20',(target_uid,)).fetchall()
                ban=c.execute('SELECT reason FROM banned_users WHERE user_id=?',(target_uid,)).fetchone()
            if not r:
                await edit_panel(q,'این بازیکن پیدا نشد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_players')]])); return
            display=r['display_name'] or r['username'] or str(target_uid)
            body=(f'👤 <b>{html.escape(display)}</b>\nشناسه: <code>{target_uid}</code>\nسطح: {int(r["level"] or 1)}\n'
                  f'XP: {int(r["xp"] or 0)}\nسکه: {int(r["coins"] or 0):,}\nوضعیت: {"🚫 بن شده: "+html.escape(ban["reason"] or "بدون دلیل") if ban else "🟢 آزاد"}\n\n'
                  '<b>اژدهاها:</b>\n'+('\n'.join(f'• {html.escape(str(d["dragon_key"]))} ({d["stage"]}) · Lv{d["level"]} · HP {d["hp"]}/{d["max_hp"]}'+(' · فعال' if d['is_active'] else '') for d in dragons) or 'ندارد')+
                  '\n\n<b>آرت‌ها:</b>\n'+('\n'.join(f'• {html.escape(a["name"])} [{html.escape(a["art_code"] or "—")}]' for a in arts) or 'ندارد'))
            buttons=[]
            for d in dragons:
                key=str(d['dragon_key'])
                buttons.append([InlineKeyboardButton(f'✏️ {key[:24]}',callback_data=owner_fusion_token(user.id,f'owner_player_edit_dragon_{target_uid}_{key}')),InlineKeyboardButton('🗑',callback_data=owner_fusion_token(user.id,f'owner_player_remove_dragon_{target_uid}_{key}'))])
            if ban:
                buttons.append([InlineKeyboardButton('♻️ آنبن',callback_data=f'owner_player_unban_{target_uid}')])
            else:
                buttons.append([InlineKeyboardButton('🚫 بن',callback_data=f'owner_player_ban_{target_uid}')])
            buttons.append([InlineKeyboardButton('⬅️ فهرست بازیکنان',callback_data='owner_players')])
            await edit_panel(q,body,InlineKeyboardMarkup(buttons),parse_mode='HTML')
        elif data=='owner_broadcast':
            set_owner_state(user.id,'broadcast_content',broadcast_scope='all')
            await q.message.reply_text('پیام یا رسانه را همین‌جا بفرست. ربات آن را به تمام گروه‌های ثبت‌شده و کاربران خصوصی فعال ارسال می‌کند. برای گروه‌ها فقط بنویس «گروه‌ها»، برای خصوصی‌ها «خصوصی».')
        elif data=='owner_banners':
            with db() as c: rows=c.execute('SELECT id,caption,created_at,sent_groups,sent_users FROM broadcast_records WHERE is_banner=1 ORDER BY id DESC LIMIT 20').fetchall()
            if not rows: await edit_panel(q,'هنوز بنری ذخیره نشده است.',owner_keyboard(update.effective_user.id))
            else:
                buttons=[[InlineKeyboardButton(f'🖼 #{r["id"]} · {str(r["caption"] or "رسانه")[:30]}',callback_data=f'owner_banner_{r["id"]}')] for r in rows]
                buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
                await edit_panel(q,'بنرهای ذخیره‌شده:',InlineKeyboardMarkup(buttons))
        elif re.fullmatch(r'owner_banner_\d+',data):
            bid=int(data.rsplit('_',1)[1])
            with db() as c: r=c.execute('SELECT * FROM broadcast_records WHERE id=? AND is_banner=1',(bid,)).fetchone()
            if not r: await edit_panel(q,'بنر پیدا نشد.',owner_keyboard(update.effective_user.id))
            else:
                kb=InlineKeyboardMarkup([[InlineKeyboardButton('📌 سنجاق در گروه‌ها',callback_data=f'owner_banner_pin_{bid}')],[InlineKeyboardButton('🗑 حذف پیام‌ها از مقصدها',callback_data=f'owner_banner_purge_{bid}')],[InlineKeyboardButton('📌 ارسال مجدد به همه',callback_data=f'owner_banner_resend_{bid}')],[InlineKeyboardButton('🗑 حذف از فهرست بنرها',callback_data=f'owner_banner_delete_{bid}')],[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_banners')]])
                await edit_panel(q,f'بنر #{bid} · {html.escape(r["caption"] or "رسانه")}',kb)
        elif data.startswith('owner_banner_pin_'):
            bid=int(data.rsplit('_',1)[1]); ok=bad=0
            with db() as c: deliveries=c.execute('SELECT chat_id,message_id FROM broadcast_deliveries WHERE broadcast_id=?',(bid,)).fetchall()
            for drow in deliveries:
                try: await context.bot.pin_chat_message(int(drow['chat_id']),int(drow['message_id']),disable_notification=True); ok+=1
                except Exception: bad+=1
            await edit_panel(q,f'📌 سنجاق انجام شد: {ok} موفق، {bad} ناموفق.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بنر',callback_data=f'owner_banner_{bid}')]]))
        elif data.startswith('owner_banner_purge_'):
            bid=int(data.rsplit('_',1)[1]); ok=bad=0
            with db() as c: deliveries=c.execute('SELECT chat_id,message_id FROM broadcast_deliveries WHERE broadcast_id=?',(bid,)).fetchall()
            for drow in deliveries:
                try: await context.bot.delete_message(int(drow['chat_id']),int(drow['message_id'])); ok+=1
                except Exception: bad+=1
            await edit_panel(q,f'🗑 حذف پیام‌ها انجام شد: {ok} موفق، {bad} ناموفق.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بنر',callback_data=f'owner_banner_{bid}')]]))
        elif data.startswith('owner_banner_delete_'):
            bid=int(data.rsplit('_',1)[1])
            with db() as c: c.execute('UPDATE broadcast_records SET is_banner=0 WHERE id=?',(bid,))
            await edit_panel(q,'بنر از فهرست حذف شد؛ پیام‌های ارسال‌شده دست‌نخورده ماندند.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بنرها',callback_data='owner_banners')]]))
        elif data.startswith('owner_banner_resend_'):
            bid=int(data.rsplit('_',1)[1])
            with db() as c: r=c.execute('SELECT * FROM broadcast_records WHERE id=? AND is_banner=1',(bid,)).fetchone()
            if r:
                set_owner_state(user.id,'broadcast_resend',broadcast_source_chat=r['source_chat_id'],broadcast_source_message=r['source_message_id'],broadcast_scope='all')
                await q.message.reply_text('برای تأیید ارسال مجدد، «تأیید ارسال» را بنویس.')
        elif data=='owner_audit':
            with db() as c: rows=c.execute('SELECT action,target_id,details,created_at FROM owner_audit ORDER BY id DESC LIMIT 20').fetchall()
            body='🧾 آخرین اقدامات مدیریتی\n'+('\n'.join(f'{time.strftime("%Y-%m-%d %H:%M",time.localtime(r["created_at"]))} · {r["action"]} · هدف: {r["target_id"] or "—"} · {r["details"]}' for r in rows) or 'هنوز اقدامی ثبت نشده است.')
            await edit_panel(q,body,InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
        elif data=='owner_gift_code':
            clear_owner_state(user.id)
            set_owner_state(user.id,'gift_code_text', reset=True)
            await edit_panel(q,'متن کد هدیه را بفرست (مثلاً DRAGON2026).',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
        elif data=='owner_gift_bind':
            clear_owner_state(user.id)
            set_owner_state(user.id,'gift_bind_code', reset=True)
            await edit_panel(q,'کدی که قبلاً ساختی را بفرست تا به اژدها/باس وصل شود.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
        elif data=='owner_gift_manage':
            kb,count=gift_codes_keyboard(user.id)
            await edit_panel(q,f'🧰 مدیریت کدها\nتعداد کدهای نمایش‌داده‌شده: {count}',kb)
        elif data=='owner_gift_expired':
            kb,count=gift_codes_keyboard(user.id,expired_only=True)
            await edit_panel(q,f'📜 کدهای منقضی‌شده\nتعداد: {count}',kb)
        elif data.startswith('owner_gift_manage_code_'):
            await show_gift_code_detail(q,data[len('owner_gift_manage_code_'):])
        elif data.startswith('owner_gift_pick_'):
            key=data[len('owner_gift_pick_'):]
            flow,pl=owner_state(user.id)
            if flow not in ('gift_code_select_dragon','gift_bind_select_dragon'):
                await safe_callback_answer(q,'این مرحله دیگر فعال نیست.',show_alert=True); return
            with db() as c:
                d=c.execute('SELECT dragon_key,name FROM custom_dragons WHERE dragon_key=? AND exclusive=1 AND active=1',(key,)).fetchone()
                if not d:
                    await safe_callback_answer(q,'این اژدها دیگر فعال نیست.',show_alert=True); return
                if flow=='gift_code_select_dragon':
                    code=pl.get('gift_code'); uses=int(pl.get('gift_uses') or 1)
                    if c.execute('SELECT 1 FROM gift_codes WHERE code=?',(code,)).fetchone():
                        await safe_callback_answer(q,'این کد قبلاً ساخته شده؛ دوباره از ابتدا شروع کن.',show_alert=True); return
                    c.execute('INSERT INTO gift_codes(code,max_uses,used,reward_type,reward_key,reward_amount,created_by,created_at,is_active) VALUES(?,?,0,?,?,0,?,?,1)',
                              (code,uses,'dragon',key,user.id,int(time.time())))
                    action='create'
                else:
                    code=pl.get('gift_code')
                    c.execute("UPDATE gift_codes SET reward_type='dragon',reward_key=?,updated_at=? WHERE code=?",(key,int(time.time()),code))
                    action='bind'
            clear_owner_state(user.id)
            await edit_panel(q,f'✅ کد <code>{html.escape(code)}</code> به اژدهای اختصاصی «{html.escape(d["name"])}» وصل شد.\nمصرف مجاز: {int(pl.get("gift_uses") or 0) if action=="create" else "بدون تغییر"}\nهر دریافت به‌صورت تخم به بازیکن داده می‌شود.',InlineKeyboardMarkup([[InlineKeyboardButton('🧰 مدیریت کدها',callback_data='owner_gift_manage')],[InlineKeyboardButton('⬅️ پنل مالک',callback_data='owner_home')]]),parse_mode='HTML')
        elif data.startswith('owner_gift_toggle_'):
            code=data[len('owner_gift_toggle_'):]
            with db() as c:
                r=c.execute('SELECT is_active,expired_at,used,max_uses FROM gift_codes WHERE code=?',(code,)).fetchone()
                if r and not r['expired_at'] and int(r['used'])<int(r['max_uses']):
                    c.execute('UPDATE gift_codes SET is_active=?,updated_at=? WHERE code=?',(0 if int(r['is_active']) else 1,int(time.time()),code))
            await show_gift_code_detail(q,code)
        elif data.startswith('owner_gift_expire_'):
            code=data[len('owner_gift_expire_'):]
            with db() as c: c.execute('UPDATE gift_codes SET is_active=0,expired_at=?,updated_at=? WHERE code=?',(int(time.time()),int(time.time()),code))
            await show_gift_code_detail(q,code)
        elif data.startswith('owner_gift_rename_'):
            code=data[len('owner_gift_rename_'):]
            set_owner_state(user.id,'gift_code_rename',reset=True,gift_code=code)
            await q.message.reply_text('کد جدید را بفرست. کد قبلی پس از تغییر دیگر قابل استفاده نیست؛ دارندگان قبلی و اژدهایشان حفظ می‌شوند.')
        elif data.startswith('owner_gift_photo_stage_'):
            rest=data[len('owner_gift_photo_stage_'):]
            try: code,stage_s=rest.rsplit('_',1); stage_index=int(stage_s)
            except Exception:
                await safe_callback_answer(q,'مرحله عکس نامعتبر است.',show_alert=True); return
            with db() as c: r=c.execute('SELECT reward_key FROM gift_codes WHERE code=?',(code,)).fetchone()
            if not r: await safe_callback_answer(q,'کد پیدا نشد.',show_alert=True); return
            set_owner_state(user.id,'gift_code_edit_photo',reset=True,gift_code=code,dragon_key=r['reward_key'],stage_index=stage_index)
            stage_name=('تخم','بچه‌اژدها','بالغ')[stage_index]
            await q.message.reply_text(f'عکس جدید مرحله «{stage_name}» را بفرست. عکس فقط برای تصویر اژدها به‌روزرسانی می‌شود؛ دارندگان قبلی و مالکیتشان حذف نمی‌شود.')
        elif data.startswith('owner_gift_photo_'):
            code=data[len('owner_gift_photo_'):]
            with db() as c: r=c.execute('SELECT reward_key FROM gift_codes WHERE code=?',(code,)).fetchone()
            if not r: await safe_callback_answer(q,'کد پیدا نشد.',show_alert=True); return
            stage_buttons=[[InlineKeyboardButton('🥚 عکس تخم',callback_data=owner_fusion_token(user.id,f'owner_gift_photo_stage_{code}_0'))],
                            [InlineKeyboardButton('🐣 عکس بچه',callback_data=owner_fusion_token(user.id,f'owner_gift_photo_stage_{code}_1'))],
                            [InlineKeyboardButton('🐉 عکس بالغ',callback_data=owner_fusion_token(user.id,f'owner_gift_photo_stage_{code}_2'))]]
            await edit_panel(q,'کدام مرحله از عکس اژدهای متصل را می‌خواهی تغییر بدهی؟',InlineKeyboardMarkup(stage_buttons))
        elif data.startswith('owner_gift_rebind_'):
            code=data[len('owner_gift_rebind_'):]
            with db() as c: r=c.execute('SELECT 1 FROM gift_codes WHERE code=?',(code,)).fetchone()
            if not r: await safe_callback_answer(q,'کد پیدا نشد.',show_alert=True); return
            set_owner_state(user.id,'gift_bind_select_dragon',reset=True,gift_code=code)
            kb,count=gift_dragon_keyboard(user.id)
            await edit_panel(q,'اژدهای اختصاصی جدید را انتخاب کن. دارندگان قبلی تغییر نمی‌کنند.',kb)
        elif data.startswith('owner_gift_delete_'):
            code=data[len('owner_gift_delete_'):]
            with db() as c:
                # Removing a gift code must never revoke an already claimed egg or dragon.
                # Claimed assets are permanent player property; only the code and its claim
                # bookkeeping are removed here.
                c.execute('DELETE FROM gift_code_claims WHERE code=?',(code,))
                c.execute('DELETE FROM gift_codes WHERE code=?',(code,))
            await edit_panel(q,'🗑 کد حذف شد؛ تخم‌ها و اژدهاهایی که قبلاً دریافت شده‌اند برای همیشه در مالکیت بازیکن می‌مانند.',InlineKeyboardMarkup([[InlineKeyboardButton('🧰 کدها',callback_data='owner_gift_manage')]]))
        elif data=='owner_boss': await owner_send_boss(update,context)
        elif data=='owner_ban':
            clear_owner_state(user.id)
            set_owner_state(user.id,'owner_ban_target', reset=True)
            await edit_panel(q,'شناسه عددی یا یوزرنیم کاربری را که باید بن شود بفرست.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
        elif data=='owner_unban':
            clear_owner_state(user.id)
            set_owner_state(user.id,'owner_unban_target', reset=True)
            await edit_panel(q,'شناسه عددی یا یوزرنیم کاربری را برای آنبن بفرست.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
        elif data=='owner_ban_list':
            with db() as c: rows=c.execute('SELECT user_id,username,first_name,banned_at,reason FROM banned_users ORDER BY banned_at DESC LIMIT 90').fetchall()
            if not rows: body='📋 فهرست بن‌شده‌ها خالی است.'
            else:
                body='📋 <b>کاربران بن‌شده</b>\n'+'\n'.join(f"• <code>{r['user_id']}</code> | {html.escape(r['first_name'] or r['username'] or 'نامشخص')} | @{html.escape(r['username'].lstrip('@')) if r['username'] else 'بدون یوزرنیم'}\nدلیل: {html.escape(r['reason'] or 'بدون دلیل')}" for r in rows)
            ban_buttons=[[InlineKeyboardButton(f'♻️ آنبن {r["user_id"]}',callback_data=f'owner_player_unban_{r["user_id"]}')] for r in rows]
            ban_buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
            await edit_panel(q,body,InlineKeyboardMarkup(ban_buttons),parse_mode='HTML')
        elif data in ('owner_add','owner_remove'):
            set_owner_state(user.id,data)
            verb='اضافه' if data=='owner_add' else 'حذف'
            await edit_panel(q,f'➕➖ مدیریت دارایی بازیکن\nبرای {verb} کردن، یک خط با این قالب بفرست:\nشناسه عددی یا @یوزرنیم  نوع  مقدار\nنمونه: 123456789 سکه 1000\nانواع: سکه / الماس',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
        elif data=='owner_boss_manage': await owner_boss_manage(q)
        elif data.startswith('owner_boss_edit_data_'):
            tid=int(data.rsplit('_',1)[1])
            with db() as c: t=c.execute('SELECT * FROM boss_templates WHERE id=?',(tid,)).fetchone()
            if not t: await q.message.reply_text('این باس پیدا نشد.'); return
            clear_owner_state(user.id)
            set_owner_state(user.id,'boss_edit_details',boss_template_id=tid)
            await q.message.reply_text(f"برای ویرایش، سه بخش را در یک پیام بفرست:\nنام فعلی: {t['name']}\nجان فعلی: {t['max_hp']}\nبیو فعلی: {t['bio']}\n\nترتیب پیام: نام جدید، HP جدید، بیوگرافی جدید.")
        elif data.startswith('owner_boss_edit_combat_'):
            tid=int(data.rsplit('_',1)[1])
            with db() as c: t=c.execute('SELECT * FROM boss_templates WHERE id=?',(tid,)).fetchone()
            if not t: await q.message.reply_text('این باس پیدا نشد.'); return
            set_owner_state(user.id,'boss_edit_power',boss_template_id=tid)
            await q.message.reply_text(f'قدرت فعلی باس: {t["power"]}\nقدرت جدید را به عدد بفرست.')
        elif data.startswith('owner_boss_dialogue_'):
            tid=int(data.rsplit('_',1)[1])
            with db() as c: t=c.execute('SELECT name FROM boss_templates WHERE id=?',(tid,)).fetchone()
            if not t: await q.message.reply_text('این باس پیدا نشد.'); return
            set_owner_state(user.id,'boss_template_dialogues',boss_template_id=tid)
            await q.message.reply_text(f'10 دیالوگ جدید برای باس {t["name"]} بفرست؛ هرکدام در یک خط. از اسم_طرف و اسم_اژدها استفاده کن.')
        elif data.startswith('owner_boss_chance_'):
            tid=int(data.rsplit('_',1)[1])
            set_owner_state(user.id,'boss_edit_chance',boss_template_id=tid,reset=True)
            await q.message.reply_text('شانس ظهور باس را بین 1 تا 100 درصد بفرست؛ برای حالت عادی بنویس «عادی».')
        elif data.startswith('owner_boss_delete_'):
            tid=int(data.rsplit('_',1)[1])
            with db() as c:
                old=c.execute('SELECT name FROM boss_templates WHERE id=?',(tid,)).fetchone()
                c.execute('DELETE FROM boss_templates WHERE id=?',(tid,))
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(user.id,'delete_boss',tid,old['name'] if old else '',int(time.time())))
            await owner_boss_manage(q)
        elif data.startswith('owner_boss_edit_'):
            tid=int(data.rsplit('_',1)[1])
            with db() as c: t=c.execute('SELECT * FROM boss_templates WHERE id=?',(tid,)).fetchone()
            if not t: await q.message.reply_text('این باس پیدا نشد.'); return
            kb=InlineKeyboardMarkup([[InlineKeyboardButton('✏️ ویرایش نام، جان و توضیح',callback_data=f'owner_boss_edit_data_{tid}')],
                                     [InlineKeyboardButton('⚔️ ویرایش قدرت، گارد، زمان و سهمیه',callback_data=f'owner_boss_edit_combat_{tid}')],
                                     [InlineKeyboardButton('🗣 ویرایش 10 دیالوگ',callback_data=f'owner_boss_dialogue_{tid}')],
                                     [InlineKeyboardButton('🎲 تغییر شانس ظهور',callback_data=f'owner_boss_chance_{tid}')],
                                     [InlineKeyboardButton('🗑 حذف باس ذخیره‌شده',callback_data=f'owner_boss_delete_{tid}')],
                                     [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_boss_manage')]])
            await edit_panel(q,f'🐦‍🔥 <b>{html.escape(t["name"])}</b>\n🧬 کد: <code>{html.escape(t["boss_code"])}</code>\n❤️ جان: {t["max_hp"]:,}\n⚔️ قدرت: {t["power"]:,}\n🎲 شانس ظهور: {"عادی" if not int(t["drop_chance"] or 0) else str(int(t["drop_chance"]))+"%"}\nعبارت حمله: <code>{html.escape(t["attack_phrase"])}</code>',kb,parse_mode='HTML')
        elif data=='owner_boss_save': await save_boss_template(update,context)
        elif data=='owner_boss_send_all': await owner_boss_send_all(q,context)
        elif data=='owner_boss_send_all_confirm': await owner_boss_send_all_confirm(q,context)
        elif re.fullmatch(r'owner_boss_send_\d+',data): await owner_boss_send_template(q,context,int(data.rsplit('_',1)[1]))
        elif re.fullmatch(r'owner_boss_send_confirm_\d+',data): await owner_boss_send_template(q,context,int(data.rsplit('_',1)[1]))
        elif data=='owner_dialogues':
            choices=all_dragon_choices()
            buttons=[[InlineKeyboardButton('🐉 '+str(d['name'])[:45],callback_data=f'owner_dialogue_{key}')] for key,d in choices.items()]
            buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
            await edit_panel(q,'برای هر اژدها بین 1 تا 30 دیالوگ اختصاصی تنظیم کن:',InlineKeyboardMarkup(buttons))
        elif data.startswith('owner_dialogue_'):
            key=data.replace('owner_dialogue_','',1)
            if key not in all_dragon_choices(): await q.message.reply_text('نژاد معتبر نیست.'); return
            set_owner_state(user.id,'dragon_dialogues',dialogue_key=key)
            await q.message.reply_text(f"7 دیالوگ برای {dragon_meta(key)['name']} بفرست؛ هر دیالوگ در یک خط جداگانه.")
        elif data=='owner_explore_image': clear_owner_state(user.id); set_owner_state(user.id,'explore_image', reset=True); await edit_panel(q,'🖼 عکس جدید کاوش را به همین گفت‌وگو ارسال کن.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
        elif data=='owner_welcome_image': clear_owner_state(user.id); set_owner_state(user.id,'welcome_image', reset=True); await edit_panel(q,'🌌 عکس پیام خوش‌آمدگویی را به همین گفت‌وگوی خصوصی بفرست.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]))
        elif data=='owner_groups':
            with db() as c: rows=c.execute('SELECT chat_id,title FROM groups_seen WHERE active=1 ORDER BY title').fetchall()
            lines=[f"{r['title']} — <code>{r['chat_id']}</code>" for r in rows]
            await edit_panel(q,f'📊 گروه‌های ثبت‌شده: {len(rows)}\n'+'\n'.join(lines),InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]),parse_mode='HTML')
        elif data.startswith('owner_custom_manage_'):
            key=data[len('owner_custom_manage_'):]
            with db() as c:
                d=c.execute('SELECT * FROM custom_dragons WHERE dragon_key=?',(key,)).fetchone()
                # dragon_owned is the canonical ownership ledger; do not hide an owner
                # merely because the legacy players cache temporarily drifted.
                owners=c.execute(
                    "SELECT d.user_id,MAX(p.username) AS username,MAX(p.display_name) AS display_name,MAX(d.level) AS level "
                    "FROM dragon_owned d LEFT JOIN players p ON p.user_id=d.user_id "
                    "WHERE d.dragon_key=? AND d.stage IN ('baby','adult') GROUP BY d.user_id ORDER BY d.user_id LIMIT 30",(key,)
                ).fetchall()
                egg_owners=c.execute(
                    "SELECT user_id FROM user_eggs WHERE dragon_key=? AND hatched=0 LIMIT 20",(key,)
                ).fetchall()
            if not d: await edit_panel(q,'اژدها پیدا نشد.',owner_keyboard(update.effective_user.id))
            else:
                own_lines=[]
                for o in owners:
                    nm=html.escape(o['display_name'] or o['username'] or str(o['user_id']))
                    own_lines.append(f"• {nm} (<code>{o['user_id']}</code>) Lv{int(o['level'] or 1)}")
                if egg_owners:
                    own_lines.append(f'🥚 تخم نزد {len(egg_owners)} نفر')
                own_block='\n'.join(own_lines) if own_lines else 'هنوز دارنده‌ای ندارد.'
                excl='بله' if ('exclusive' in d.keys() and int(d['exclusive'] or 0)==1) else 'خیر'
                gift_remaining=custom_gift_stock_left(d)
                gift_limit=int(d['gift_limit'] if 'gift_limit' in d.keys() and d['gift_limit'] is not None else -1)
                if gift_limit<0 and int(d['stock'] if 'stock' in d.keys() and d['stock'] is not None else -1)>=0: gift_limit=int(d['stock'])
                gift_text='نامحدود' if gift_remaining<0 else (f'محدود بود، تمام شد ({gift_remaining}/{gift_limit})' if gift_remaining==0 else f'{gift_remaining}/{gift_limit}')
                code=str(d['dragon_code'] or d['dragon_key'])
                kb_rows=[
                    [InlineKeyboardButton('✏️ تغییر نام، قدرت و جان',callback_data='owner_custom_edit_'+key)],
                    [InlineKeyboardButton('⭐ تغییر کمیابی (Common تا Legendary)',callback_data='owner_custom_rarity_'+key)],
                    [InlineKeyboardButton('🖼 تغییر هر سه تصویر',callback_data='owner_custom_photo_'+key)],
                ]
                for stage_idx,stage_label in enumerate(('تخم','بچه','بالغ')):
                    kb_rows.append([InlineKeyboardButton('🖼 تغییر عکس '+stage_label,callback_data=owner_fusion_token(user.id,f'owner_custom_photo_stage_{key}_{stage_idx}'))])
                if gift_remaining==0:
                    kb_rows.append([InlineKeyboardButton('♻️ زنده‌کردن سهمیه هدیه',callback_data='owner_custom_revive_'+key)])
                kb_rows.append([InlineKeyboardButton('🗑 حذف کامل اژدها و تصاویر',callback_data='owner_custom_delete_'+key)])
                if int(d['active'] or 0):
                    kb_rows.append([InlineKeyboardButton('⏸ توقف در کاوش (بدون حذف اژدها)',callback_data='owner_custom_disable_'+key)])
                else:
                    kb_rows.append([InlineKeyboardButton('▶️ فعال‌سازی دوباره در کاوش',callback_data='owner_custom_enable_'+key)])
                for o in owners[:12]:
                    kb_rows.append([InlineKeyboardButton(f'🗑 گرفتن از {o["user_id"]}',callback_data=f'owner_take_dragon_{o["user_id"]}_{key}')])
                kb_rows.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_dragons')])
                await edit_panel(q,
                    f'🐉 <b>{html.escape(d["name"])}</b>\nکد اختصاصی: <code>{html.escape(code)}</code>\nکمیابی: {d["rarity"]}\nعنصر: {html.escape(str(d["element"] or "نامشخص"))}\nقدرت: {d["power"]:,}\nجان: {d["hp"]:,}\nسقف سطح: <b>{int(d["max_level"] or 2000)}</b>\nسقف هزینه ارتقا: <b>{int(d["upgrade_max_cost"] or 0):,}</b>\nموجودی کاوش: {"نامحدود" if int(d["stock_remaining"] if d["stock_remaining"] is not None else -1)<0 else str(int(d["stock_remaining"]))}\nسهمیه هدیه: <b>{gift_text}</b>\nاختصاصی: {excl}\nوضعیت: {"فعال" if d["active"] else "غیرفعال"}\n\n<b>دارندگان:</b>\n{own_block}',
                    InlineKeyboardMarkup(kb_rows),parse_mode='HTML')
                # Send each stored stage image separately so the owner can verify the exact order.
                # Review in the owner's requested order: adult, baby, then egg.
                for stage_idx,stage_label in ((2,'بالغ'),(1,'بچه'),(0,'تخم')):
                    with db() as c: asset=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=?',(key,stage_idx)).fetchone()
                    if asset and asset['file_id']:
                        try:
                            stage_kb=InlineKeyboardMarkup([[InlineKeyboardButton('✏️ تغییر',callback_data=owner_fusion_token(user.id,f'owner_custom_photo_stage_{key}_{stage_idx}'))]])
                            await q.message.reply_photo(media_file_id(asset['file_id']),caption=f'<b>{stage_label} — {html.escape(d["name"])}</b>',parse_mode='HTML',reply_markup=stage_kb)
                        except Exception as exc: log.warning('Could not send owner dragon stage image: %s',exc)
        elif data.startswith('owner_custom_rarity_'):
            key=data[len('owner_custom_rarity_'):]
            with db() as c: d=c.execute('SELECT name,rarity FROM custom_dragons WHERE dragon_key=?',(key,)).fetchone()
            if not d: await safe_callback_answer(q,'اژدها پیدا نشد.',show_alert=True); return
            set_owner_state(user.id,'custom_edit_rarity',custom_key=key,reset=True)
            await q.message.reply_text(f'کمیابی فعلی «{d["name"]}»: {d["rarity"]}\nیکی از این چهار مورد را بفرست: Common / Rare / Epic / Legendary')
        elif data.startswith('owner_custom_photo_stage_'):
            rest=data[len('owner_custom_photo_stage_'):]
            try: key,stage_raw=rest.rsplit('_',1); stage_idx=int(stage_raw)
            except Exception: await safe_callback_answer(q,'مرحله تصویر نامعتبر است.',show_alert=True); return
            if stage_idx not in (0,1,2): await safe_callback_answer(q,'مرحله تصویر نامعتبر است.',show_alert=True); return
            set_owner_state(user.id,'custom_edit_single_photo',custom_key=key,stage_index=stage_idx,reset=True)
            await q.message.reply_text(f'عکس جدید {("تخم","بچه","بالغ")[stage_idx]} اژدهای {key} را بفرست.')
        elif data.startswith('owner_custom_photo_'):
            key=data[len('owner_custom_photo_'):]
            set_owner_state(user.id,'custom_edit_photos',custom_key=key,dragon_images=[])
            await q.message.reply_text('سه تصویر جدید را به‌ترتیب تخم، بچه‌اژدها و بالغ بفرست.')
        elif data.startswith('owner_custom_edit_'):
            key=data[len('owner_custom_edit_'):]
            set_owner_state(user.id,'custom_edit_name',custom_key=key)
            await q.message.reply_text('نام جدید اژدها را بفرست.')
        elif data.startswith('owner_custom_revive_'):
            key=data[len('owner_custom_revive_'):]
            with db() as c:
                d=c.execute('SELECT gift_limit,stock FROM custom_dragons WHERE dragon_key=?',(key,)).fetchone()
                if d:
                    limit=int(d['gift_limit'] if d['gift_limit'] is not None else -1)
                    if limit<0 and int(d['stock'] if d['stock'] is not None else -1)>=0: limit=int(d['stock'])
                    if limit>0:
                        c.execute('UPDATE custom_dragons SET gift_limit=?,gift_remaining=?,stock_remaining=CASE WHEN stock>=0 THEN stock ELSE -1 END WHERE dragon_key=?',(limit,limit,key))
            await edit_panel(q,'♻️ سهمیه هدیه اژدها دوباره فعال شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشت به اژدها',callback_data='owner_custom_manage_'+key)]]))
        elif data.startswith('owner_custom_delete_confirm_'):
            key=data[len('owner_custom_delete_confirm_'):]
            affected=[]
            create_local_backup(force=True)
            with db() as c:
                affected=[int(r['user_id']) for r in c.execute('SELECT user_id FROM dragon_owned WHERE dragon_key=? UNION SELECT user_id FROM user_eggs WHERE dragon_key=? UNION SELECT user_id FROM players WHERE egg_key=? UNION SELECT user_id FROM players WHERE dragon_key=?',(key,key,key,key)).fetchall()]
                c.execute('DELETE FROM dragon_owned WHERE dragon_key=?',(key,))
                c.execute('DELETE FROM user_eggs WHERE dragon_key=?',(key,))
                # Clear legacy active pointers before reconciliation, otherwise the legacy cache
                # could recreate the just-deleted ownership row from players.
                c.execute("UPDATE players SET has_dragon=0,dragon_key='',dragon_name='',dragon_stage='',power=0,hp=0,max_hp=0 WHERE dragon_key=?",(key,))
                c.execute("UPDATE players SET egg_key='',egg_until=0 WHERE egg_key=?",(key,))
                c.execute('DELETE FROM dragon_assets WHERE dragon_key=?',(key,))
                c.execute('DELETE FROM pending_fusions WHERE dragon_key=?',(key,))
                # Keep separately-created fusion species (and their owners) even if this dragon was one of their parents.
                c.execute('DELETE FROM fusion_templates WHERE dragon_key=?',(key,))
                gift_codes=c.execute("SELECT code FROM gift_codes WHERE reward_type='dragon' AND reward_key=?",(key,)).fetchall()
                for gift in gift_codes:
                    c.execute('DELETE FROM gift_code_claims WHERE code=?',(gift['code'],))
                    c.execute('DELETE FROM gift_codes WHERE code=?',(gift['code'],))
                c.execute('DELETE FROM custom_dragons WHERE dragon_key=?',(key,))
                c.execute('DELETE FROM settings WHERE key=?',('dragon_dialogues_'+key,))
                c.execute('INSERT INTO owner_audit(owner_id,action,details,created_at) VALUES(?,?,?,?)',(user.id,'delete_custom_dragon',key,int(time.time())))
            for affected_uid in affected:
                alt=ensure_battle_dragon(affected_uid)
                if not alt: sync_active_to_player(affected_uid,None)
                with db() as c: c.execute("UPDATE players SET egg_key='',egg_until=0 WHERE user_id=? AND egg_key=?",(affected_uid,key))
            create_local_backup(force=True)
            await edit_panel(q,'🗑 اژدها، تصاویر و تخم‌های مربوط به آن حذف شد. دارندگانی که اژدهای دیگری داشتند خودکار روی آن سوییچ شدند؛ بقیه بدون اژدهای فعال ماندند.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ فهرست اژدهاها',callback_data='owner_dragons')]]))
        elif data.startswith('owner_custom_delete_'):
            key=data[len('owner_custom_delete_'):]
            await edit_panel(q,'⚠️ حذف کامل برگشت‌ناپذیر است. همه تصاویر و تخم‌های این گونه حذف می‌شود و دارندگان به اژدهای دیگرشان سوییچ می‌شوند. مطمئنی؟',InlineKeyboardMarkup([[InlineKeyboardButton('🗑 بله، حذف کامل',callback_data='owner_custom_delete_confirm_'+key)],[InlineKeyboardButton('لغو',callback_data='owner_custom_manage_'+key)]]))
        elif data.startswith('owner_custom_disable_'):
            key=data[len('owner_custom_disable_'):]
            create_local_backup(force=True)
            with db() as c:
                c.execute('UPDATE custom_dragons SET active=0 WHERE dragon_key=?',(key,))
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(user.id,'disable_dragon',None,key,int(time.time())))
            create_local_backup(force=True)
            await edit_panel(q,'اژدها فقط از چرخه کاوش خارج شد؛ رکورد، تصاویر و مالکیت تمام بازیکنان حفظ شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشت به اژدها',callback_data='owner_custom_manage_'+key)]]))
        elif data.startswith('owner_custom_enable_'):
            key=data[len('owner_custom_enable_'):]
            create_local_backup(force=True)
            with db() as c:
                cur=c.execute('UPDATE custom_dragons SET active=1 WHERE dragon_key=?',(key,))
                if cur.rowcount:
                    c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(user.id,'enable_dragon',None,key,int(time.time())))
            create_local_backup(force=True)
            await edit_panel(q,'✅ اژدها دوباره فعال شد؛ اطلاعات و مالکیت قبلی آن دست‌نخورده باقی ماند.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشت به اژدها',callback_data='owner_custom_manage_'+key)]]))
        elif data=='owner_custom_dragon':
            clear_owner_state(user.id)
            try: context.user_data.clear()
            except Exception: pass
            set_owner_state(user.id,'custom_dragon_name', reset=True)
            await q.message.reply_text('🆕 ساخت اژدها از صفر.\nنام اژدهای جدید را بفرست.\n(برای لغو: /start یا بنویس لغو)')
        elif data in ('owner_set_level','owner_give_item','owner_give_dragon','owner_give_exclusive','owner_give_boss','owner_give_art'):
            purpose={'owner_set_level':'level','owner_give_item':'item','owner_give_dragon':'dragon','owner_give_exclusive':'exclusive','owner_give_boss':'boss','owner_give_art':'art'}[data]
            clear_owner_state(user.id)
            if purpose=='level': set_owner_state(user.id,'owner_set_level_target',reset=True)
            elif purpose=='item': set_owner_state(user.id,'owner_give_item_target',reset=True)
            elif purpose=='dragon': set_owner_state(user.id,'owner_give_target',reset=True)
            elif purpose=='exclusive': set_owner_state(user.id,'owner_give_target',reset=True,exclusive_only=1)
            elif purpose=='boss': set_owner_state(user.id,'owner_give_boss_target',reset=True)
            elif purpose=='art': set_owner_state(user.id,'owner_give_art_target',reset=True)
            await q.message.reply_text('بازیکن را با دکمه زیر از فهرست انتخاب کن یا آیدی عددی تلگرام را همین‌جا بفرست.',reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton('👥 فهرست کاربران',callback_data=f'owner_pick_users_{purpose}_0')],[InlineKeyboardButton('لغو',callback_data='owner_home')]]))
        elif data.startswith('owner_pick_users_'):
            parts=data.split('_'); purpose=parts[3]; offset=max(0,int(parts[4] or 0))
            with db() as c: rows=c.execute('SELECT user_id,username,display_name,level FROM players ORDER BY user_id DESC LIMIT 10 OFFSET?',(offset,)).fetchall()
            buttons=[]
            for r in rows:
                nm=(r['display_name'] or r['username'] or str(r['user_id']))[:25]
                buttons.append([InlineKeyboardButton(f'{nm} · {r["user_id"]} · Lv{int(r["level"] or 1)}',callback_data=f'owner_pick_user_{purpose}_{int(r["user_id"])}')])
            nav=[]
            if offset>0: nav.append(InlineKeyboardButton('⬅️ قبلی',callback_data=f'owner_pick_users_{purpose}_{max(0,offset-10)}'))
            if len(rows)==10: nav.append(InlineKeyboardButton('بعدی ➡️',callback_data=f'owner_pick_users_{purpose}_{offset+10}'))
            if nav: buttons.append(nav)
            buttons.append([InlineKeyboardButton('⬅️ لغو',callback_data='owner_home')])
            await edit_panel(q,'👥 بازیکن موردنظر را انتخاب کن:',InlineKeyboardMarkup(buttons))
        elif data.startswith('owner_pick_user_'):
            parts=data.split('_'); purpose=parts[3]; uid=int(parts[4])
            if purpose=='level': set_owner_state(user.id,'owner_set_level_value',target_uid=uid)
            elif purpose=='item':
                set_owner_state(user.id,'owner_give_item_choose',target_uid=uid)
                buttons=[[InlineKeyboardButton('🎁 '+str(m['name'])[:45],callback_data=f'owner_grant_item_{k}')] for k,m in WEAPON_CATALOG.items()]
                await edit_panel(q,f'آیتم برای بازیکن {uid} را انتخاب کن:',InlineKeyboardMarkup(buttons)); return
            elif purpose=='dragon': set_owner_state(user.id,'owner_give_choose',grant_uid=uid)
            elif purpose=='exclusive': set_owner_state(user.id,'owner_give_choose',grant_uid=uid,exclusive_only=1)
            elif purpose=='boss': set_owner_state(user.id,'owner_give_boss_choose',grant_uid=uid)
            elif purpose=='art': set_owner_state(user.id,'owner_give_art_choose',grant_uid=uid)
            if purpose in ('dragon','exclusive'):
                choices=all_dragon_choices(include_inactive=False)
                with db() as c: cr=c.execute('SELECT dragon_key,name,rarity,exclusive,gift_remaining,gift_limit,stock_remaining FROM custom_dragons WHERE active=1 ORDER BY created_at DESC').fetchall()
                if purpose=='exclusive': choices={r['dragon_key']:{'name':r['name']} for r in cr if int(r['exclusive'] or 0)==1}
                buttons=[[InlineKeyboardButton(str(v.get('name') or k)[:45],callback_data=owner_fusion_token(user.id,f'owner_give_{k}'))] for k,v in choices.items()]
                await edit_panel(q,f'اژدها برای بازیکن {uid} را انتخاب کن:',InlineKeyboardMarkup(buttons)); return
            if purpose=='boss':
                with db() as c: rows=c.execute('SELECT id,name FROM boss_templates ORDER BY id DESC').fetchall()
                await edit_panel(q,'باس را انتخاب کن:',InlineKeyboardMarkup([[InlineKeyboardButton('🐦‍🔥 '+r['name'][:45],callback_data=f'owner_give_boss_{r["id"]}')] for r in rows])); return
            if purpose=='art':
                with db() as c: rows=c.execute('SELECT id,name FROM art_templates WHERE active=1 ORDER BY id DESC').fetchall()
                await edit_panel(q,'آرت را انتخاب کن:',InlineKeyboardMarkup([[InlineKeyboardButton('🖼 '+r['name'][:45],callback_data=f'owner_give_art_{r["id"]}')] for r in rows])); return
            with db() as c: current=c.execute('SELECT level FROM players WHERE user_id=?',(uid,)).fetchone()
            await q.message.reply_text(f'سطح فعلی کاربر {uid}: {int(current["level"] or 1) if current else 1}\nسطح جدید را بفرست (1 تا 2000).')
        elif data.startswith('owner_grant_item_'):
            item=data[len('owner_grant_item_'):]; _,pl=owner_state(user.id); uid=int(pl.get('target_uid') or 0)
            if not uid or item not in WEAPON_CATALOG:
                await q.message.reply_text('بازیکن یا آیتم معتبر نیست.'); return
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(uid,str(uid)))
                c.execute('INSERT INTO inventory(user_id,item,amount) VALUES(?,?,1) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+1',(uid,item))
                if item in ('wood_bow','ice_bow','fire_bow'):
                    cap=10 if item=='wood_bow' else 3
                    c.execute('INSERT INTO weapon_ammo(user_id,item,ammo,capacity) VALUES(?,?,?,?) ON CONFLICT(user_id,item) DO UPDATE SET ammo=MIN(capacity,ammo+excluded.ammo)',(uid,item,cap,cap))
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(user.id,'grant_item',uid,item,int(time.time())))
            create_local_backup(force=True); clear_owner_state(user.id)
            await q.message.reply_text(f'✅ {html.escape(WEAPON_CATALOG[item]["name"])} به بازیکن <code>{uid}</code> داده شد.' + (' تیرکمان همراه با مهمات اولیه تحویل شد.' if item in ('wood_bow','ice_bow','fire_bow') else ''),parse_mode='HTML')
        elif data=='owner_created_item_codes' or data.startswith('owner_created_item_codes_'):
            try: code_offset=int(data.rsplit('_',1)[1]) if data!='owner_created_item_codes' else 0
            except ValueError: code_offset=0
            code_offset=max(0,code_offset)
            with db() as c:
                arts=c.execute('SELECT name,art_code,exclusive FROM art_templates ORDER BY id DESC LIMIT 15 OFFSET?',(code_offset,)).fetchall()
                bosses=c.execute('SELECT name,boss_code FROM boss_templates ORDER BY id DESC LIMIT 15 OFFSET?',(code_offset,)).fetchall()
                dragons=c.execute('SELECT name,dragon_code FROM custom_dragons ORDER BY created_at DESC LIMIT 15 OFFSET?',(code_offset,)).fetchall()
            lines=['🧩 <b>کدهای آیتم‌های ساخته‌شده</b>']
            lines += [f'🖼 {html.escape(r["name"])} — <code>{html.escape(r["art_code"])}</code>{" · اختصاصی" if int(r["exclusive"] or 0) else ""}' for r in arts]
            lines += [f'🐦‍🔥 {html.escape(r["name"])} — <code>{html.escape(r["boss_code"])}</code>' for r in bosses]
            lines += [f'🐉 {html.escape(r["name"])} — <code>{html.escape(r["dragon_code"])}</code>' for r in dragons]
            lines.append('\nبرای ارسال مشخصات و عکس کامل، کد را در پیام خصوصی ربات بفرست.')
            code_buttons=[[InlineKeyboardButton('📨 ارسال آیتم با کد',callback_data='owner_item_code_send')]]
            if any(len(x)==15 for x in (arts,bosses,dragons)): code_buttons.append([InlineKeyboardButton('موارد قدیمی‌تر ➡️',callback_data=f'owner_created_item_codes_{code_offset+15}')])
            if code_offset>0: code_buttons.append([InlineKeyboardButton('⬅️ موارد جدیدتر',callback_data=f'owner_created_item_codes_{max(0,code_offset-15)}')])
            code_buttons.append([InlineKeyboardButton('⬅️ پنل مالک',callback_data='owner_home')])
            await edit_panel(q,'\n'.join(lines),InlineKeyboardMarkup(code_buttons),parse_mode='HTML')
        elif data=='owner_item_code_send':
            set_owner_state(user.id,'owner_created_item_code_lookup',reset=True)
            await q.message.reply_text('کد آرت، باس یا اژدها را بفرست تا مشخصات کامل و عکسش ارسال شود.')
        elif data=='owner_art_create_exclusive':
            clear_owner_state(user.id); set_owner_state(user.id,'art_name',reset=True,art_exclusive=1)
            await q.message.reply_text('🎨 ساخت آرت اختصاصی\nنام آرت را بفرست. این آرت در ارسال‌های عمومی/رندوم ظاهر نمی‌شود و فقط با کد یا واگذاری مستقیم قابل استفاده است.')
        elif data=='owner_give_dragon':
            clear_owner_state(user.id)
            set_owner_state(user.id,'owner_give_target', reset=True)
            await q.message.reply_text('شناسه عددی یا @یوزرنیم بازیکن را بفرست.')
        elif data=='owner_give_exclusive':
            clear_owner_state(user.id)
            set_owner_state(user.id,'owner_give_target', reset=True, exclusive_only=1)
            await q.message.reply_text('شناسه عددی یا @یوزرنیم بازیکن را بفرست تا از فهرست اژدهایان اختصاصی انتخاب کنی.')
        elif data=='owner_exclusive_list':
            with db() as c: rows=c.execute('SELECT dragon_key,name,dragon_code,active,gift_remaining,gift_limit,stock_remaining FROM custom_dragons WHERE exclusive=1 ORDER BY created_at DESC').fetchall()
            kb=[]
            for r in rows:
                rem=custom_gift_stock_left(r)
                label=('⏸ ' if not r['active'] else '🐉 ')+r['name']+' · '+str(r['dragon_code'] or r['dragon_key'])[-14:]
                if rem==0: label='❌ '+''.join(ch+'̶' for ch in r['name'])+' · تمام شد'
                kb.append([InlineKeyboardButton(label[:60],callback_data='owner_custom_manage_'+r['dragon_key'])])
            kb.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_dragons')])
            await edit_panel(q,'📜 <b>لیست اژدهای‌های اختصاصی ساخته‌شده</b>\n'+('\n'.join(f'{html.escape(r["name"])} — <code>{html.escape(r["dragon_code"] or r["dragon_key"])}</code>' for r in rows) or 'هنوز اژدهای اختصاصی ساخته نشده.'),InlineKeyboardMarkup(kb),parse_mode='HTML')
        elif data=='owner_give_boss':
            clear_owner_state(user.id)
            set_owner_state(user.id,'owner_give_boss_target', reset=True)
            await q.message.reply_text('شناسه عددی یا @یوزرنیم بازیکن را بفرست تا باس به او داده شود.')
        elif data=='owner_give_art':
            clear_owner_state(user.id)
            set_owner_state(user.id,'owner_give_art_target', reset=True)
            await q.message.reply_text('شناسه عددی یا @یوزرنیم بازیکن را بفرست تا آرت به او داده شود.')
        elif data=='owner_dragons':
            # Count owners from the durable collection rather than the legacy player cache.
            with db() as c:
                rows=c.execute("""SELECT d.dragon_key,
                    COALESCE(cd.name,ft.name,p.dragon_name,d.dragon_key) AS dragon_name,
                    COUNT(DISTINCT d.user_id) AS n
                    FROM dragon_owned d
                    LEFT JOIN custom_dragons cd ON cd.dragon_key=d.dragon_key
                    LEFT JOIN fusion_templates ft ON ft.dragon_key=d.dragon_key
                    LEFT JOIN players p ON p.user_id=d.user_id
                    WHERE d.stage IN ('baby','adult')
                    GROUP BY d.dragon_key,dragon_name ORDER BY d.dragon_key""").fetchall()
            body='🐉 فهرست اژدهاهای کاربران\n'+('\n'.join(f"{r['dragon_name']} — {r['n']} دارنده" for r in rows) or 'هنوز اژدهایی ثبت نشده است.')
            with db() as c: customs=c.execute('SELECT dragon_key,name,rarity,power,hp,active,dragon_code,exclusive,gift_limit,gift_remaining,stock_remaining FROM custom_dragons ORDER BY created_at DESC').fetchall()
            buttons=[]
            for r in customs:
                label=('🛠 ' if int(r['active'] or 0) else '⏸ ')+r['name']
                if custom_gift_stock_left(r)==0:
                    label='❌ '+''.join(ch+'̶' for ch in r['name'])+' · محدود بود، تمام شد'
                label+=' · '+str(r['dragon_code'] or r['dragon_key'])[-12:]
                buttons.append([InlineKeyboardButton(label[:60],callback_data='owner_custom_manage_'+r['dragon_key'])])
            buttons.append([InlineKeyboardButton('➕ ساخت اژدهای جدید',callback_data='owner_custom_dragon')])
            buttons.append([InlineKeyboardButton('🎁 دادن اژدها به بازیکن',callback_data='owner_give_dragon')])
            buttons.append([InlineKeyboardButton('🎁 دادن اژدهای اختصاصی',callback_data='owner_give_exclusive')])
            buttons.append([InlineKeyboardButton('📜 لیست اژدهای‌های اختصاصی',callback_data='owner_exclusive_list')])
            buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
            await edit_panel(q,body+'\n\nاژدهایان اختصاصی:',InlineKeyboardMarkup(buttons))
        elif data=='owner_fusion': await owner_fusion_start(q,user.id)
        elif data.startswith('owner_fusion_a_'):
            key=data[len('owner_fusion_a_'):]
            set_owner_state(user.id,'owner_fusion_b',fusion_a=key)
            choices=all_dragon_choices(include_inactive=False)
            buttons=[[InlineKeyboardButton(str(d['name'])[:60],callback_data=owner_fusion_token(user.id,f'owner_fusion_b_{k}'))] for k,d in choices.items() if k!=key]
            buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_fusion')])
            await edit_panel(q,'نژاد دوم را انتخاب کن.',InlineKeyboardMarkup(buttons))
        elif data.startswith('owner_fusion_b_'):
            key=data[len('owner_fusion_b_'):]; _,st=owner_state(user.id)
            set_owner_state(user.id,'owner_fusion_name',fusion_b=key)
            await q.message.reply_text('نام اژدهای تکامل‌یافته را بفرست.')
        elif data=='owner_buttons': await owner_buttons_view(q)
        elif data.startswith('owner_button_toggle_'):
            action=data[len('owner_button_toggle_'):]
            with db() as c:
                key='button_hidden_'+action
                row=c.execute('SELECT value FROM settings WHERE key=?',(key,)).fetchone()
                value='0' if row and row['value']=='1' else '1'
                c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(key,value))
            await owner_buttons_view(q)
        elif data.startswith('owner_button_label_'):
            action=data[len('owner_button_label_'):]
            set_owner_state(user.id,'button_label',button_action=action)
            await q.message.reply_text('نام جدید دکمه را بفرست.')
        elif data.startswith('owner_button_'):
            action=data[len('owner_button_'):]
            with db() as c:
                label=c.execute('SELECT value FROM settings WHERE key=?',('button_label_'+action,)).fetchone()
                hidden=c.execute('SELECT value FROM settings WHERE key=?',('button_hidden_'+action,)).fetchone()
            default=dict((k,v) for group in MAIN_BUTTONS for k,v in group).get(action,action)
            current=label['value'] if label else default
            is_hidden=hidden and hidden['value']=='1'
            kb=InlineKeyboardMarkup([[InlineKeyboardButton('✏️ تغییر نام',callback_data='owner_button_label_'+action)],
                                     [InlineKeyboardButton('👁 '+('نمایش دکمه' if is_hidden else 'مخفی‌کردن دکمه'),callback_data='owner_button_toggle_'+action)],
                                     [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_buttons')]])
            await edit_panel(q,f'🔘 <b>{html.escape(current)}</b>\nوضعیت: {"مخفی" if is_hidden else "نمایش داده می‌شود"}',kb,parse_mode='HTML')
        elif data=='owner_panel_assets': await owner_begin_panel_asset(q,user.id)
        elif data.startswith('owner_panel_asset_'):
            key=data[len('owner_panel_asset_'):]; set_owner_state(user.id,'panel_asset_upload',panel_key=key)
            await edit_panel(q,f'عکس بخش «{key}» را بفرست؛ برای حذف عکس بنویس «حذف».',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_panel_assets')]]))
        elif data=='owner_schedules': await owner_schedules(q)
        elif data=='owner_schedule_boss':
            kind='boss'; set_owner_state(user.id,'schedule_interval',schedule_kind=kind)
            await q.message.reply_text(f'فاصله ارسال خودکار {kind} را به ساعت وارد کن؛ عدد 0 برای خاموش‌کردن.')
        elif data=='owner_entity_manage':
            buttons=[[InlineKeyboardButton('🐉 مدیریت اژدهاها',callback_data='owner_dragons')],[InlineKeyboardButton('🐦‍🔥 مدیریت باس‌های ذخیره‌شده',callback_data='owner_boss_manage')],[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]
            await edit_panel(q,'مدیریت موجودات بازی',InlineKeyboardMarkup(buttons))
        elif data.startswith('owner_give_art_'):
            try: art_id=int(data.rsplit('_',1)[1])
            except ValueError: await q.message.reply_text('شناسه آرت نامعتبر است.'); return
            _,pl=owner_state(user.id); target_uid=int(pl.get('grant_uid',0))
            with db() as c: art=c.execute('SELECT id,name FROM art_templates WHERE id=? AND active=1',(art_id,)).fetchone()
            if not target_uid or not art:
                await q.message.reply_text('بازیکن یا آرت پیدا نشد؛ دوباره از پنل مالک اقدام کن.'); return
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(target_uid,str(target_uid)))
                cur=c.execute('INSERT OR IGNORE INTO art_owned(user_id,art_id,acquired_at) VALUES(?,?,?)',(target_uid,art_id,int(time.time())))
                already=cur.rowcount==0
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(user.id,'grant_art',target_uid,str(art_id),int(time.time())))
            create_local_backup(force=True)
            clear_owner_state(user.id)
            if already:
                await q.message.reply_text(f'ℹ️ بازیکن از قبل آرت «{html.escape(art["name"])}» را دارد؛ مورد تکراری ثبت نشد.',parse_mode='HTML')
            else:
                await q.message.reply_text(f'✅ آرت <b>{html.escape(art["name"])}</b> به کالکشن بازیکن <code>{target_uid}</code> اضافه شد.',parse_mode='HTML')
        elif data.startswith('owner_give_boss_'):
            try: template_id=int(data.rsplit('_',1)[1])
            except ValueError: await q.message.reply_text('شناسه باس نامعتبر است.'); return
            _,pl=owner_state(user.id); target_uid=int(pl.get('grant_uid',0))
            with db() as c: t=c.execute('SELECT * FROM boss_templates WHERE id=?',(template_id,)).fetchone()
            if not target_uid or not t: await q.message.reply_text('بازیکن یا باس پیدا نشد.'); return
            with db() as c:
                c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(target_uid,str(target_uid)))
                owned=c.execute('SELECT 1 FROM player_bosses WHERE owner_id=? AND boss_code=? COLLATE NOCASE',(target_uid,t['boss_code'])).fetchone()
                if owned:
                    bonus=max(500,int(t['reward_coins'] if 'reward_coins' in t.keys() and t['reward_coins'] is not None else 5000)//10)
                    c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(bonus,target_uid))
                else:
                    c.execute('''INSERT INTO player_bosses(owner_id,name,power,hp,max_hp,guard_hp,guard_max,daily_uses,attack_phrase,level,dialogues,active,created_at,boss_code,max_upgrade_cost,max_level)
                                 VALUES(?,?,?,?,?,?,?,?,?,?,?,1,?,?,?,?)''',
                              (target_uid,t['name'],t['power'],t['max_hp'],t['max_hp'],t['guard_hp'],t['guard_max'],t['daily_uses'],t['attack_phrase'],t['level'],t['dialogues'],int(time.time()),t['boss_code'],int(t['max_upgrade_cost'] or 200000),int(t['max_level'] or 20)))
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(user.id,'grant_boss',target_uid,str(template_id),int(time.time())))
            create_local_backup(force=True)
            clear_owner_state(user.id)
            if owned:
                await q.message.reply_text(f'🎁 بازیکن از قبل باس «{html.escape(t["name"])}» را داشته؛ {bonus:,} سکه به او داده شد.',parse_mode='HTML')
            else:
                await q.message.reply_text(f'✅ باس <b>{html.escape(t["name"])}</b> به بازیکن <code>{target_uid}</code> داده شد.',parse_mode='HTML')
        elif data.startswith('owner_give_'):
            key=data[len('owner_give_'):]; _,pl=owner_state(user.id); uid=int(pl.get('grant_uid',0))
            d=dragon_meta(key)
            if not uid: await q.message.reply_text('شناسه بازیکن ثبت نشده؛ دوباره تلاش کن.'); return
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                c.execute('INSERT OR IGNORE INTO players(user_id,username,coins,energy,energy_capacity) VALUES(?,?,500,2000,2000)',(uid,str(uid)))
                custom=c.execute('SELECT exclusive,gift_limit,gift_remaining,stock,stock_remaining FROM custom_dragons WHERE dragon_key=?',(key,)).fetchone()
                if custom:
                    stock_left=int(custom['stock_remaining'] if custom['stock_remaining'] is not None else -1)
                    gift_left=int(custom['gift_remaining'] if custom['gift_remaining'] is not None else -1)
                    if (stock_left>=0 and stock_left<=0) or (gift_left>=0 and gift_left<=0):
                        await safe_callback_answer(q,'⛔ سهمیه این اژدهای محدود تمام شده است.',show_alert=True); return
                    if stock_left>=0: c.execute('UPDATE custom_dragons SET stock_remaining=stock_remaining-1 WHERE dragon_key=? AND stock_remaining>0',(key,))
                    if gift_left>=0: c.execute('UPDATE custom_dragons SET gift_remaining=gift_remaining-1 WHERE dragon_key=? AND gift_remaining>0',(key,))
                # Always grant as egg so it starts from the beginning; the gift is a distinct owned egg row.
                c.execute('INSERT INTO user_eggs(user_id,dragon_key,acquired_at,hatched) VALUES(?,?,?,0)',(uid,key,int(time.time())))
                grant_note=' (به‌صورت تخم)'
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(user.id,'grant_dragon',uid,key,int(time.time())))
                active_row=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND is_active=1 LIMIT 1',(uid,)).fetchone()
            create_local_backup(force=True)
            if active_row: sync_active_to_player(uid,active_row)
            clear_owner_state(user.id); await q.message.reply_text(f'✅ اژدهای <b>{html.escape(d["name"])}</b> به بازیکن {uid} داده شد{grant_note}.',parse_mode='HTML')

        elif data=='owner_explore_cfg':
            clear_owner_state(user.id)
            cn,ce,cl = explore_cost('normal'), explore_cost('epic'), explore_cost('legendary')
            hn = get_setting('explore_cd_hours_normal'); he = get_setting('explore_cd_hours_epic'); hl = get_setting('explore_cd_hours_legendary')
            def _h(v, default):
                try: return float(v) if v is not None else default
                except: return default
            text = (f'🧭 <b>تنظیم کاوش</b>\n'
                    f'معمولی: {_h(hn,0):g} ساعت · {cn:,} سکه\n'
                    f'اپیک: {_h(he,1):g} ساعت · {ce:,} سکه\n'
                    f'لجندری: {_h(hl,2):g} ساعت · {cl:,} سکه\n\n'
                    f'0 ساعت = بدون محدودیت زمانی · 0 سکه = رایگان')
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton('⏱ کول‌داون معمولی',callback_data='owner_exp_cd_normal'),
                 InlineKeyboardButton('🪙 هزینه معمولی',callback_data='owner_exp_cost_normal')],
                [InlineKeyboardButton('⏱ کول‌داون اپیک',callback_data='owner_exp_cd_epic'),
                 InlineKeyboardButton('🪙 هزینه اپیک',callback_data='owner_exp_cost_epic')],
                [InlineKeyboardButton('⏱ کول‌داون لجندری',callback_data='owner_exp_cd_legendary'),
                 InlineKeyboardButton('🪙 هزینه لجندری',callback_data='owner_exp_cost_legendary')],
                [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]
            ])
            await edit_panel(q, text, kb, parse_mode='HTML')
        elif data.startswith('owner_exp_cd_'):
            tier = data[len('owner_exp_cd_'):]
            clear_owner_state(user.id)
            set_owner_state(user.id, 'explore_set_cd', explore_tier=tier, reset=True)
            await q.message.reply_text(f'ساعت کول‌داون کاوش «{tier}» را بفرست (مثلاً 0 یا 1.5). 0 یعنی بدون محدودیت.')
        elif data.startswith('owner_exp_cost_'):
            tier = data[len('owner_exp_cost_'):]
            clear_owner_state(user.id)
            set_owner_state(user.id, 'explore_set_cost', explore_tier=tier, reset=True)
            await q.message.reply_text(f'هزینه سکه کاوش «{tier}» را بفرست (0 = رایگان).')
        elif data=='owner_dragon_ranks':
            clear_owner_state(user.id)
            with db() as c:
                rows = c.execute(
                    "SELECT dragon_key,name,rarity,power,hp,active,COALESCE(exclusive,0) AS exclusive FROM custom_dragons ORDER BY power DESC, hp DESC"
                ).fetchall()
            if not rows:
                await edit_panel(q,'هنوز اژدهایی تعریف نشده.',owner_keyboard(update.effective_user.id)); 
            else:
                lines=[]
                for i,r in enumerate(rows,1):
                    flag='⭐اختصاصی' if int(r['exclusive'] or 0) else ('✅' if r['active'] else '🚫')
                    lines.append(f"{i}. {flag} <b>{html.escape(r['name'])}</b> · {html.escape(r['rarity'])} · ⚔️{int(r['power']):,} · ❤️{int(r['hp']):,}")
                body='📊 <b>رتبه‌بندی اژدهاها (بر اساس قدرت)</b>\n'+'\n'.join(lines[:40])
                await edit_panel(q,body,InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]),parse_mode='HTML')
        elif data=='owner_group_links':
            clear_owner_state(user.id)
            with db() as c:
                groups=[dict(r) for r in c.execute('SELECT chat_id,title FROM groups_seen WHERE active=1').fetchall()]
            lines=[]; ok=0
            for g in groups:
                link=None
                try:
                    link = await context.bot.export_chat_invite_link(int(g['chat_id']))
                    ok+=1
                except Exception:
                    try:
                        # try create
                        inv = await context.bot.create_chat_invite_link(int(g['chat_id']))
                        link = inv.invite_link
                        ok+=1
                    except Exception as exc:
                        link = f'(بدون دسترسی ادمین: {exc.__class__.__name__})'
                lines.append(f"• {html.escape(g.get('title') or str(g['chat_id']))}\n  <code>{g['chat_id']}</code>\n  {html.escape(str(link))}")
            body=f'🔗 <b>لینک گروه‌هایی که ربات عضو است</b>\nموفق: {ok}/{len(groups)}\n\n'+('\n\n'.join(lines) or 'گروهی ثبت نشده.')
            # may be long - split if needed
            if len(body)>3800:
                body=body[:3800]+'\n…'
            await edit_panel(q,body,InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]]),parse_mode='HTML')
        elif data=='owner_start_cfg':
            clear_owner_state(user.id)
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton('📝 متن استارت پیوی',callback_data='owner_start_priv_text')],
                [InlineKeyboardButton('🖼 عکس استارت پیوی',callback_data='owner_start_priv_photo')],
                [InlineKeyboardButton('📝 متن استارت گروه',callback_data='owner_start_group_text')],
                [InlineKeyboardButton('🔘 تنظیم دکمه‌های استارت',callback_data='owner_start_buttons')],
                [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]
            ])
            await edit_panel(q,'🚀 تنظیم پیام استارت\nهر فرمتی بفرستی همان ذخیره می‌شود.',kb)
        elif data=='owner_start_priv_text':
            clear_owner_state(user.id); set_owner_state(user.id,'start_private_text',reset=True)
            await q.message.reply_text('متن استارت پیوی را بفرست (یا /skip برای بازگشت به متن پیش‌فرض).')
        elif data=='owner_start_priv_photo':
            clear_owner_state(user.id); set_owner_state(user.id,'start_private_photo',reset=True)
            await q.message.reply_text('عکس استارت پیوی را بفرست (یا متن «حذف» برای پاک کردن عکس).')
        elif data=='owner_start_group_text':
            clear_owner_state(user.id); set_owner_state(user.id,'start_group_text',reset=True)
            await q.message.reply_text('متنی که با /start در گروه نمایش داده می‌شود را بفرست.')
        elif data=='owner_start_buttons':
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton('✏️ نام دکمه راهنما',callback_data='owner_start_label_help')],
                [InlineKeyboardButton('✏️ نام دکمه چنل',callback_data='owner_start_label_channel')],
                [InlineKeyboardButton('✏️ نام دکمه پشتیبانی',callback_data='owner_start_label_support')],
                [InlineKeyboardButton('👁 روشن/خاموش راهنما',callback_data='owner_start_toggle_help')],
                [InlineKeyboardButton('👁 روشن/خاموش چنل',callback_data='owner_start_toggle_channel')],
                [InlineKeyboardButton('👁 روشن/خاموش پشتیبانی',callback_data='owner_start_toggle_support')],
                [InlineKeyboardButton('🔗 تنظیم چنل Vargal',callback_data='owner_start_channel')],
                [InlineKeyboardButton('🛟 تنظیم مقصد پشتیبانی',callback_data='owner_start_support')],
                [InlineKeyboardButton('📖 تنظیم محتوای راهنما',callback_data='owner_start_help')],
                [InlineKeyboardButton('🗑 حذف محتوای راهنما',callback_data='owner_start_help_delete')],
                [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_start_cfg')]
            ])
            await edit_panel(q,'تنظیم دکمه‌های زیر پیام /start خصوصی',kb)
        elif data.startswith('owner_start_toggle_'):
            key=data.rsplit('_',1)[1]
            if key not in ('help','channel','support'):
                await safe_callback_answer(q,'دکمه نامعتبر است.',show_alert=True); return
            setting_key=f'start_btn_{key}_enabled'
            current=get_setting(setting_key)
            enabled=(current=='0')
            with db() as c:
                c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(setting_key,'1' if enabled else '0'))
            await edit_panel(q,f'✅ دکمه {key} '+('فعال شد.' if enabled else 'غیرفعال شد.'),InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ تنظیم دکمه‌ها',callback_data='owner_start_buttons')]]))
        elif data.startswith('owner_start_label_'):
            key=data.rsplit('_',1)[1]
            set_owner_state(user.id,'start_button_label',start_label_key=key,reset=True)
            await q.message.reply_text('نام جدید دکمه را بفرست.')
        elif data=='owner_start_channel':
            set_owner_state(user.id,'start_button_channel',reset=True)
            await q.message.reply_text('لینک یا آیدی عمومی چنل Vargal را بفرست. برای حذف بنویس «حذف».')
        elif data=='owner_start_support':
            set_owner_state(user.id,'start_button_support',reset=True)
            await q.message.reply_text('آیدی عددی، @یوزرنیم یا «خودم» برای پشتیبانی را بفرست. برای غیرفعال‌کردن بنویس «حذف».')
        elif data=='owner_start_help':
            set_owner_state(user.id,'start_help_content',reset=True)
            await q.message.reply_text('پیام راهنما را با هر فرمتی (متن، عکس، فایل و...) بفرست. بعد از دریافت، تأیید یا «نه صبر کن» را انتخاب می‌کنی.')
        elif data=='owner_start_help_delete':
            with db() as c:
                c.execute("DELETE FROM settings WHERE key IN ('start_help_chat','start_help_message','start_help_text','start_help_media')")
            await edit_panel(q,'✅ محتوای راهنما حذف شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ تنظیم دکمه‌ها',callback_data='owner_start_buttons')]]))
        elif data=='owner_help_confirm':
            _,pl=owner_state(user.id)
            sc=int(pl.get('help_source_chat') or 0); sm=int(pl.get('help_source_message') or 0)
            if not sc or not sm:
                await safe_callback_answer(q,'پیام راهنما پیدا نشد.',show_alert=True); return
            with db() as c:
                c.execute("INSERT INTO settings(key,value) VALUES('start_help_chat',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(str(sc),))
                c.execute("INSERT INTO settings(key,value) VALUES('start_help_message',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(str(sm),))
                latest_text=str(pl.get('help_source_text') or '')
                c.execute("INSERT INTO settings(key,value) VALUES('start_help_text',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(latest_text,))
                c.execute("INSERT INTO settings(key,value) VALUES('start_help_media',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",('1' if pl.get('help_source_media') else '0',))
            create_local_backup(force=True)
            clear_owner_state(user.id)
            await edit_panel(q,'✅ محتوای راهنما ذخیره شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ تنظیم دکمه‌ها',callback_data='owner_start_buttons')]]))
        elif data=='owner_help_wait':
            await safe_callback_answer(q,'باشه؛ پیام را ویرایش کن و بعد دوباره «آره، ذخیره کن» را بزن.',show_alert=True)
        elif data=='owner_force_join':
            clear_owner_state(user.id)
            items=get_force_joins()
            lines=[f"• {html.escape(it.get('title') or str(it.get('chat_id')))} — <code>{it.get('chat_id')}</code>" for it in items]
            body='🔐 <b>جوین اجباری</b>\n'+(('\n'.join(lines)) if lines else 'هنوز کانال/گروهی ثبت نشده.')
            kb=InlineKeyboardMarkup([[InlineKeyboardButton('🗑 '+str(it.get('title') or it.get('chat_id'))[:35],callback_data=f'owner_fj_del_{it.get("chat_id")}')] for it in items])
            kb.inline_keyboard.extend([
                [InlineKeyboardButton('➕ افزودن با فوروارد/آیدی',callback_data='owner_fj_add')],
                [InlineKeyboardButton('📝 متن پیام جوین',callback_data='owner_fj_text')],
                [InlineKeyboardButton('🗑 پاک‌کردن همه',callback_data='owner_fj_clear')],
                [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]
            ])
            await edit_panel(q,body,kb,parse_mode='HTML')
        elif data.startswith('owner_fj_del_'):
            raw_id=data[len('owner_fj_del_'):]
            try: target_chat=int(raw_id)
            except ValueError: await safe_callback_answer(q,'شناسه نامعتبر است.',show_alert=True); return
            items=[it for it in get_force_joins() if int(it.get('chat_id') or 0)!=target_chat]
            save_force_joins(items)
            await edit_panel(q,'✅ مورد از جوین اجباری حذف شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_force_join')]]))
        elif data=='owner_fj_add':
            clear_owner_state(user.id); set_owner_state(user.id,'force_join_add',reset=True)
            await q.message.reply_text(
                'یکی از این‌ها را بفرست:\n'
                '1) پیام را از کانال/گروه فوروارد کن\n'
                '2) شناسه عددی چت (مثلاً -100123...)\n'
                '3) لینک دعوت\n'
                'ربات باید ادمین آن چنل/گروه باشد تا عضویت را چک کند.'
            )
        elif data=='owner_fj_text':
            clear_owner_state(user.id); set_owner_state(user.id,'force_join_text',reset=True)
            await q.message.reply_text('متن پیام جوین اجباری را بفرست.')
        elif data=='owner_fj_clear':
            save_force_joins([])
            await edit_panel(q,'همه موارد جوین اجباری پاک شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_force_join')]]))
        elif data=='owner_exclusive_dragon':
            clear_owner_state(user.id)
            set_owner_state(user.id,'exclusive_dragon_name',reset=True)
            await q.message.reply_text(
                '⭐ اژدهاسازی اختصاصی\n'
                'این اژدها وارد کاوش نمی‌شود و فقط با دادن/کد هدیه به بازیکن می‌رسد (از تخم).\n'
                'نام اژدها را بفرست.'
            )


        elif data=='owner_group_join_msg':
            clear_owner_state(user.id)
            set_owner_state(user.id,'group_join_msg',reset=True)
            await q.message.reply_text(
                'پیام عضویت گروه را بفرست.\n'
                'می‌تواند متن، عکس+کپشن، یا هر رسانه‌ای باشد.\n'
                'همان فرمت ذخیره و وقتی ربات به گروه اضافه شود ارسال می‌شود.\n'
                'برای بازگشت به پیش‌فرض بنویس: پیش‌فرض'
            )
        elif data=='owner_art_create':
            clear_owner_state(user.id)
            set_owner_state(user.id,'art_name',reset=True)
            await q.message.reply_text('🖼 ساخت آرت\nفقط نام آرت را بفرست.')
        elif data=='owner_art_send_all':
            with db() as c:
                saved=c.execute('SELECT id,name,drop_chance FROM art_templates WHERE active=1 AND COALESCE(exclusive,0)=0 ORDER BY id DESC').fetchall()
            if not saved:
                await edit_panel(q,'هنوز آرت فعالی ذخیره نشده.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]])); return
            body='📤 <b>ارسال آرت‌های ذخیره‌شده</b>\n'+'\n'.join(f'• {html.escape(str(a["name"]))} — شانس: {int(a["drop_chance"] or 0) or "عادی"}'+('%' if int(a["drop_chance"] or 0) else '') for a in saved)
            kb=InlineKeyboardMarkup([[InlineKeyboardButton('📤 ارسال همه',callback_data='owner_art_send_all_confirm')],[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]])
            await edit_panel(q,body,kb,parse_mode='HTML')
        elif data=='owner_art_send_all_confirm':
            with db() as c:
                saved=[dict(a) for a in c.execute('SELECT * FROM art_templates WHERE active=1 AND COALESCE(exclusive,0)=0 ORDER BY id DESC').fetchall()]
                groups=[int(g['chat_id']) for g in c.execute('SELECT chat_id FROM groups_seen WHERE active=1').fetchall()]
            sent=failed=0
            for art in saved:
                for chat_id in groups:
                    if int(art.get('drop_chance') or 0)>0 and random.randint(1,100)>int(art['drop_chance']):
                        continue
                    mid=await send_art_to_chat(context.bot,chat_id,art)
                    if mid: sent+=1
                    else: failed+=1
            await edit_panel(q,f'📤 ارسال آرت‌ها تمام شد.\nموفق: {sent} پیام\nناموفق: {failed} پیام',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_art_send_all')],[InlineKeyboardButton('⬅️ پنل مالک',callback_data='owner_home')]]),parse_mode='HTML')
        elif data=='owner_art_list':
            clear_owner_state(user.id)
            with db() as c:
                rows=c.execute('SELECT id,name,art_code,drop_chance,exclusive FROM art_templates WHERE active=1 ORDER BY id DESC').fetchall()
            if not rows:
                await edit_panel(q,'هنوز آرتی ذخیره نشده.',owner_keyboard(update.effective_user.id))
            else:
                buttons=[[InlineKeyboardButton(f'{"🎨 اختصاصی · " if int(r["exclusive"] or 0) else "🖼 "}{str(r["name"])[:22]} · {str(r["art_code"])[:18]}',callback_data=f'owner_art_item_{r["id"]}')] for r in rows]
                buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
                body='🗂 <b>آرت‌های ذخیره‌شده</b>\n'+'\n'.join(f'• {html.escape(str(r["name"]))} — {"اختصاصی" if int(r["exclusive"] or 0) else "عمومی"} — شانس: {int(r["drop_chance"] or 0) or "عادی"}'+('%' if int(r["drop_chance"] or 0) else '') for r in rows)
                await edit_panel(q,body,InlineKeyboardMarkup(buttons),parse_mode='HTML')
        elif data.startswith('owner_art_item_'):
            aid=int(data.rsplit('_',1)[1])
            with db() as c:
                r=c.execute('SELECT * FROM art_templates WHERE id=?',(aid,)).fetchone()
            if not r:
                await edit_panel(q,'آرت پیدا نشد.',owner_keyboard(update.effective_user.id))
            else:
                with db() as c:
                    owners=c.execute('SELECT o.user_id,p.username,p.display_name FROM art_owned o LEFT JOIN players p ON p.user_id=o.user_id WHERE o.art_id=? ORDER BY o.acquired_at DESC',(aid,)).fetchall()
                    owners_count=len(owners)
                owner_lines=[]
                for own in owners:
                    label=own['display_name'] or (('@'+own['username'].lstrip('@')) if own['username'] else str(own['user_id']))
                    owner_lines.append(f'<a href="tg://user?id={int(own["user_id"])}">{html.escape(label)}</a>')
                owner_text='\n'.join(owner_lines) if owner_lines else 'هنوز کسی این آرت را ندارد.'
                art_buttons=[]
                if not ('exclusive' in r.keys() and int(r['exclusive'] or 0)):
                    art_buttons.append([InlineKeyboardButton('📤 ارسال این آرت',callback_data=f'owner_art_send_{aid}')])
                art_buttons.extend([
                    [InlineKeyboardButton('✏️ تغییر',callback_data=f'owner_art_edit_{aid}')],
                    [InlineKeyboardButton('🗑 حذف',callback_data=f'owner_art_del_{aid}')],
                    [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_art_list')]
                ])
                kb=InlineKeyboardMarkup(art_buttons)
                cap=(f'<b>{html.escape(r["name"])}</b>\nکد ثابت: <code>{html.escape(str(r["art_code"] or "—"))}</code>\n'
                     f'شانس ظاهر شدن: {"عادی" if not int(r["drop_chance"] or 0) else str(int(r["drop_chance"]))+"%"}\n\n'
                     f'{html.escape((r["bio"] or "")[:550])}\n\n<b>تعداد دارندگان: {owners_count}</b>')
                try:
                    if r['photo']:
                        await reply_asset(q.message,r['photo'],caption=cap,parse_mode='HTML',reply_markup=kb)
                    else:
                        await edit_panel(q,cap,kb,parse_mode='HTML')
                except Exception:
                    await edit_panel(q,cap,kb,parse_mode='HTML')
                owner_chunks=[owner_lines[i:i+35] for i in range(0,len(owner_lines),35)]
                for index,chunk in enumerate(owner_chunks,1):
                    await q.message.reply_text(f'<b>دارندگان آرت ({index}/{len(owner_chunks)}):</b>\n'+'\n'.join(chunk),parse_mode='HTML')
                if not owner_chunks:
                    await q.message.reply_text('هنوز کسی این آرت را ندارد.')
        elif data.startswith('owner_art_send_'):
            aid=int(data.rsplit('_',1)[1])
            with db() as c:
                art=c.execute('SELECT * FROM art_templates WHERE id=? AND active=1',(aid,)).fetchone()
                groups=c.execute('SELECT chat_id FROM groups_seen WHERE active=1').fetchall()
            if not art:
                await safe_callback_answer(q,'این آرت فعال نیست.',show_alert=True)
            elif 'exclusive' in art.keys() and int(art['exclusive'] or 0):
                await safe_callback_answer(q,'این آرت اختصاصی است و فقط از طریق واگذاری مستقیم به بازیکن استفاده می‌شود.',show_alert=True)
            else:
                sent=0
                for gr in groups:
                    if int(art['drop_chance'] or 0)>0 and random.randint(1,100)>int(art['drop_chance']):
                        continue
                    if await send_art_to_chat(context.bot,int(gr['chat_id']),dict(art)): sent+=1
                await edit_panel(q,f'📤 آرت «{html.escape(art["name"])}» برای {sent} گروه ارسال شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشت به آرت',callback_data=f'owner_art_item_{aid}')],[InlineKeyboardButton('⬅️ لیست آرت‌ها',callback_data='owner_art_list')]]),parse_mode='HTML')
        elif data.startswith('owner_art_del_'):
            aid=int(data.rsplit('_',1)[1])
            with db() as c:
                c.execute('UPDATE art_templates SET active=0 WHERE id=?',(aid,))
            await edit_panel(q,'آرت حذف (غیرفعال) شد. دارندگان قبلی حفظ شدند.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ لیست',callback_data='owner_art_list')]]))
        elif data.startswith('owner_art_edit_'):
            aid=int(data.rsplit('_',1)[1])
            clear_owner_state(user.id)
            set_owner_state(user.id,'art_edit_name',art_id=aid,reset=True)
            await q.message.reply_text('نام جدید آرت را بفرست.')
        elif data=='owner_art_claim_text':
            clear_owner_state(user.id)
            current=get_setting('art_claim_prompt') or 'برای دریافت این آرت، دستور زیر را در پاسخ به همین پیام بفرست:'
            set_owner_state(user.id,'art_claim_text',reset=True)
            await edit_panel(q,
                '✏️ <b>تنظیم متن دریافت آرت</b>\n'
                f'متن فعلی: {html.escape(current)}\n\n'
                'متن جدید را در یک خط بفرست. دستور /dragon به‌صورت خودکار و قابل کپی بعد از متن قرار می‌گیرد.\n'
                'برای بازگشت به متن پیش‌فرض بنویس: پیش‌فرض',
                InlineKeyboardMarkup([[InlineKeyboardButton('❌ لغو',callback_data='owner_cancel')]]),parse_mode='HTML')
        elif data=='owner_art_random':
            clear_owner_state(user.id)
            sent = await dispatch_random_arts(context.bot)
            await edit_panel(q,f'🎲 ارسال رندوم آرت انجام شد: {sent} گروه.',owner_keyboard(update.effective_user.id))
        elif data=='owner_art_auto':
            clear_owner_state(user.id)
            with db() as c:
                row=c.execute("SELECT * FROM scheduled_content WHERE kind='art'").fetchone()
            en=int(row['enabled'] or 0) if row else 0
            hours=float(row['interval_hours'] or 24) if row else 24
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton('🟢 روشن', callback_data='owner_art_auto_on'),
                 InlineKeyboardButton('🔴 خاموش', callback_data='owner_art_auto_off')],
                [InlineKeyboardButton(f'⏱ تنظیم زمان ({hours:g}س)', callback_data='owner_art_auto_hours')],
                [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]
            ])
            await edit_panel(q,f'⏱ خودکار آرت\nوضعیت: {"روشن" if en else "خاموش"}\nفاصله: {hours:g} ساعت',kb)
        elif data=='owner_art_auto_on':
            with db() as c:
                c.execute("INSERT INTO scheduled_content(kind,interval_hours,enabled,last_sent) VALUES('art',24,1,0) ON CONFLICT(kind) DO UPDATE SET enabled=1")
            await edit_panel(q,'✅ خودکار آرت روشن شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️',callback_data='owner_art_auto')]]))
        elif data=='owner_art_auto_off':
            with db() as c:
                c.execute("UPDATE scheduled_content SET enabled=0 WHERE kind='art'")
            await edit_panel(q,'خاموش شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️',callback_data='owner_art_auto')]]))
        elif data=='owner_art_auto_hours':
            clear_owner_state(user.id); set_owner_state(user.id,'art_auto_hours',reset=True)
            await q.message.reply_text('فاصله ارسال خودکار آرت را به ساعت بفرست (مثلاً 24).')
        elif data=='owner_boss_random':
            clear_owner_state(user.id)
            sent = await dispatch_random_bosses(context.bot)
            await edit_panel(q,f'🎲 ارسال رندوم باس: {sent} گروه.',owner_keyboard(update.effective_user.id))
        elif data=='owner_boss_auto':
            clear_owner_state(user.id)
            with db() as c:
                row=c.execute("SELECT * FROM scheduled_content WHERE kind='boss'").fetchone()
            en=int(row['enabled'] or 0) if row else 0
            hours=float(row['interval_hours'] or 24) if row else 24
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton('🟢 روشن', callback_data='owner_boss_auto_on'),
                 InlineKeyboardButton('🔴 خاموش', callback_data='owner_boss_auto_off')],
                [InlineKeyboardButton(f'⏱ تنظیم زمان ({hours:g}س)', callback_data='owner_boss_auto_hours')],
                [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]
            ])
            await edit_panel(q,f'⏱ خودکار باس\nوضعیت: {"روشن" if en else "خاموش"}\nفاصله: {hours:g} ساعت',kb)
        elif data=='owner_boss_auto_on':
            with db() as c:
                c.execute("INSERT INTO scheduled_content(kind,interval_hours,enabled,last_sent) VALUES('boss',24,1,0) ON CONFLICT(kind) DO UPDATE SET enabled=1")
            await edit_panel(q,'✅ خودکار باس روشن شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️',callback_data='owner_boss_auto')]]))
        elif data=='owner_boss_auto_off':
            with db() as c:
                c.execute("UPDATE scheduled_content SET enabled=0 WHERE kind='boss'")
            await edit_panel(q,'خاموش شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️',callback_data='owner_boss_auto')]]))
        elif data=='owner_boss_auto_hours':
            clear_owner_state(user.id); set_owner_state(user.id,'boss_auto_hours',reset=True)
            await q.message.reply_text('فاصله ارسال خودکار باس را به ساعت بفرست.')


        elif data=='owner_egg_sell_cfg':
            clear_owner_state(user.id)
            lines=['🥚 <b>سقف فروش تخم (شانسی 0 تا این عدد)</b>']
            buttons=[]
            for key,label in [('common','معمولی Common'),('rare','نادر Rare'),('epic','اپیک Epic'),('legendary','لجندری Legendary')]:
                mx=egg_sell_max_for_rarity(key)
                lines.append(f'• {label}: 0 تا {mx:,}')
                buttons.append([InlineKeyboardButton(f'✏️ {label}', callback_data=f'owner_egg_sell_{key}')])
            buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
            await edit_panel(q, '\n'.join(lines), InlineKeyboardMarkup(buttons), parse_mode='HTML')
        elif data.startswith('owner_egg_sell_'):
            rarity=data[len('owner_egg_sell_'):]
            clear_owner_state(user.id)
            set_owner_state(user.id,'egg_sell_set',egg_rarity=rarity,reset=True)
            await q.message.reply_text(f'سقف سکه فروش تخم «{rarity}» را بفرست (مثلاً 300).\nبازیکن بین 0 تا این عدد شانسی می‌گیرد.')
        elif data=='owner_upgrade_cfg':
            clear_owner_state(user.id)
            base=get_setting('upgrade_base_cost') or '250'
            per=get_setting('upgrade_per_level') or '50'
            gmax=get_setting('upgrade_global_max_cost') or '0'
            text=(
                '⬆️ <b>هزینه ارتقا (پیش‌فرض کلی)</b>\n'
                f'پایه: {base}\nبه ازای هر سطح: {per}\n'
                f'سقف کلی (0=خاموش): {gmax}\n\n'
                'اژدهاهای ساخته‌شده اگر هنگام ساخت سقف هزینه داشته باشند همان را استفاده می‌کنند.'
            )
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton('✏️ پایه',callback_data='owner_upg_base'),InlineKeyboardButton('✏️ هر سطح',callback_data='owner_upg_per')],
                [InlineKeyboardButton('✏️ سقف کلی',callback_data='owner_upg_max')],
                [InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')]
            ])
            await edit_panel(q, text, kb, parse_mode='HTML')
        elif data=='owner_upg_base':
            set_owner_state(user.id,'upgrade_set_base',reset=True)
            await q.message.reply_text('عدد پایه ارتقا را بفرست (مثلاً 250).')
        elif data=='owner_upg_per':
            set_owner_state(user.id,'upgrade_set_per',reset=True)
            await q.message.reply_text('افزایش هزینه به ازای هر سطح را بفرست (مثلاً 50).')
        elif data=='owner_upg_max':
            set_owner_state(user.id,'upgrade_set_max',reset=True)
            await q.message.reply_text('سقف کلی هزینه ارتقا را بفرست (0 = بدون سقف فرمول قدیمی).')
        elif data.startswith('owner_shop_toggle_'):
            key=data[len('owner_shop_toggle_'):]
            if key not in WEAPON_CATALOG and key not in ('potion','energy'):
                await safe_callback_answer(q,'کالا پیدا نشد.',show_alert=True); return
            hidden=str(get_setting(f'shop_hidden_{key}') or '0')!='1'
            with db() as c: c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(f'shop_hidden_{key}','1' if hidden else '0'))
            await safe_callback_answer(q,'کالا از فروشگاه حذف شد.' if hidden else 'کالا دوباره نمایش داده می‌شود.')
            await edit_panel(q,'تنظیم فروشگاه ذخیره شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ تنظیم فروشگاه',callback_data='owner_shop_cfg')]]))
        elif data=='owner_shop_cfg':
            clear_owner_state(user.id)
            items=[('potion','معجون هیل کوچک',200),('energy','شارژ انرژی +500',150)] + [(key,meta['name'],meta['price']) for key,meta in WEAPON_CATALOG.items()]
            lines=['🏪 <b>تنظیم فروشگاه</b>']
            buttons=[]
            for key, def_label, def_price in items:
                label=shop_item_label(key, def_label)
                price=shop_item_price(key, def_price)
                lines.append(f'• {html.escape(label)} — <b>{price:,}</b> 🪙')
                buttons.append([InlineKeyboardButton(f'✏️ نام {label[:20]}',callback_data=f'owner_shop_label_{key}'),InlineKeyboardButton(f'💰 {price:,}',callback_data=f'owner_shop_price_{key}')])
                hidden=str(get_setting(f'shop_hidden_{key}') or '0')=='1'
                buttons.append([InlineKeyboardButton('▶️ نمایش در فروشگاه' if hidden else '⏸ حذف از فروشگاه',callback_data=f'owner_shop_toggle_{key}')])
                if key in WEAPON_CATALOG and WEAPON_CATALOG[key].get('slot')=='weapon':
                    buttons.append([InlineKeyboardButton('⚙️ قدرت/دقت/لول/دفاع/هزینه ارتقا',callback_data=f'owner_weapon_cfg_{key}')])
                if key=='black_magic':
                    buttons.append([InlineKeyboardButton('🌑 تنظیم ضربه‌ها و متن جادوی سیاه',callback_data='owner_black_magic_cfg')])
            buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_home')])
            await edit_panel(q, '\n'.join(lines), InlineKeyboardMarkup(buttons), parse_mode='HTML')
        elif data=='owner_black_magic_cfg':
            vals={'black_magic_hits':setting_int('black_magic_hits',3,1,20),'black_magic_damage_min':setting_int('black_magic_damage_min',20,1),'black_magic_damage_max':setting_int('black_magic_damage_max',70,1),'black_magic_interval':setting_int('black_magic_interval',3,1)}
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton(f'🔢 تعداد ضربه: {vals["black_magic_hits"]}',callback_data='owner_black_magic_hits')],
                [InlineKeyboardButton(f'کمترین دمیج: {vals["black_magic_damage_min"]}',callback_data='owner_black_magic_min'),InlineKeyboardButton(f'بیشترین دمیج: {vals["black_magic_damage_max"]}',callback_data='owner_black_magic_max')],
                [InlineKeyboardButton(f'⏱ فاصله پیام: {vals["black_magic_interval"]} ثانیه',callback_data='owner_black_magic_interval')],
                [InlineKeyboardButton('📝 تغییر متن پیام',callback_data='owner_black_magic_text')],
                [InlineKeyboardButton(f'🔓 سطح بازشدن: {setting_int("weapon_unlock_black_magic",25,1,2000)}',callback_data='owner_black_magic_level')],
                [InlineKeyboardButton('⬅️ تنظیم فروشگاه',callback_data='owner_shop_cfg')]
            ])
            await edit_panel(q,'🌑 <b>تنظیم جادوی سیاه</b>\n\nفرمول متن: اسم_حریف ، دمیج وارد شده: دمیج ، جان_فعلی ، جان_کل',kb,parse_mode='HTML')
        elif data.startswith('owner_black_magic_'):
            field=data[len('owner_black_magic_'):]
            flow_map={'hits':'black_magic_hits','min':'black_magic_damage_min','max':'black_magic_damage_max','interval':'black_magic_interval','text':'black_magic_text','level':'weapon_unlock_black_magic'}
            if field not in flow_map: await safe_callback_answer(q,'تنظیم نامعتبر است.',show_alert=True); return
            set_owner_state(user.id,'black_magic_cfg_'+field,reset=True)
            await q.message.reply_text('متن پیام را بفرست؛ برای عددها فقط عدد صحیح بفرست. برای متن از اسم_حریف، مقدار_دمیج، جان_فعلی و جان_کل استفاده کن.')
        elif data.startswith('owner_weapon_cfg_'):
            key=data[len('owner_weapon_cfg_'):]; meta=weapon_meta(key)
            if not meta:
                await safe_callback_answer(q,'سلاح پیدا نشد.',show_alert=True); return
            weapon_rows=[
                [InlineKeyboardButton('✏️ نام',callback_data=f'owner_weapon_field_name_{key}')],
                [InlineKeyboardButton('💥 قدرت %',callback_data=f'owner_weapon_field_damage_{key}'),InlineKeyboardButton('🎯 دقت %',callback_data=f'owner_weapon_field_hit_{key}')],
                [InlineKeyboardButton('🔓 سطح بازشدن',callback_data=f'owner_weapon_field_level_{key}'),InlineKeyboardButton('🛡 دفاع',callback_data=f'owner_weapon_field_guard_{key}')],
                [InlineKeyboardButton(f'⬆️ هزینه ارتقا ({weapon_upgrade_cost(key,1):,})',callback_data=f'owner_weapon_field_cost_{key}')],
                [InlineKeyboardButton(f'🏁 تعیین سقف لول ({meta["max_level"]})',callback_data=f'owner_weapon_field_max_{key}')]
            ]
            if key in ('wood_bow','ice_bow','fire_bow'):
                weapon_rows.append([InlineKeyboardButton('🏹 قیمت هر تیر',callback_data=f'owner_weapon_field_arrowprice_{key}'),InlineKeyboardButton('📦 هزینه ظرفیت',callback_data=f'owner_weapon_field_capacitycost_{key}')])
            if key=='ice_bow':
                weapon_rows.extend([[InlineKeyboardButton('❄️ زمان فریز',callback_data='owner_ice_freeze'),InlineKeyboardButton('⏳ مدت اثر کول‌داون',callback_data='owner_ice_debuff')],[InlineKeyboardButton('➕ ثانیه کول‌داون',callback_data='owner_ice_bonus')],[InlineKeyboardButton('📝 متن اصابت یخ',callback_data='owner_ice_hit_text'),InlineKeyboardButton('📝 متن زمان فریز',callback_data='owner_ice_block_text')]])
            weapon_rows.extend([[InlineKeyboardButton('📝 متن ارتقا',callback_data=f'owner_weapon_field_text_{key}')],[InlineKeyboardButton('📝 متن ضربه',callback_data=f'owner_weapon_field_hittext_{key}')],[InlineKeyboardButton('💰 قیمت فروشگاه',callback_data=f'owner_shop_price_{key}')],[InlineKeyboardButton('⬅️ تنظیم فروشگاه',callback_data='owner_shop_cfg')]])
            kb=InlineKeyboardMarkup(weapon_rows)
            await edit_panel(q,f'⚙️ <b>{html.escape(meta["name"])}</b>\nقدرت: {meta["damage"]*100:g}% | دقت: {meta["hit"]}% | سطح بازشدن: {meta["level"]} | دفاع: {meta.get("guard",0)}\nحداکثر لول: {meta['max_level']}',kb,parse_mode='HTML')
        elif data in ('owner_ice_freeze','owner_ice_debuff','owner_ice_bonus','owner_ice_hit_text','owner_ice_block_text'):
            field={'owner_ice_freeze':'ice_freeze_seconds','owner_ice_debuff':'ice_debuff_minutes','owner_ice_bonus':'ice_cooldown_bonus','owner_ice_hit_text':'ice_hit_text','owner_ice_block_text':'ice_block_text'}[data]
            set_owner_state(user.id,'weapon_cfg_global_'+field,reset=True)
            if field in ('ice_hit_text','ice_block_text'):
                await q.message.reply_text('متن جدید را بفرست. فرمول‌ها: اسم_مهاجم، اسم_حریف، مدت_فریز. برای پیام فریز، متن دلخواه را کامل بنویس.')
            else:
                current=setting_int(field,{'ice_freeze_seconds':5,'ice_debuff_minutes':1,'ice_cooldown_bonus':5}[field],0)
                await q.message.reply_text(f'مقدار فعلی: {current}. مقدار جدید را به عدد بفرست.')
        elif data.startswith('owner_weapon_field_'):
            field,key=data[len('owner_weapon_field_'):].split('_',1)
            if field not in ('name','damage','hit','level','guard','cost','max','arrowprice','capacitycost','text','hittext') or key not in WEAPON_CATALOG:
                await safe_callback_answer(q,'تنظیم نامعتبر است.',show_alert=True); return
            set_owner_state(user.id,'weapon_cfg_'+field,weapon_item=key,reset=True)
            prompts={'name':'نام جدید وسیله را بفرست.','damage':'قدرت اضافه را به درصد بفرست (مثلاً 22).','hit':'دقت پایه را از 1 تا 99 بفرست.','level':'سطح لازم برای بازشدن را از 1 تا 2000 بفرست.','guard':'دفاع را از 0 تا 100 بفرست.','cost':'هزینه پایه ارتقا به ازای هر لول را بفرست.','max':'حداکثر لول این سلاح را از 1 تا 1000 بفرست.','arrowprice':'قیمت هر تیر را به سکه بفرست.','capacitycost':'هزینه افزایش یک واحد ظرفیت را بفرست.','text':'متن کامل صفحه ارتقای این سلاح را بفرست؛ لغو برای پاک‌کردن متن سفارشی.','hittext':'متن اختصاصی هنگام برخورد سلاح را بفرست؛ لغو برای پاک‌کردن متن سفارشی.'}
            await q.message.reply_text(prompts[field]+'\nتغییر فوراً ذخیره و اعمال می‌شود؛ برای لغو «لغو» بنویس.')
        elif data.startswith('owner_shop_label_'):
            key=data[len('owner_shop_label_'):]
            clear_owner_state(user.id)
            set_owner_state(user.id,'shop_set_label',shop_item=key,reset=True)
            await q.message.reply_text(f'نام نمایشی کالای «{key}» را بفرست.')
        elif data.startswith('owner_shop_price_'):
            key=data[len('owner_shop_price_'):]
            clear_owner_state(user.id)
            set_owner_state(user.id,'shop_set_price',shop_item=key,reset=True)
            await q.message.reply_text(f'قیمت سکه برای «{key}» را بفرست (عدد).')
        elif data.startswith('owner_take_dragon_'):
            rest=data[len('owner_take_dragon_'):]
            try:
                uid_s, key = rest.split('_', 1)
                tid=int(uid_s)
            except Exception:
                await q.message.reply_text('شناسه نامعتبر.'); 
                return
            with db() as c:
                c.execute('DELETE FROM dragon_owned WHERE user_id=? AND dragon_key=?',(tid,key))
                c.execute('DELETE FROM user_eggs WHERE user_id=? AND dragon_key=? AND hatched=0',(tid,key))
                row=c.execute('SELECT * FROM players WHERE user_id=?',(tid,)).fetchone()
                other=None
                if row and row['dragon_key']==key:
                    other=c.execute("SELECT * FROM dragon_owned WHERE user_id=? AND stage IN ('baby','adult') ORDER BY is_active DESC,level DESC LIMIT 1",(tid,)).fetchone()
                    if other:
                        c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?',(tid,))
                        c.execute('UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?',(tid,other['dragon_key'],other['stage']))
                    else:
                        c.execute("UPDATE players SET has_dragon=0,dragon_key='',dragon_name='',dragon_stage='',power=0,hp=0,max_hp=0,egg_key=CASE WHEN egg_key=? THEN '' ELSE egg_key END,egg_until=CASE WHEN egg_key=? THEN 0 ELSE egg_until END WHERE user_id=?",(key,key,tid))
                c.execute('INSERT INTO owner_audit(owner_id,action,target_id,details,created_at) VALUES(?,?,?,?,?)',(user.id,'take_dragon',tid,key,int(time.time())))
            if other: sync_active_to_player(tid, other)
            create_local_backup(force=True)
            await edit_panel(q,f'✅ اژدها از کاربر {tid} گرفته شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data='owner_custom_manage_'+key)]]))
        elif data=='owner_cancel':
            # Dropping the persisted wizard state prevents any later input from continuing an old step.
            clear_owner_state(user.id)
            await edit_panel(q,'❌ عملیات لغو شد؛ مراحل قبلی پاک شدند.',owner_keyboard(update.effective_user.id))

        else:
            await edit_panel(q,'این دکمه قدیمی یا نامعتبر است؛ پنل مالک را دوباره باز کن.',owner_keyboard(update.effective_user.id))
        return
    if data == 'start_help':
        # Acknowledge immediately; Telegram callback queries expire while slow copy operations run.
        try: await safe_callback_answer(q,)
        except Exception: pass
        sc=get_setting('start_help_chat'); sm=get_setting('start_help_message')
        latest_help=get_setting('start_help_text') or ''
        help_is_media=get_setting('start_help_media')=='1'
        if latest_help.strip() and not help_is_media:
            try:
                await q.message.reply_text(latest_help)
                return
            except Exception as exc:
                log.warning('Latest saved text guide could not be sent: %s',exc)
        if sc and sm:
            try:
                await context.bot.copy_message(chat_id=q.message.chat_id,from_chat_id=int(sc),message_id=int(sm))
                return
            except Exception as exc:
                log.warning('Saved private help message could not be copied; using current guide: %s',exc)
        fallback_text=latest_help if latest_help.strip() else HELP_TEXT
        try:
            # Plain-text snapshot is kept so a broken/deleted source message never
            # silently sends an obsolete built-in guide to newer accounts.
            await q.message.reply_text(fallback_text,parse_mode='HTML' if fallback_text==HELP_TEXT else None)
        except Exception as exc:
            log.warning('Saved private help fallback could not be sent: %s',exc)
            try: await context.bot.send_message(chat_id=q.message.chat_id,text=re.sub(r'<[^>]+>','',fallback_text))
            except Exception: pass
        return
    if data == 'start_support':
        await safe_callback_answer(q)
        support_rows=[]
        if OWNER_ID:
            support_rows.append([InlineKeyboardButton('🛟 پشتیبانی | مالک اصلی',url=f'tg://user?id={int(OWNER_ID)}')])
        support_rows.append([InlineKeyboardButton('🛟 پشتیبانی | 8499094773',url='tg://user?id=8499094773')])
        support_rows.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data='start_menu')])
        await edit_panel(q,'🛟 <b>ارتباط با پشتیبانی</b>\nیکی از راه‌های زیر را انتخاب کن:',InlineKeyboardMarkup(support_rows),parse_mode='HTML')
        return
    if data == 'start_menu':
        await safe_callback_answer(q)
        welcome=get_setting('start_private_text') or WELCOME_TEXT
        await edit_panel(q,welcome,start_menu_buttons())
        return
    if data == 'force_join_check':
        items = get_force_joins()
        missing = []
        for it in items:
            cid = it.get('chat_id')
            if cid is None:
                continue
            if not await check_member(context.bot, user.id, cid):
                missing.append(it)
        if missing:
            await safe_callback_answer(q,'هنوز در همه کانال/گروه‌ها عضو نیستی.', show_alert=True)
            return
        await safe_callback_answer(q,'عضویت تأیید شد.')
        try:
            await q.edit_message_text('✅ عضویت تأیید شد. حالا /start را بفرست.')
        except Exception:
            await q.message.reply_text('✅ عضویت تأیید شد. حالا /start را بفرست.')
        return
    if data == 'fj_noop':
        await safe_callback_answer(q,'از دکمه لینک‌دار وارد کانال شو.', show_alert=False)
        return
    if data.startswith('squad_join_no_') or data.startswith('squad_join_'):
        await safe_callback_answer(q,'این دعوت قدیمی است؛ از رییس قبیله بخواه دعوت تازه بفرستد.',show_alert=True)
        return
    if data.startswith('peace_yes_') or data.startswith('peace_no_'):
        parts=data.split('_')
        if data.startswith('peace_no_'):
            if len(parts)>=4:
                a_id,b_id=int(parts[2]),int(parts[3])
                if user.id not in (a_id,b_id):
                    await safe_callback_answer(q,'این درخواست برای شما نیست.',show_alert=False); return
                await safe_callback_answer(q,)
                try: await q.edit_message_text('❌ پیمان دوستی رد شد.')
                except Exception: pass
            return
        # peace_yes_aid_bid_amount_days
        if len(parts)>=6:
            a_id,b_id,amount,days=int(parts[2]),int(parts[3]),int(parts[4]),int(parts[5])
            if user.id != b_id:
                await safe_callback_answer(q,'فقط طرف مقابل می‌تواند قبول کند.',show_alert=True); return
            await safe_callback_answer(q,)
            now=int(time.time())
            with db() as c:
                c.execute('INSERT INTO peaces(user_a,user_b,penalty,expires_at,active,created_at) VALUES(?,?,?,?,1,?)',
                          (a_id,b_id,amount,now+days*86400,now))
            try:
                await q.edit_message_text(
                    f'✅ <b>پیمان دوستی برقرار شد</b>\n'
                    f'بین بازیکنان\n'
                    f'مهلت تموم شدن : <b>{days}</b> روز\n'
                    f'جریمه بهم زدن پیمان : <b>{amount:,}</b> سکه\n'
                    f'حواستون باشه بهم دیگه حمله نکنید.',
                    parse_mode='HTML')
            except Exception: pass
        return
    if data.startswith('u:'):
        try: _,owner_id,action=data.split(':',2); owner_id=int(owner_id)
        except Exception: await safe_callback_answer(q,'دکمه نامعتبر است.',show_alert=False); return
        if owner_id!=user.id:
            await safe_callback_answer(q,'⛔ پنل اژدها برای شما نیست.',show_alert=False); return
        p=player_for(user)
        if action=='leaderboard':
            await edit_panel(q,'🏆 <b>تالار برترین‌های قلمرو</b>\n<blockquote>10 فرمانروای برتر را در سه دسته ببین!</blockquote>',leaderboard_keyboard(user.id),parse_mode='HTML')
        elif action.startswith('rank_scope_'):
            scope=action.split('_')[-1]
            context.user_data['rank_scope']=scope
            await edit_panel(q,f'🏆 محدوده: <b>{"جهانی" if scope=="global" else "این گروه"}</b>\nدسته را انتخاب کن.',leaderboard_keyboard(user.id,scope),parse_mode='HTML')
        elif action.startswith('rank_'):
            kind=action[5:]
            scope=context.user_data.get('rank_scope','global')
            if kind not in ('level','coins','rarity','power'):
                await edit_panel(q,'دسته‌بندی نامعتبر است.',leaderboard_keyboard(user.id,scope))
            else:
                await edit_panel(q,leaderboard_text(kind, chat_id=q.message.chat_id, scope=scope),leaderboard_keyboard(user.id,scope),parse_mode='HTML')
        elif action=='bank':
            context.user_data.pop('bank_action',None)
            await edit_panel_asset(q,f"🏦 <b>خزانه شخصی</b>\n<b>از پولت محافظت میکنیم</b>\n\n<b>صندوقچه چوبی</b>\nنمی‌تونن سکه‌های تو خزانه رو به غارت ببرن.\nموجودی کیسه پول: <b>{p['coins']:,} 🪙</b>\nموجودی صندوقچه: <b>{p['bank']:,} 🪙</b>\n\nبرای گذاشتن یا برداشتن انتخاب کن:",bank_keyboard(user.id),'bank',parse_mode='HTML')
        elif action in ('bank_deposit','bank_withdraw'):
            context.user_data['bank_action']=action
            verb='گذاشتن تو صندوقچه' if action=='bank_deposit' else 'برداشتن از صندوقچه'
            await edit_panel(q,f'✍️ مقدار سکه برای {verb} را در پیام بعدی بفرست.\nبرای انتقال تمام موجودی کیف پول، «همه» بنویس.\n<blockquote>عدد را در پاسخ به همین پیام بفرست.</blockquote>',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'bank'))]]),parse_mode='HTML')
            context.user_data['bank_prompt_message_id']=q.message.message_id
            context.user_data['bank_prompt_chat_id']=q.message.chat_id
        elif action.startswith('bank_put_'):
            pct=int(action.rsplit('_',1)[1]); amount=p['coins']*pct//100
            if amount<=0: await edit_panel(q,'موجودی کیسه پول برای این گذاشتن کافی نیست.',bank_keyboard(user.id))
            else:
                with db() as c: c.execute('UPDATE players SET coins=coins-?,bank=bank+? WHERE user_id=? AND coins>=?',(amount,amount,user.id,amount))
                fresh=player_for(user); await edit_panel(q,f'✅ گذاشتن {pct}% انجام شد: <b>{amount:,}</b> 🪙\n💰 کیسه پول: {fresh["coins"]:,} | 🔐 صندوقچه: {fresh["bank"]:,}',bank_keyboard(user.id),parse_mode='HTML')
        elif action.startswith('bank_take_'):
            pct=int(action.rsplit('_',1)[1])
            amount=p['bank']*pct//100
            if amount<=0: await edit_panel(q,'موجودی صندوقچه برای این برداشت کافی نیست.',bank_keyboard(user.id))
            else:
                with db() as c:
                    c.execute('UPDATE players SET bank=bank-?,coins=coins+? WHERE user_id=? AND bank>=?',(amount,amount,user.id,amount))
                fresh=player_for(user)
                await edit_panel(q,f'✅ برداشتن {pct}% انجام شد: <b>{amount:,}</b> 🪙\n💰 کیسه پول: {fresh["coins"]:,} | 🔐 صندوقچه: {fresh["bank"]:,}',bank_keyboard(user.id),parse_mode='HTML')
        elif action=='arts':
            context.user_data.pop('art_sell_owned',None)
            context.user_data.pop('art_sell_prompt_message_id',None)
            context.user_data.pop('art_sell_prompt_chat_id',None)
            await open_art_home(q.message, user.id, q=q)
        elif action.startswith('art_mine_'):
            await show_my_arts(q.message, user.id, int(action.rsplit('_',1)[1]), q=q)
        elif action.startswith('art_market_'):
            await show_art_market(q.message, user.id, int(action.rsplit('_',1)[1]), q=q)
        elif action=='art_my_sell':
            await show_my_art_listings(q.message, user.id, q=q)
        elif action.startswith('art_view_'):
            await show_art_item_new_message(q, user.id, int(action.rsplit('_',1)[1]))
        elif action.startswith('art_profile_'):
            aid=int(action.rsplit('_',1)[1])
            if set_profile_art(user.id, aid):
                await safe_callback_answer(q,'آرت پروفایل تنظیم شد.', show_alert=False)
                await edit_panel(q,'✅ این آرت به‌عنوان تصویر پروفایل آمار تنظیم شد.', InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ آرت‌ها',callback_data=user_cb(user.id,'arts'))]]))
            else:
                await safe_callback_answer(q,'این آرت مال تو نیست.', show_alert=True)
        elif action.startswith('art_sell_'):
            oid=int(action.rsplit('_',1)[1])
            context.user_data['art_sell_owned']=oid
            await edit_panel(q,'<b>چقدر می‌خوای بفروشیش؟</b>\nمثال : <code>1000</code>', InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ لغو',callback_data=user_cb(user.id,'arts'))]]),parse_mode='HTML')
            context.user_data['art_sell_prompt_message_id']=q.message.message_id
            context.user_data['art_sell_prompt_chat_id']=q.message.chat_id
        elif action.startswith('art_unsell_'):
            oid=int(action.rsplit('_',1)[1])
            with db() as c:
                c.execute('DELETE FROM art_market WHERE art_owned_id=? AND seller_id=?',(oid,user.id))
            await edit_panel(q,'✅ فروش لغو شد.', InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ آرت‌ها',callback_data=user_cb(user.id,'arts'))]]))
        elif action.startswith('art_listitem_'):
            mid=int(action.rsplit('_',1)[1])
            with db() as c:
                r=c.execute('SELECT m.*, a.name, a.photo, a.bio FROM art_market m JOIN art_templates a ON a.id=m.art_id WHERE m.id=? AND m.seller_id=?',(mid,user.id)).fetchone()
            if not r:
                await edit_panel(q,'مورد پیدا نشد.',back_keyboard(user.id))
            else:
                cap='<b>'+html.escape(r["name"])+'</b>\n\n'+html.escape(r["bio"] or '')+'\n\n💰 قیمت: <b>'+f'{int(r["price"]):,}'+'</b> سکه'
                kb=InlineKeyboardMarkup([[InlineKeyboardButton('✏️ تغییر قیمت',callback_data=user_cb(user.id,f'art_sell_{r["art_owned_id"]}'))],[InlineKeyboardButton('❌ لغو فروش',callback_data=user_cb(user.id,f'art_unsell_{r["art_owned_id"]}'))],[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'art_my_sell'))]])
                try:
                    if r['photo']:
                        await reply_asset(q.message,r['photo'],caption=cap,parse_mode='HTML',reply_markup=kb)
                    else:
                        await q.message.reply_text(cap, parse_mode='HTML', reply_markup=kb)
                except Exception:
                    await edit_panel(q,cap,kb,parse_mode='HTML')
        elif action.startswith('art_buyview_'):
            mid=int(action.rsplit('_',1)[1])
            with db() as c:
                r=c.execute('SELECT m.*, a.name, a.photo, a.bio FROM art_market m JOIN art_templates a ON a.id=m.art_id WHERE m.id=?',(mid,)).fetchone()
            if not r:
                await edit_panel(q,'این آگهی دیگر نیست.', InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازار',callback_data=user_cb(user.id,'art_market_0'))]]))
            else:
                cap='<b>'+html.escape(r["name"])+'</b>\n\n'+html.escape(r["bio"] or '')+'\n\n💰 قیمت: <b>'+f'{int(r["price"]):,}'+'</b> سکه'
                kb=InlineKeyboardMarkup([
                    [InlineKeyboardButton(f'✅ خرید {int(r["price"]):,}🪙', callback_data=user_cb(user.id,f'art_buy_{mid}'))],
                    [InlineKeyboardButton('⬅️ بازار',callback_data=user_cb(user.id,'art_market_0'))]
                ])
                try:
                    if r['photo']: await reply_asset(q.message,r['photo'],caption=cap,parse_mode='HTML',reply_markup=kb)
                    else: await q.message.reply_text(cap, parse_mode='HTML', reply_markup=kb)
                except Exception:
                    await edit_panel(q,cap,kb,parse_mode='HTML')
        elif action.startswith('art_buy_'):
            mid=int(action.rsplit('_',1)[1])
            seller_notify=None
            aname='آرت'
            ok=False
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                listing=c.execute('SELECT * FROM art_market WHERE id=?',(mid,)).fetchone()
                if not listing:
                    await safe_callback_answer(q,'این آگهی دیگر موجود نیست.', show_alert=True)
                elif int(listing['seller_id'])==user.id:
                    await safe_callback_answer(q,'نمی‌توانی آرت خودت را بخری.', show_alert=True)
                elif c.execute('SELECT 1 FROM art_owned WHERE user_id=? AND art_id=?',(user.id,listing['art_id'])).fetchone():
                    await safe_callback_answer(q,'این آرت رو از قبل داری؛ آرت تکراری قابل خرید نیست.',show_alert=True)
                elif int(c.execute('SELECT COUNT(*) FROM art_owned WHERE user_id=?',(user.id,)).fetchone()[0])>=100:
                    await safe_callback_answer(q,'ظرفیت کالکشن آرتت پر شده؛ حداکثر 100 آرت می‌توانی داشته باشی.',show_alert=True)
                else:
                    price=int(listing['price'])
                    buyer=c.execute('SELECT coins FROM players WHERE user_id=?',(user.id,)).fetchone()
                    if not buyer or int(buyer['coins'])<price:
                        await safe_callback_answer(q,f'سکه کافی نیست. نیاز: {price:,}', show_alert=True)
                    else:
                        charged=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(price,user.id,price)).rowcount
                        if not charged:
                            await safe_callback_answer(q,'سکه کافی نیست یا موجودی تغییر کرده؛ دوباره امتحان کن.',show_alert=True)
                        else:
                            c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(price,listing['seller_id']))
                            moved=c.execute('UPDATE art_owned SET user_id=? WHERE id=? AND user_id=?',(user.id,listing['art_owned_id'],listing['seller_id'])).rowcount
                            if not moved:
                                c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(price,user.id))
                                c.execute('UPDATE players SET coins=coins-? WHERE user_id=?',(price,listing['seller_id']))
                                await safe_callback_answer(q,'این آگهی هم‌زمان تغییر کرد؛ دوباره بازار رو باز کن.',show_alert=True)
                            else:
                                c.execute('DELETE FROM art_market WHERE id=?',(mid,))
                                c.execute('DELETE FROM player_profile_art WHERE user_id=? AND art_id=?',(listing['seller_id'],listing['art_id']))
                                art=c.execute('SELECT name,photo FROM art_templates WHERE id=?',(listing['art_id'],)).fetchone()
                                aname=art['name'] if art else 'آرت'
                                seller_notify=(int(listing['seller_id']), aname, price)
                                ok=True
            if ok:
                done = f'✅ آرت <b>{html.escape(aname)}</b> خریداری شد و به «آرت من» اضافه شد.'
                kb = InlineKeyboardMarkup([
                    [InlineKeyboardButton('🖼 آرت‌های من', callback_data=user_cb(user.id,'art_mine_0'))],
                    [InlineKeyboardButton('🏪 بازار', callback_data=user_cb(user.id,'art_market_0'))]
                ])
                try:
                    if q.message.photo:
                        await q.edit_message_caption(caption=done, parse_mode='HTML', reply_markup=kb)
                    else:
                        await q.edit_message_text(done, parse_mode='HTML', reply_markup=kb)
                except Exception:
                    await edit_panel(q, done, kb, parse_mode='HTML')
                if seller_notify:
                    sid, nm, price = seller_notify
                    try:
                        await context.bot.send_message(sid, f'<b>آرت {html.escape(nm)} فروخته شد</b>\n{price:,} سکه به موجودیت اضافه شد', parse_mode='HTML')
                    except Exception:
                        pass
        
        elif action=='home':
            context.user_data.pop('bank_action',None)
            await edit_panel(q,'🐉 <b>پنل اژدها</b>\n'+player_profile_html(user,p),main_keyboard(user.id),parse_mode='HTML')
        elif action=='explore': await show_explore_options(q,user.id)
        elif action.startswith('explore_'): await begin_explore(q.message,user,context,action.split('_',1)[1],q=q)
        elif action.startswith('explore_convert_'):
            bits=action.split('_')
            # explore_convert_{key}_{cost}
            if len(bits)>=4:
                egg_key='_'.join(bits[2:-1]); base_cost=int(bits[-1]) if bits[-1].isdigit() else 50
                refund=max(10, int(base_cost * random.uniform(0.35, 0.55)))
                update_player(user.id, coins=player_for(user)['coins']+refund)
                await edit_panel(q, f'🪙 تخم به سکه تبدیل شد و {refund:,} سکه گرفتی.', back_keyboard(user.id))
            else:
                await edit_panel(q,'عملیات نامعتبر.',back_keyboard(user.id))
        elif action.startswith('boss_keep_'):
            # Keep PREVIOUS boss; discard the newly killed one
            eid = int(action.rsplit('_', 1)[1])
            raw = get_setting(f'boss_choice_{user.id}_{eid}')
            prev_name = 'باس قبلی'
            new_name = 'باس جدید'
            with db() as c:
                if raw:
                    try:
                        data = json.loads(raw)
                        prev_id = int(data.get('prev_id') or 0)
                        new_id = int(data.get('new_id') or 0)
                        prev_name = data.get('prev_name') or prev_name
                        new_name = data.get('new_name') or new_name
                        c.execute('UPDATE player_bosses SET active=0 WHERE owner_id=?', (user.id,))
                        if prev_id:
                            c.execute('UPDATE player_bosses SET active=1 WHERE id=? AND owner_id=?', (prev_id, user.id))
                        # if no previous boss, keep the new one
                        elif new_id:
                            c.execute('UPDATE player_bosses SET active=1 WHERE id=? AND owner_id=?', (new_id, user.id))
                    except Exception:
                        pass
                c.execute('DELETE FROM settings WHERE key=?', (f'boss_choice_{user.id}_{eid}',))
            if raw and prev_name and prev_name != 'باس قبلی':
                await edit_panel(q, f'🛡 <b>{html.escape(user.full_name)}</b> باس قبلی را نگه داشت: <b>{html.escape(prev_name)}</b>', back_keyboard(user.id), parse_mode='HTML')
            else:
                await edit_panel(q, f'🛡 <b>{html.escape(user.full_name)}</b> باس فعال خود را حفظ کرد.', back_keyboard(user.id), parse_mode='HTML')
        elif action.startswith('boss_swap_'):
            # Take NEW boss; previous stays inactive
            eid = int(action.rsplit('_', 1)[1])
            raw = get_setting(f'boss_choice_{user.id}_{eid}')
            new_name = 'باس جدید'
            with db() as c:
                if raw:
                    try:
                        data = json.loads(raw)
                        new_id = int(data.get('new_id') or 0)
                        new_name = data.get('new_name') or new_name
                        c.execute('UPDATE player_bosses SET active=0 WHERE owner_id=?', (user.id,))
                        if new_id:
                            c.execute('UPDATE player_bosses SET active=1 WHERE id=? AND owner_id=?', (new_id, user.id))
                    except Exception:
                        pass
                c.execute('DELETE FROM settings WHERE key=?', (f'boss_choice_{user.id}_{eid}',))
            await edit_panel(q, f'🔄 <b>{html.escape(user.full_name)}</b> باس جدید را گرفت: <b>{html.escape(new_name)}</b>', back_keyboard(user.id), parse_mode='HTML')
        elif action=='profile':
            # dragon_owned is the durable ownership ledger; repair stale legacy flags first.
            fresh=ensure_battle_dragon(user.id) or player_for(user)
            if not can_battle_dragon(fresh):
                await edit_panel(q,'این بخش در دسترس نیست',back_keyboard(user.id))
            else:
                await edit_dragon_profile(q,user,fresh)
        elif action=='ring': await show_ring(q.message,user.id,p,q=q,show_back=True)
        elif action.startswith('ring_'):
            stat=action[5:]
            fresh=player_for(user)
            ring_e, ring_cap, _ = ensure_ring_state(user.id)
            notice = ''
            if stat=='capacity':
                cost=ring_capacity_cost(ring_cap)
                if int(fresh.get('coins',0))<cost:
                    notice=f'⚠️ برای افزایش ظرفیت به {cost:,} سکه نیاز داری.'
                else:
                    new_cap=ring_cap+300
                    with db() as c:
                        c.execute('UPDATE players SET coins=coins-?, ring_capacity=?, ring_energy=MIN(ring_energy+300,?), ring_updated=? WHERE user_id=? AND coins>=?',
                                  (cost, new_cap, new_cap, int(time.time()), user.id, cost))
                    notice=f'✨ ظرفیت رینگ 300 واحد افزایش یافت → سقف جدید: {new_cap:,}'
            elif stat == 'health':
                cost = 10
                if ring_e < cost:
                    notice='⚠️ برای ارتقا انرژی کافی نداری.'
                else:
                    gain = random.randint(8, 12)
                    with db() as c:
                        try:
                            c.execute('ALTER TABLE players ADD COLUMN health_lv INTEGER NOT NULL DEFAULT 0')
                        except Exception:
                            pass
                        c.execute('BEGIN IMMEDIATE')
                        spent=c.execute('UPDATE players SET ring_energy=ring_energy-?, ring_updated=? WHERE user_id=? AND ring_energy>=?',
                                        (cost,int(time.time()),user.id,cost)).rowcount
                        if spent:
                            c.execute('UPDATE players SET health_lv=COALESCE(health_lv,0)+1, max_hp=max_hp+?, hp=MIN(max_hp+?,hp+?) WHERE user_id=?',
                                      (gain,gain,gain,user.id))
                            c.execute('UPDATE dragon_owned SET max_hp=max_hp+?, hp=MIN(max_hp+?,hp+?) WHERE user_id=? AND is_active=1',
                                      (gain,gain,gain,user.id))
                    if spent: notice=f'✨ سلامت اژدها ارتقا یافت! جان +{gain}'
                    else: notice='⚠️ انرژی کافی برای ارتقا نداری.'
            elif stat in ('agility','flame','skin'):
                field={'agility':'agility','flame':'flame','skin':'dragon_skin'}[stat]
                lvl=int(fresh.get(field,0)); cost=ring_upgrade_cost(lvl)
                if ring_e<cost:
                    notice='⚠️ برای ارتقا انرژی کافی نداری.'
                else:
                    with db() as c:
                        c.execute('BEGIN IMMEDIATE')
                        spent=c.execute(f'UPDATE players SET {field}={field}+1, ring_energy=ring_energy-?, ring_updated=? WHERE user_id=? AND ring_energy>=?',
                                        (cost,int(time.time()),user.id,cost)).rowcount
                        if spent:
                            c.execute(f'UPDATE dragon_owned SET {field}=(SELECT {field} FROM players WHERE user_id=?) WHERE user_id=? AND is_active=1',
                                      (user.id,user.id))
                    name_map = {'agility':'چابکی اژدها','flame':'آتش اژدها','skin':'پوست اژدها'}
                    notice=(f'✨ {name_map.get(stat,"ویژگی")} ارتقا یافت! (سطح {lvl+1})' if spent else '⚠️ انرژی کافی برای ارتقا نداری.')
            else:
                notice='⚠️ گزینه نامعتبر است.'
            fresh=player_for(user)
            await show_ring(q.message, user.id, fresh, q=q, show_back=True)
            if notice:
                try:
                    await safe_callback_answer(q,notice[:180], show_alert=False)
                except Exception:
                    pass
        elif action=='my_bosses': await show_my_bosses(q,user.id)
        elif action.startswith('my_boss_upgrade_'):
            bid=int(action.rsplit('_',1)[1])
            with db() as c:
                b=c.execute('SELECT * FROM player_bosses WHERE id=? AND owner_id=? AND active=1',(bid,user.id)).fetchone()
                if not b: result='این باس پیدا نشد.'
                else:
                    current_level=int(b['level'] or 1); max_level=max(1,int(b['max_level'] or 20)); budget=max(1,int(b['max_upgrade_cost'] or 200000))
                    if current_level>=max_level:
                        result='✨ سطح باس به Max رسیده است؛ دیگر قابل ارتقا نیست.'
                        cost=0
                    else:
                        # مجموع هزینه‌های ارتقا از سطح 1 تا max_level دقیقاً برابر بودجه است.
                        steps=max(1,max_level-1); weight_sum=steps*(steps+1)//2
                        cum_now=(budget*current_level*(current_level+1))//(2*weight_sum)
                        cum_prev=(budget*(current_level-1)*current_level)//(2*weight_sum)
                        cost=max(1,cum_now-cum_prev)
                        c.execute('BEGIN IMMEDIATE')
                        paid=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(cost,user.id,cost)).rowcount
                        if not paid: result=f'برای ارتقا به {cost:,} سکه نیاز داری.'
                        else:
                            c.execute('UPDATE player_bosses SET level=level+1,power=power+?,max_hp=max_hp+?,hp=MIN(max_hp+?,hp+?),guard_max=guard_max+?,guard_hp=MIN(guard_max+?,guard_hp+?) WHERE id=?',
                                      (max(10,int(b['power']*.12)),max(100,int(b['max_hp']*.1)),max(100,int(b['max_hp']*.1)),max(100,int(b['max_hp']*.1)),max(25,int(b['guard_max']*.1)),max(25,int(b['guard_max']*.1)),max(25,int(b['guard_max']*.1)),bid))
                            result=f'✨ باس ارتقا یافت. هزینه: {cost:,} سکه. سطح: {current_level+1}/{max_level}.'
            await edit_panel(q,result,InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشت به باس‌ها',callback_data=user_cb(user.id,'my_bosses'))]]))
        elif action.startswith('my_boss_delete_'):
            bid=int(action.rsplit('_',1)[1])
            with db() as c: c.execute('UPDATE player_bosses SET active=0 WHERE id=? AND owner_id=?',(bid,user.id))
            await edit_panel(q,'🗑 باس از مجموعه‌ات حذف شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشت به باس‌ها',callback_data=user_cb(user.id,'my_bosses'))]]))
        elif action.startswith('my_boss_phrase_'):
            bid=int(action.rsplit('_',1)[1])
            with db() as c: exists=c.execute('SELECT 1 FROM player_bosses WHERE id=? AND owner_id=? AND active=1',(bid,user.id)).fetchone()
            if not exists: await edit_panel(q,'این باس پیدا نشد.',back_keyboard(user.id))
            else:
                context.user_data['boss_phrase_edit']=bid
                await edit_panel(q,'عبارت جدید حمله را در پیام بعدی بفرست. این عبارت باید یکتا و کوتاه باشد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,f'my_boss_{bid}'))]]))
        elif action.startswith('my_boss_'):
            await show_my_boss_item(q,user.id,int(action.rsplit('_',1)[1]))
        elif action=='titles': await show_titles(q,user.id,p)
        elif action=='me': await edit_panel(q,player_profile_html(user,p),main_keyboard(user.id),parse_mode='HTML')
        elif action=='help': await show_help(q,user.id)
        elif action=='bag':
            with db() as c: rows=c.execute('SELECT item,amount FROM inventory WHERE user_id=? AND amount>0 ORDER BY item',(user.id,)).fetchall()
            with db() as c: eq=c.execute("SELECT e.item,COALESCE(l.level,e.level,1) AS level FROM player_equipment e LEFT JOIN player_weapon_levels l ON l.user_id=e.user_id AND l.item=e.item WHERE e.user_id=? AND e.slot='weapon'",(user.id,)).fetchone()
            lines=[]; buttons=[]
            for r in rows:
                base=WEAPON_CATALOG.get(r['item']); meta=weapon_meta(r['item']) if base and base.get('slot')=='weapon' else base
                label=(meta['name'] if meta else {'potion':'معجون هیل کوچک','energy':'شارژ انرژی','جادوی حفاظت':'جادوی حفاظت','Protection Magic':'جادوی حفاظت','Black Magic':'جادوی سیاه','جادوی سیاه':'جادوی سیاه'}.get(r['item'],r['item']))
                line=f'<b>{html.escape(label)}</b> ×<b>{int(r["amount"])}</b>'
                if meta and meta.get('slot')=='weapon':
                    with db() as c: _lv=c.execute('SELECT level FROM player_weapon_levels WHERE user_id=? AND item=?',(user.id,r['item'])).fetchone()
                    _level=max(1,int(_lv['level']) if _lv else 1)
                    _mx=int(meta.get('max_level',15))
                    line+=f' · لول <b>{_level}/{_mx}{" (Max)" if _level>=_mx else ""}</b>'
                lines.append(line)
                if meta and meta.get('slot')=='weapon':
                    is_on=bool(eq and eq['item']==r['item'])
                    buttons.append([InlineKeyboardButton('ℹ️ '+label,callback_data=user_cb(user.id,'weapon_info_'+r['item']))])
                    buttons.append([InlineKeyboardButton(('✅ ' if is_on else '⚔️ ')+label+(' · برداشتن' if is_on else ' · تجهیز'),callback_data=user_cb(user.id,('unequip_weapon' if is_on else 'equip_'+r['item'])))])
                elif meta and meta.get('slot')=='consumable':
                    buttons.append([InlineKeyboardButton('🧪 استفاده از '+label,callback_data=user_cb(user.id,'use_'+r['item']))])
            equipped_label=(weapon_meta(eq['item']) or {}).get('name',eq['item']) if eq else 'هیچ‌کدام'
            body='📯 <b>تجهیزگاه</b>\n'+('\n'.join(lines) if lines else 'فعلا خالیه.')+f'\n\n⚔️ سلاح فعال: <b>{html.escape(equipped_label)}</b>'
            if eq and eq['item'] in WEAPON_CATALOG and WEAPON_CATALOG[eq['item']].get('slot')=='weapon':
                meta=weapon_meta(eq['item']); mx=int(meta.get('max_level',15)); label=meta['name']
                body+=f'\nسطح {label}: <b>{int(eq["level"])}/{mx}{" (Max)" if int(eq["level"])>=mx else ""}</b>'
                if int(eq['level'])<mx: buttons.append([InlineKeyboardButton('⬆️ ارتقای '+label,callback_data=user_cb(user.id,'upgrade_weapon_'+eq['item']))])
            buttons.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'home'))])
            await edit_panel_asset(q,body,InlineKeyboardMarkup(buttons),'bag',parse_mode='HTML')
        elif action.startswith('buy_arrow_'):
            item=action[len('buy_arrow_'):]
            if item not in ('wood_bow','ice_bow','fire_bow'):
                await safe_callback_answer(q,'نوع تیرکمان معتبر نیست.',show_alert=True); return
            meta=weapon_meta(item) or {}
            required=setting_int(f'weapon_unlock_{item}',int(meta.get('level',1)),1,2000)
            if int(p.get('level',1))<required:
                await safe_callback_answer(q,f'🔒 تیرکمان قفل است؛ سطح لازم {required} است.',show_alert=True); return
            price=setting_int('arrow_price_'+item,200,0)
            ammo,cap=bow_ammo_state(user.id,item)
            with db() as c:
                owned=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(user.id,item)).fetchone()
                if not owned or int(owned['amount'])<1:
                    await safe_callback_answer(q,'اول باید تیرکمان را بخری.',show_alert=True); return
                c.execute('BEGIN IMMEDIATE')
                current=c.execute('SELECT ammo,capacity FROM weapon_ammo WHERE user_id=? AND item=?',(user.id,item)).fetchone()
                ammo_now=int(current['ammo']) if current else 0; cap_now=int(current['capacity']) if current else cap
                if ammo_now>=cap_now:
                    await safe_callback_answer(q,f'ظرفیت تیرکمان پر است ({cap_now}/{cap_now}).',show_alert=False); return
                paid=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(price,user.id,price)).rowcount
                if not paid:
                    await safe_callback_answer(q,f'برای خرید تیر {price:,} سکه لازم داری.',show_alert=True); return
                c.execute('UPDATE weapon_ammo SET ammo=MIN(capacity,ammo+1) WHERE user_id=? AND item=?',(user.id,item))
            await safe_callback_answer(q,'یک تیر به مهماتت اضافه شد.')
            await show_weapon_detail(q,user.id,item,'shop')
        elif action.startswith('upgrade_ammo_'):
            item=action[len('upgrade_ammo_'):]
            if item not in ('ice_bow','fire_bow'):
                await safe_callback_answer(q,'این تیرکمان ظرفیت قابل ارتقا ندارد.',show_alert=True); return
            meta=weapon_meta(item) or {}; required=setting_int(f'weapon_unlock_{item}',int(meta.get('level',1)),1,2000)
            if int(p.get('level',1))<required:
                await safe_callback_answer(q,f'🔒 تیرکمان قفل است؛ سطح لازم {required} است.',show_alert=True); return
            ammo,cap=bow_ammo_state(user.id,item); cost=setting_int('arrow_capacity_cost_'+item,1500,0)
            if cap>=10:
                await safe_callback_answer(q,'ظرفیت مهمات به Max رسیده است.',show_alert=False); return
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                current=c.execute('SELECT capacity FROM weapon_ammo WHERE user_id=? AND item=?',(user.id,item)).fetchone()
                cap_now=int(current['capacity']) if current else cap
                if cap_now>=10:
                    await safe_callback_answer(q,'ظرفیت مهمات به Max رسیده است.',show_alert=False); return
                paid=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(cost,user.id,cost)).rowcount
                if not paid:
                    await safe_callback_answer(q,f'برای ارتقا {cost:,} سکه لازم داری.',show_alert=True); return
                c.execute('UPDATE weapon_ammo SET capacity=MIN(10,capacity+1) WHERE user_id=? AND item=?',(user.id,item))
            await safe_callback_answer(q,f'ظرفیت تیرکمان به {min(10,cap+1)} رسید.')
            await show_weapon_detail(q,user.id,item,'bag')
        elif action.startswith('equip_'):
            item=action[len('equip_'):]
            meta=weapon_meta(item)
            if not meta or meta.get('slot')!='weapon': await safe_callback_answer(q,'این سلاح معتبر نیست.',show_alert=True)
            else:
                required_level=setting_int(f'weapon_unlock_{item}',int(meta.get('level',1)),1,2000)
                if int(p.get('level',1))<required_level:
                    await safe_callback_answer(q,f'🔒 این آیتم قفل است؛ سطح لازم {required_level} است.',show_alert=True); return
                with db() as c:
                    inv=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(user.id,item)).fetchone()
                    if not inv or int(inv['amount'])<1: await safe_callback_answer(q,'این سلاح در تجهیزگاهت نیست.',show_alert=True); return
                    if item in ('wood_bow','ice_bow','fire_bow'):
                        ammo_row=c.execute('SELECT ammo FROM weapon_ammo WHERE user_id=? AND item=?',(user.id,item)).fetchone()
                        if not ammo_row or int(ammo_row['ammo'])<1:
                            await safe_callback_answer(q,'تیری نداری بخوای از تیرکمان استفاده کنی !',show_alert=False); return
                    c.execute('INSERT OR IGNORE INTO player_weapon_levels(user_id,item,level) VALUES(?,?,1)',(user.id,item))
                    level_row=c.execute('SELECT level FROM player_weapon_levels WHERE user_id=? AND item=?',(user.id,item)).fetchone()
                    c.execute("INSERT INTO player_equipment(user_id,slot,item,level,equipped_at) VALUES(?,'weapon',?,?,?) ON CONFLICT(user_id,slot) DO UPDATE SET item=excluded.item,level=excluded.level,equipped_at=excluded.equipped_at",(user.id,item,int(level_row['level'] if level_row else 1),int(time.time())))
                create_local_backup(force=True)
                await safe_callback_answer(q,f'{meta["name"]} تجهیز شد؛ سلاح قبلی خودکار جایگزین شد.')
                await callback_impl_refresh_bag(q,user.id)
        elif action=='use_heal_potion':
            heal_level=setting_int('weapon_unlock_heal_potion',int(WEAPON_CATALOG['heal_potion']['level']),1,2000)
            if int(p.get('level',1))<heal_level:
                await safe_callback_answer(q,f'🔒 معجون هیل تا سطح {heal_level} قفل است.',show_alert=True); return
            with db() as c: st=c.execute('SELECT frozen_until FROM pvp_status WHERE user_id=?',(user.id,)).fetchone()
            if st and int(st['frozen_until'])>int(time.time()):
                await safe_callback_answer(q,ice_block_message(),show_alert=False); return
            fresh_player=player_for(user)
            if not fresh_player.get('has_dragon'): await safe_callback_answer(q,'اول باید اژدها داشته باشی.',show_alert=True); return
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                inv=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(user.id,'heal_potion')).fetchone()
                if not inv or int(inv['amount'])<1: await safe_callback_answer(q,'معجون هیل نداری.',show_alert=True); return
                c.execute('UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item=? AND amount>0',(user.id,'heal_potion'))
                c.execute('UPDATE players SET hp=MIN(max_hp,hp+500) WHERE user_id=?',(user.id,))
                c.execute('UPDATE dragon_owned SET hp=(SELECT hp FROM players WHERE user_id=?) WHERE user_id=? AND is_active=1',(user.id,user.id))
            await safe_callback_answer(q,'❤️ 500 جان بازیابی شد.')
            await callback_impl_refresh_bag(q,user.id)
        elif action=='use_black_magic':
            await safe_callback_answer(q,'🌑 برای استفاده، روی پیام حریف ریپلای کن و «جادوی سیاه» بنویس.',show_alert=False)
        elif action=='unequip_weapon':
            with db() as c: c.execute("DELETE FROM player_equipment WHERE user_id=? AND slot='weapon'",(user.id,))
            create_local_backup(force=True)
            await safe_callback_answer(q,'سلاح برداشته شد.')
            await callback_impl_refresh_bag(q,user.id)
        elif action=='shop_item_info_black_magic':
            meta=WEAPON_CATALOG['black_magic']; price=shop_item_price('black_magic',meta['price']); level=setting_int('weapon_unlock_black_magic',25,1,2000)
            body=f'🌑 <b>{html.escape(shop_item_label("black_magic",meta["name"]))}</b>\n\n🕸️ تعداد ضربه: <b>{setting_int("black_magic_hits",3,1,20)}</b>\n💥 دمیج شانسی: <b>{setting_int("black_magic_damage_min",20,1)} تا {setting_int("black_magic_damage_max",70,1)}</b>\n🔓 سطح بازشدن: <b>{level}</b>\n🪙 قیمت: <b>{price:,}</b>'
            kb=InlineKeyboardMarkup([[InlineKeyboardButton('🛒 خرید جادوی سیاه',callback_data=user_cb(user.id,'buy_black_magic'))],[InlineKeyboardButton('⬅️ فروشگاه',callback_data=user_cb(user.id,'shop'))]])
            await edit_panel_asset(q,body,kb,'weapon_black_magic',parse_mode='HTML')
        elif action.startswith('weapon_info_shop_'):
            await show_weapon_detail(q,user.id,action[len('weapon_info_shop_'):],'shop')
        elif action.startswith('weapon_info_'):
            await show_weapon_detail(q,user.id,action[len('weapon_info_'):],'bag')
        elif action.startswith('upgrade_weapon_') or action=='upgrade_fire_bow':
            item='fire_bow' if action=='upgrade_fire_bow' else action[len('upgrade_weapon_'):]
            meta=weapon_meta(item)
            if not meta:
                await safe_callback_answer(q,'این وسیله قابلیت ارتقا ندارد.',show_alert=True); return
            required=setting_int(f'weapon_unlock_{item}',int(meta.get('level',1)),1,2000)
            if int(p.get('level',1))<required:
                await safe_callback_answer(q,f'🔒 این آیتم قفل است؛ سطح لازم {required} است.',show_alert=True); return
            with db() as c: lv=c.execute('SELECT level FROM player_weapon_levels WHERE user_id=? AND item=?',(user.id,item)).fetchone()
            lvl=int(lv['level']) if lv else 1; cost=weapon_upgrade_cost(item,lvl)
            mx=int(meta.get('max_level',15))
            if lvl>=mx:
                await safe_callback_answer(q,f'سطح {meta["name"]} به Max رسیده است.'); return
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                changed=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(cost,user.id,cost)).rowcount
                if not changed:
                    await safe_callback_answer(q,f'برای ارتقا {cost:,} سکه لازم داری.',show_alert=True); return
                c.execute('INSERT INTO player_weapon_levels(user_id,item,level) VALUES(?,?,?) ON CONFLICT(user_id,item) DO UPDATE SET level=MIN(?,level+1)',(user.id,item,lvl+1,mx))
                c.execute("UPDATE player_equipment SET level=? WHERE user_id=? AND slot='weapon' AND item=?",(min(mx,lvl+1),user.id,item))
            create_local_backup(force=True)
            await safe_callback_answer(q,f'{meta["name"]} به سطح {lvl+1}{" (Max)" if lvl+1>=mx else ""} رسید.')
            await show_weapon_detail(q,user.id,item,'bag')
        elif action=='eggs': await show_collection(q,user.id)
        elif action=='lab': await edit_panel(q,'🧪 آزمایشگاه و ترکیب حذف شده‌اند. از ارتقا در اژدهای من استفاده کن.',back_keyboard(user.id))
        elif action.startswith('dragon_item_'):
            bits=action[len('dragon_item_'):].rsplit('_',1)
            if len(bits)==2: await show_dragon_item(q,user.id,bits[0],bits[1])
        elif action.startswith('egg_item_'):
            egg_id=int(action.rsplit('_',1)[1])
            with db() as c: egg=c.execute('SELECT * FROM user_eggs WHERE id=? AND user_id=? AND hatched=0',(egg_id,user.id)).fetchone()
            if not egg: await edit_panel(q,'این تخم در دسترس نیست.',back_keyboard(user.id))
            else:
                key=egg['dragon_key']; asset=None
                with db() as c: asset=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=0',(key,)).fetchone()
                name=dragon_meta(key).get('name',key)
                rarity=(dragon_meta(key).get('rarity') or 'Common')
                mx=egg_sell_max_for_rarity(rarity)
                body=(
                    f'🥚 <b>تخم {html.escape(name)}</b>\n'
                    f'کمیابی: {html.escape(str(rarity))}\n'
                    f'فروش: بین 0 تا {mx:,} سکه (شانسی)\n'
                    f'می‌توانی باز کنی یا بفروشی.'
                )
                kb=InlineKeyboardMarkup([
                    [InlineKeyboardButton('🐣 باز کردن تخم',callback_data=user_cb(user.id,f'hatch_{egg_id}'))],
                    [InlineKeyboardButton('💰 فروش تخم',callback_data=user_cb(user.id,f'egg_sell_{egg_id}'))],
                    [InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(user.id,'eggs'))]
                ])
                if asset:
                    try:
                        if media_is_document(asset['file_id']):
                            await q.message.reply_document(media_file_id(asset['file_id']),caption=body,parse_mode='HTML',reply_markup=kb)
                        else:
                            from telegram import InputMediaPhoto
                            await q.edit_message_media(media=InputMediaPhoto(asset['file_id'],caption=body,parse_mode='HTML'),reply_markup=kb)
                    except Exception: await edit_panel(q,body,kb,parse_mode='HTML')
                else: await edit_panel(q,body,kb,parse_mode='HTML')

        elif action.startswith('hatch_'): await hatch_inventory_egg(q,user.id,int(action.rsplit('_',1)[1]))

        elif action.startswith('egg_sell_'):
            egg_id=int(action.rsplit('_',1)[1])
            with db() as c:
                egg=c.execute('SELECT * FROM user_eggs WHERE id=? AND user_id=? AND hatched=0',(egg_id,user.id)).fetchone()
                if not egg:
                    await edit_panel(q,'این تخم در دسترس نیست.',back_keyboard(user.id)); 
                else:
                    key=egg['dragon_key']
                    name=dragon_meta(key).get('name',key)
                    rarity=dragon_meta(key).get('rarity') or 'Common'
                    price=roll_egg_sell_price(rarity)
                    c.execute('DELETE FROM user_eggs WHERE id=? AND user_id=?',(egg_id,user.id))
                    c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(price,user.id))
                    await edit_panel(
                        q,
                        f'💰 <b>{price:,}</b> سکه بهت اضافه شد بابت فروش تخم <b>{html.escape(name)}</b>',
                        InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ تخم‌ها',callback_data=user_cb(user.id,'eggs'))]]),
                        parse_mode='HTML'
                    )
        elif action.startswith('drag_up_'):
            # Immediate upgrade of the selected dragon (switch to it first if needed)
            bits=action[len('drag_up_'):].rsplit('_',1)
            if len(bits)==2:
                key,stage=bits[0],bits[1]
                # activate this dragon then upgrade
                now=int(time.time())
                if int(p.get('dead_until') or 0) > now:
                    left=int(p['dead_until'])-now
                    await edit_panel(q,f'☠️ تا زنده نشدن نمی‌توانی ارتقا بدهی.\n{left//60} دقیقه دیگر.',back_keyboard(user.id))
                else:
                    with db() as c:
                        row=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,key,stage)).fetchone()
                    if not row:
                        await edit_panel(q,'این اژدها پیدا نشد.',back_keyboard(user.id))
                    else:
                        # switch into this dragon then upgrade
                        with db() as c:
                            c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?',(user.id,))
                            c.execute('UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,key,stage))
                            c.execute(
                                'UPDATE players SET has_dragon=1,dragon_key=?,dragon_name=?,dragon_stage=?,level=?,xp=?,power=?,hp=?,max_hp=?,energy=? WHERE user_id=?',
                                (key, dragon_meta(key).get('name',key), stage, row['level'], row['xp'] if 'xp' in row.keys() else 0,
                                 row['power'], row['hp'], row['max_hp'], row['energy'], user.id)
                            )
                        fresh=player_for(user)
                        result=upgrade_player(fresh)
                        await edit_panel(q, result, InlineKeyboardMarkup([
                            [InlineKeyboardButton('🐉 بازگشت به اژدها', callback_data=user_cb(user.id, f'dragon_item_{key}_{stage}'))],
                            [InlineKeyboardButton('⬅️ لیست', callback_data=user_cb(user.id,'eggs'))]
                        ]), parse_mode='HTML')
        elif action.startswith('drag_delask_'):
            bits=action[len('drag_delask_'):].rsplit('_',1)
            if len(bits)==2:
                key,stage=bits[0],bits[1]
                name=dragon_meta(key).get('name',key)
                kb=InlineKeyboardMarkup([
                    [InlineKeyboardButton('✅ آره', callback_data=user_cb(user.id, f'drag_delyes_{key}_{stage}')),
                     InlineKeyboardButton('❌ نه', callback_data=user_cb(user.id, f'dragon_item_{key}_{stage}'))]
                ])
                await edit_panel(q, f'آیا مطمئنی که می‌خوای <b>{html.escape(name)}</b> رو حذف کنی؟', kb, parse_mode='HTML')
        elif action.startswith('drag_delyes_'):
            bits=action[len('drag_delyes_'):].rsplit('_',1)
            if len(bits)==2:
                key,stage=bits[0],bits[1]
                name=dragon_meta(key).get('name',key)
                other=None
                with db() as c:
                    was_active=c.execute('SELECT is_active FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,key,stage)).fetchone()
                    pointer=c.execute('SELECT dragon_key,dragon_stage FROM players WHERE user_id=?',(user.id,)).fetchone()
                    c.execute('DELETE FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,key,stage))
                    is_current=bool(pointer and pointer['dragon_key']==key and pointer['dragon_stage']==stage)
                    if (was_active and int(was_active['is_active'] or 0)==1) or is_current:
                        other=c.execute("SELECT * FROM dragon_owned WHERE user_id=? AND stage IN ('baby','adult') ORDER BY is_active DESC,level DESC LIMIT 1",(user.id,)).fetchone()
                        c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?',(user.id,))
                        if other:
                            c.execute('UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,other['dragon_key'],other['stage']))
                        else:
                            c.execute("UPDATE players SET has_dragon=0,dragon_key='',dragon_name='',dragon_stage='',power=0,hp=0,max_hp=0 WHERE user_id=?",(user.id,))
                if other:
                    sync_active_to_player(user.id,other)
                create_local_backup(force=True)
                await edit_panel(q, f'🗑 اژدهای <b>{html.escape(name)}</b> حذف شد.', InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ لیست',callback_data=user_cb(user.id,'eggs'))]]), parse_mode='HTML')
        elif action.startswith('switch_'):
            bits=action[len('switch_'):].rsplit('_',1); key,stage=bits[0],bits[1]
            now=int(time.time())
            if int(p.get('dead_until') or 0) > now:
                left=int(p['dead_until'])-now
                await edit_panel(q,f'☠️ تو مردی! تا زنده نشدن نمی‌توانی اژدها عوض کنی.\n{left//60} دقیقه و {left%60} ثانیه دیگه با سلامت کامل زنده می‌شی.',back_keyboard(user.id))
            else:
                row=None
                with db() as c:
                    row=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,key,stage)).fetchone()
                    if row:
                        c.execute('UPDATE dragon_owned SET is_active=0 WHERE user_id=?',(user.id,))
                        c.execute('UPDATE dragon_owned SET is_active=1 WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,key,stage))
                        row=c.execute('SELECT * FROM dragon_owned WHERE user_id=? AND dragon_key=? AND stage=?',(user.id,key,stage)).fetchone()
                if row:
                    sync_active_to_player(user.id,row)
                    ensure_battle_dragon(user.id)
                    await edit_panel(q,f'✅ اژدهای <b>{html.escape(dragon_meta(key).get("name",key))}</b> فعال شد.',InlineKeyboardMarkup([[InlineKeyboardButton('⬅️ بازگشت به اژدهایان',callback_data=user_cb(user.id,'eggs'))]]),parse_mode='HTML')
                else:
                    await edit_panel(q,'این اژدها در مجموعه‌ات نیست.',back_keyboard(user.id))
        
        elif action=='fusion_start': await fusion_choose(q,user.id)
        elif action.startswith('fusion_first_'):
            bits=action[len('fusion_first_'):].rsplit('_',1); await fusion_choose(q,user.id,(bits[0],bits[1]))
        elif action.startswith('fusion_second:'):
            bits=action.split(':')
            if len(bits)==5: await run_fusion(q,user.id,(bits[1],bits[2]),(bits[3],bits[4]),context.bot)
            else: await edit_panel(q,'انتخاب‌ها نامعتبرند؛ دوباره شروع کن.',back_keyboard(user.id))
        elif action=='upgrade':
            result=upgrade_player(p)
            if result.startswith('✨'): clan_progress(user.id,'upgrade',1)
            await edit_panel(q,result,back_keyboard(user.id))
        elif action=='evolve':
            result=evolve_player(p)
            if result.startswith('✨'): clan_progress(user.id,'upgrade',1)
            await edit_panel(q,result,back_keyboard(user.id))
        elif action=='shop': await shop_view(q,user.id)
        elif action.startswith('buy_'): await buy_item(q,user.id,action[4:])
        elif action=='rest': await show_rest(q,user)
        elif action=='rest_sleep':
            fresh=player_for(user); now=int(time.time())
            if fresh['energy']>=fresh.get('energy_capacity',2000): await edit_panel(q,'⚡ انرژی اژدها کامل است.',back_keyboard(user.id))
            else:
                cap=max(1,int(fresh.get('energy_capacity',2000))); duration=max(1,int(((cap-int(fresh['energy']))*3600+cap-1)//cap)); update_player(user.id,sleep_started=now,sleep_until=now+duration,sleep_energy_start=fresh['energy'])
                clan_progress(user.id,'rest',1); await show_rest(q,user)
        elif action=='rest_stop':
            fresh=player_for(user); elapsed=int(time.time())-int(fresh.get('sleep_started',0) or 0)
            if elapsed<1200: await edit_panel(q,'⏳ برای بیدارکردن اژدها باید حداقل 20 دقیقه از خوابش گذشته باشد.',back_keyboard(user.id))
            else:
                update_player(user.id,sleep_started=0,sleep_until=0,sleep_energy_start=0)
                await edit_panel(q,f'🌤 اژدها بیدار شد. انرژی فعلی: {fresh["energy"]:,}/{fresh.get("energy_capacity",2000):,}',back_keyboard(user.id))
        elif action=='rest_charge':
            fresh=player_for(user); cap=int(fresh.get('energy_capacity',2000)); missing=max(0,cap-int(fresh['energy'])); cost=(missing+19)//20
            if missing<=0: await edit_panel(q,'⚡ انرژی کامل است.',back_keyboard(user.id))
            elif fresh['coins']<cost: await edit_panel(q,f'🪙 برای شارژ فوری {cost:,} سکه لازم داری؛ موجودی: {fresh["coins"]:,}.',back_keyboard(user.id))
            else:
                update_player(user.id,coins=fresh['coins']-cost,energy=cap,sleep_started=0,sleep_until=0,sleep_energy_start=0)
                await edit_panel(q,f'⚡ انرژی کامل شد! هزینه: {cost:,} سکه.',back_keyboard(user.id))
        elif re.fullmatch(r'clan_invite_\d+',action):
            clan_id=int(action.rsplit('_',1)[1])
            own=get_user_clan(user.id)
            if not own or int(own['id'])!=clan_id:
                await safe_callback_answer(q,'فقط رییس قبیله می‌تواند دعوت بفرستد.',show_alert=True); return
            with db() as c: c.execute('INSERT INTO clan_invite_state(user_id,clan_id) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET clan_id=excluded.clan_id',(user.id,clan_id))
            await q.message.reply_text('آیدی عددی یا @یوزرنیم بازیکن را برای دعوت بفرست.')
        elif action.startswith('clan_invite_accept_'):
            invite_id=int(action.rsplit('_',1)[1])
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                inv=c.execute("SELECT * FROM clan_invites WHERE id=? AND invitee_id=? AND status='pending'",(invite_id,user.id)).fetchone()
                if not inv: await safe_callback_answer(q,'این دعوت دیگر معتبر نیست.',show_alert=True); return
                clan=c.execute('SELECT * FROM clans WHERE id=?',(inv['clan_id'],)).fetchone()
                current=c.execute('SELECT 1 FROM clan_members WHERE user_id=?',(user.id,)).fetchone()
                count=int(c.execute('SELECT COUNT(*) FROM clan_members WHERE clan_id=?',(inv['clan_id'],)).fetchone()[0])
                if not clan or current or count>=int(clan['max_members'] or 50):
                    c.execute("UPDATE clan_invites SET status='expired',answered_at=? WHERE id=?",(int(time.time()),invite_id))
                    await safe_callback_answer(q,'قبیله پر شده یا قبلاً عضو قبیله‌ای هستی.',show_alert=True); return
                pr=c.execute('SELECT display_name,username FROM players WHERE user_id=?',(user.id,)).fetchone()
                member_name=(pr['display_name'] or pr['username'] or str(user.id)) if pr else (user.full_name or str(user.id))
                c.execute('INSERT INTO clan_members(clan_id,user_id,username,joined_at) VALUES(?,?,?,?)',(inv['clan_id'],user.id,member_name,int(time.time())))
                c.execute("UPDATE clan_invites SET status='accepted',answered_at=? WHERE id=?",(int(time.time()),invite_id))
            await safe_callback_answer(q,'به قبیله پیوستی!')
            await show_clan_profile(q,user.id,int(inv['clan_id']))
        elif action.startswith('clan_invite_reject_'):
            invite_id=int(action.rsplit('_',1)[1])
            with db() as c: c.execute("UPDATE clan_invites SET status='rejected',answered_at=? WHERE id=? AND invitee_id=? AND status='pending'",(int(time.time()),invite_id,user.id))
            await safe_callback_answer(q,'دعوت رد شد.')
            await edit_panel(q,'دعوت قبیله را رد کردی.',back_keyboard(user.id))
        elif action=='clans': await show_clan_list(q,user.id,0)
        elif action.startswith('clans_page_'): await show_clan_list(q,user.id,int(action.rsplit('_',1)[1]))
        elif action=='clan_create': await begin_clan_creation(q,context,user.id)
        elif action.startswith('clan_view_'):
            cid=int(action.rsplit('_',1)[1]); own=get_user_clan(user.id)
            if own and own['id']==cid: await show_clan_profile(q,user.id,cid)
            else: await show_clan_preview(q,user.id,cid)
        elif action.startswith('clan_join_'):
            await safe_callback_answer(q,'عضویت عمومی بسته است؛ فقط با دعوت مستقیم می‌توانی وارد قبیله شوی.',show_alert=True)
        elif action.startswith('clan_leave_'):
            cid=int(action.rsplit('_',1)[1]); own=get_user_clan(user.id)
            if not own or own['id']!=cid: await edit_panel(q,'تو عضو این قبیله نیستی.',back_keyboard(user.id))
            else:
                with db() as c:
                    c.execute('DELETE FROM clan_members WHERE clan_id=? AND user_id=?',(cid,user.id))
                    left=c.execute('SELECT user_id FROM clan_members WHERE clan_id=? ORDER BY joined_at LIMIT 1',(cid,)).fetchone()
                    if not left: c.execute('DELETE FROM clans WHERE id=?',(cid,))
                    else: c.execute('UPDATE clans SET owner_id=? WHERE id=? AND owner_id=?',(left['user_id'],cid,user.id))
                await show_clan_list(q,user.id,0)
        elif action.startswith('clan_missions_'): await show_clan_missions(q,user.id,int(action.rsplit('_',1)[1]))
        elif action.startswith('clan_upgrade_'):
            cid=int(action.rsplit('_',1)[1]); own=get_user_clan(user.id)
            if not own or own['id']!=cid:
                await edit_panel(q,'فقط اعضای قبیله.',back_keyboard(user.id)); 
            else:
                lvl=int(own['extract_level'] if 'extract_level' in own.keys() and own['extract_level'] else 1)
                if lvl>=20:
                    await edit_panel(q,'⛏️ استخراج در حداکثر سطح است (2000 سکه/روز).',back_keyboard(user.id))
                else:
                    cost=2000*lvl
                    if int(p['coins'])<cost:
                        await edit_panel(q,f'برای ارتقا به {cost:,} سکه نیاز است.',back_keyboard(user.id))
                    else:
                        with db() as c:
                            c.execute('BEGIN IMMEDIATE')
                            charged=c.execute('UPDATE players SET coins=coins-? WHERE user_id=? AND coins>=?',(cost,user.id,cost)).rowcount
                            if charged:
                                upgraded=c.execute('UPDATE clans SET extract_level=extract_level+1 WHERE id=? AND extract_level=? AND extract_level<20',(cid,lvl)).rowcount
                                if not upgraded:
                                    c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(cost,user.id))
                                    charged=0
                        if not charged:
                            await safe_callback_answer(q,'موجودی سکه تغییر کرده؛ دوباره تلاش کن.',show_alert=True)
                        else:
                            await edit_panel(q,f'✅ سطح استخراج قبیله به {lvl+1} رسید. استخراج روزانه: {squad_daily_extract(lvl+1)}',back_keyboard(user.id))
        elif action.startswith('clan_extract_'):
            cid=int(action.rsplit('_',1)[1]); own=get_user_clan(user.id)
            if not own or own['id']!=cid or own['owner_id']!=user.id:
                await edit_panel(q,'فقط سازنده قبیله می‌تواند برداشت کند.',back_keyboard(user.id))
            else:
                now=int(time.time())
                last=int(own['last_extract'] if 'last_extract' in own.keys() and own['last_extract'] else 0)
                if now-last < 20*3600:
                    await edit_panel(q,'⛏️ برداشت روزانه هنوز آماده نیست.',back_keyboard(user.id))
                else:
                    lvl=int(own['extract_level'] if 'extract_level' in own.keys() and own['extract_level'] else 1)
                    pool=squad_daily_extract(lvl)
                    with db() as c:
                        members=c.execute('SELECT user_id FROM clan_members WHERE clan_id=?',(cid,)).fetchall()
                        if members:
                            each,rem=divmod(pool,len(members))
                            for m in members:
                                c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(each,m['user_id']))
                            c.execute('UPDATE clans SET last_extract=?, treasury_coins=treasury_coins+? WHERE id=?',(now,rem,cid))
                    await edit_panel(q,f'💰 {pool:,} سکه بین {len(members)} عضو تقسیم شد.',back_keyboard(user.id))

        else:
            await edit_panel(q,'این دکمه قدیمی یا نامعتبر است؛ پنل را دوباره باز کن.',main_keyboard(user.id))
        return
    await safe_callback_answer(q,'دکمه شناخته نشد.',show_alert=False)


async def callback(update,context):
    q=update.callback_query
    try:
        await callback_impl(update,context)
        if q and getattr(q,'id',None) not in _ANSWERED_CALLBACK_IDS:
            await safe_callback_answer(q)
    except Exception as exc:
        q=update.callback_query
        log.exception('Callback failed for %s: %s',getattr(q,'data',None),exc)
        if q:
            try: await safe_callback_answer(q,'این دکمه با خطا روبه‌رو شد؛ دوباره امتحان کن.',show_alert=True)
            except Exception: pass
            try:
                if q.message: await q.message.reply_text('⚠️ عملیات انجام نشد. خطا در گزارش ربات ثبت شد؛ پنل را دوباره باز کن.')
            except Exception: pass


async def transfer_currency_from_reply(update, context):
    msg=update.message
    target=msg.reply_to_message.from_user
    if target.is_bot or target.id==update.effective_user.id: return False
    raw=' '.join((msg.text or '').strip().lower().replace('٬','').translate(str.maketrans('۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩','01234567890123456789')).split())
    amount=None
    resource=None
    m0=re.fullmatch(r'\d[\d,]*', raw)
    m1=re.fullmatch(r'(?:سکه\s*دادن|دادن\s*سکه)\s*(\d[\d,]*)', raw)
    m2=re.fullmatch(r'(\d[\d,]*)\s*(سکه|سکه‌ها|coin|coins|🪙|الماس|diamond|diamonds|💎)', raw)
    if m0:
        amount=int(raw.replace(',',''))
        resource='coins'
    elif m1:
        amount=int(m1.group(1).replace(',',''))
        resource='coins'
    elif m2:
        amount=int(m2.group(1).replace(',',''))
        resource=parse_resource(m2.group(2))
    else:
        return False
    if amount<=0 or not resource:
        await msg.reply_text('❌ مقدار یا نوع دارایی معتبر نیست.'); return True
    sender=update.effective_user
    player_for(sender); player_for(target)
    tax=(amount*10+99)//100 if resource=='coins' else 0
    debit=amount+tax
    owner_id=OWNER_ID
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        current=c.execute(f'SELECT {resource} AS balance FROM players WHERE user_id=?',(sender.id,)).fetchone()
        if not current or int(current['balance'])<debit:
            balance=int(current['balance']) if current else 0
            await msg.reply_text(f'❌ موجودی کافی نیست. نیاز: {debit:,} | موجودی: {balance:,}')
            return True
        c.execute(f'UPDATE players SET {resource}={resource}-? WHERE user_id=?',(debit,sender.id))
        c.execute(f'UPDATE players SET {resource}={resource}+? WHERE user_id=?',(amount,target.id))
        if tax:
            c.execute('INSERT OR IGNORE INTO players(user_id,username,coins) VALUES(?,?,500)',(owner_id,'Owner'))
            c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(tax,owner_id))
        sender_bal=c.execute(f'SELECT {resource} AS balance FROM players WHERE user_id=?',(sender.id,)).fetchone()
        target_bal=c.execute(f'SELECT {resource} AS balance FROM players WHERE user_id=?',(target.id,)).fetchone()
    unit={'coins':'سکه','diamonds':'الماس'}[resource]
    recipient_name=html.escape(target.full_name)
    first=f'<b>{amount:,} {unit} به {recipient_name} دادی</b>'
    body=(f'{first}\n'
          f'موجودی جدید تو : {int(sender_bal["balance"]):,}\n'
          f'موجودی {recipient_name} : {int(target_bal["balance"]):,}')
    if tax:
        body += f'\nمالیات 10٪: {tax:,} سکه'
    await msg.reply_text(body, parse_mode='HTML')
    return True



def is_dragon_panel_request(raw_text):
    # Only intentional full phrases open the panel (avoid bare "پنل").
    text = str(raw_text or '')
    text = (text.replace('ي', 'ی').replace('ى', 'ی').replace('ك', 'ک')
                .replace('ة', 'ه').replace('ۀ', 'ه')
                .replace('\u200c', ' ').replace('\u200f', ' ').replace('\u200e', ' ')
                .replace('‌', ' ').replace('ـ', ' ').replace('ء', ''))
    text = re.sub(r'[^\w\s]', ' ', text, flags=re.UNICODE)
    normalized = ' '.join(text.lower().split())
    aliases = {
        'پنل من', 'پنلم', 'پنل اژدها', 'پنل اژدهای من', 'اژدهای من',
        'پنل بازی', 'باز کردن پنل', 'پنل رو باز کن', 'پنلمو باز کن', 'پنل منو باز کن',
        'پنل اژدها من', 'اژدها من', 'اژدهام', 'اژدهایم', 'پنل اژدهام',
        'dragon', 'dragon panel', 'panel dragon', 'ezh', 'my dragon', 'panel',
        '/ezh', '/dragon', '/panel'
    }
    return normalized in aliases

WELCOME_TEXT = '''🐉 به قلمرو اژدها خوش اومدی!

اینجا ماجراجویی تازه‌ای شروع می‌شه؛ آماده‌ای قدرتت رو نشون بدی و وارد دنیای اژدهاها بشی؟ 🔥⚔️'''


def render_battle_dialogue(template, target_name='', attacker_name='', dragon_name='', boss_name=''):
    # Supported tokens: {NAME}/{TARGET}, {ATTACKER}, {DRAGON}, {BOSS}.
    values = {
        '{NAME}': target_name, '{TARGET}': target_name, '{ATTACKER}': attacker_name,
        '{DRAGON}': dragon_name, '{BOSS}': boss_name,
        'اسم_طرف': target_name, 'اسم_حریف': target_name,
        'اسم_حمله_کننده': attacker_name, 'اسم_مهاجم': attacker_name,
        'اسم_اژدها': dragon_name, 'اسم_باس': boss_name,
        'اسم_کاربر': attacker_name,
    }
    rendered = str(template or '')
    for token, value in values.items():
        rendered = rendered.replace(token, str(value or ''))
    return html.escape(rendered)


def hp_remaining_text(hp, maximum, label='جان باقی‌مانده'):
    hp, maximum = max(0, int(hp)), max(1, int(maximum))
    if hp * 4 <= maximum:
        return f'❤️‍🔥 {label}: فقط {hp:,} از {maximum:,}!'
    return f'❤️ {label}: {hp:,} / {maximum:,}'


async def show_replied_player_info(update, mode='stats'):
    msg=update.effective_message
    target_msg=msg.reply_to_message if msg else None
    target_user=target_msg.from_user if target_msg else None
    if not target_user or target_user.is_bot:
        await msg.reply_text('برای دیدن اطلاعات، روی پیام یک کاربر ریپلای کن و دستور را بفرست.')
        return True
    p=player_for(target_user)
    title=title_text(p['level'])
    title_bit=f'🏅 {html.escape(title)}' if title!='بی‌لقب' else '🏅 بدون لقب'
    if mode=='dragon':
        if not p.get('has_dragon'):
            body=f'🐉 <b>{html.escape(target_user.full_name)}</b> هنوز اژدهای فعالی ندارد.'
        else:
            body=(f'🐉 اژدهای <b>{html.escape(p["dragon_name"])}</b>\n👤 صاحب: <b>{html.escape(target_user.full_name)}</b>\n'
                  f'⭐ سطح: <b>{p["level"]}</b> | XP: {p["xp"]}\n{title_bit}\n'
                  f'❤️ جان: <b>{p["hp"]:,}/{p["max_hp"]:,}</b>\n⚔️ قدرت: <b>{p["power"]:,}</b>')
        photo=None
        if p.get('dragon_key'):
            stage={'egg':0,'baby':1,'adult':2}.get(p.get('dragon_stage'),2)
            with db() as c: row=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=?',(p['dragon_key'],stage)).fetchone()
            if row: photo=row['file_id']
        if photo: await reply_asset(msg,photo,caption=body,parse_mode='HTML')
        else: await msg.reply_text(body,parse_mode='HTML')
        return True
    # stats / profile with optional profile art
    body=(
        f'👤 <b>{html.escape(target_user.full_name)}</b>\n'
        f'🆔 <code>{target_user.id}</code>\n'
        f'{title_bit}\n'
        f'🐉 اژدها: <b>{html.escape(p.get("dragon_name") or "ندارد")}</b>\n'
        f'⭐ سطح: <b>{int(p.get("level") or 1)}</b>\n'
        f'🪙 سکه: <b>{int(p.get("coins") or 0):,}</b>\n'
        f'❤️ جان: {int(p.get("hp") or 0):,}/{int(p.get("max_hp") or 0):,}\n'
        f'⚔️ قدرت: {int(p.get("power") or 0):,}'
    )
    photo=None
    art_id=user_profile_art_id(target_user.id)
    if art_id:
        art=get_art_template(art_id)
        if art and art.get('photo'):
            photo=art['photo']
            body = f'🖼 آرت پروفایل: <b>{html.escape(art["name"])}</b>\n' + body
    if not photo and p.get('dragon_key'):
        stage={'egg':0,'baby':1,'adult':2}.get(p.get('dragon_stage'),2)
        with db() as c: row=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=?',(p['dragon_key'],stage)).fetchone()
        if row: photo=row['file_id']
    if photo: await reply_asset(msg,photo,caption=body,parse_mode='HTML')
    else: await msg.reply_text(body,parse_mode='HTML')
    return True



async def sticker_router(update,context):
    if not update.message or not update.message.sticker: return
    # Owner setting boss attack phrase to a sticker
    if update.effective_chat.type=='private' and is_owner(update.effective_user):
        flow,_=owner_state(update.effective_user.id)
        if flow=='boss_phrase':
            fid=update.message.sticker.file_unique_id
            phrase=f'sticker:{fid}'
            _, pl = owner_state(update.effective_user.id)
            max_power = int(pl.get('boss_user_power', 100))
            base_power = max(1, max_power // 20)
            draft = {
                'name': pl.get('boss_name', 'باس'),
                'bio': pl.get('boss_bio', ''),
                'hp': int(pl.get('boss_hp', 1000)),
                'photo': pl.get('boss_photo'),
                'power': max_power,
                'base_power': base_power,
                'daily_uses': int(pl.get('boss_uses', 2)),
                'guard_hp': 0,
                'guard_max': 0,
                'counter_damage': int(pl.get('boss_counter', 0)),
                'duration': 86400,
                'attack_phrase': phrase,
                'dialogues': '[]',
                'template_id': None,
                'level': 1,
                'owner_id': update.effective_user.id,
            }
            set_owner_state(update.effective_user.id, '', boss_draft=draft)
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton('✅ اوکیه', callback_data='owner_boss_save'),
                 InlineKeyboardButton('✏️ ویرایش', callback_data='owner_boss')],
                [InlineKeyboardButton('❌ لغو', callback_data='owner_cancel')]
            ])
            await update.message.reply_text(
                f"پیش‌نمایش باس:\n🐉 <b>{html.escape(draft['name'])}</b>\n"
                f"عبارت حمله: استیکر ذخیره شد\n"
                f"❤️ جان: {draft['hp']:,}\n💢 ضدحمله: {draft['counter_damage']:,}",
                parse_mode='HTML', reply_markup=kb)
            return
    if update.effective_chat.type=='private': return
    if not update.message.reply_to_message: return
    group_tracker(update)
    file_unique = update.message.sticker.file_unique_id
    file_id = update.message.sticker.file_id
    # Match owned boss attack_phrase stored as sticker:<file_unique_id>
    with db() as c:
        owned=c.execute("SELECT * FROM player_bosses WHERE owner_id=? AND active=1 AND (attack_phrase=? OR attack_phrase=?) ORDER BY id DESC LIMIT 1",
                        (update.effective_user.id, f'sticker:{file_unique}', f'sticker:{file_id}')).fetchone()
    if owned:
        await owned_boss_attack(update,context,owned); return
    # Group boss custom phrase as sticker
    with db() as c:
        linked=c.execute('SELECT event_id FROM boss_messages WHERE chat_id=? AND message_id=?',
                         (update.effective_chat.id, update.message.reply_to_message.message_id)).fetchone()
        if linked:
            ev=c.execute('SELECT attack_phrase FROM boss_events WHERE id=?',(linked['event_id'],)).fetchone()
            phrase=str(ev['attack_phrase'] or '') if ev else ''
            if phrase.startswith('sticker:') and (file_unique in phrase or file_id in phrase):
                await attack_boss(update,context)


async def text_router(update,context):
    if not update.message or not update.message.text: return
    if update.effective_chat.type=='private' and (update.message.text or '').strip().casefold() in ('لغو','انصراف','cancel','/cancel'):
        flow=owner_state(update.effective_user.id)[0] if is_owner(update.effective_user) else ''
        if flow or bool(getattr(context,'user_data',None)):
            if is_owner(update.effective_user): clear_owner_state(update.effective_user.id)
            try: context.user_data.clear()
            except Exception: pass
            await update.message.reply_text('✅ عملیات به‌طور کامل لغو شد؛ مرحله‌ها و داده‌های موقت پاک شدند. اطلاعات و وسایل قبلی حذف نشدند. هر زمان خواستی از اول شروع کن.',reply_markup=owner_keyboard(update.effective_user.id) if is_owner(update.effective_user) else None)
            return
    if is_owner(update.effective_user):
        current_flow,_=owner_state(update.effective_user.id)
        if current_flow and not owner_can_flow(update.effective_user.id,current_flow):
            clear_owner_state(update.effective_user.id)
        if current_flow=='start_help_confirm': return
    if is_owner(update.effective_user) and (getattr(update.message,'forward_origin',None) or getattr(update.message,'forward_from_chat',None)):
        return
    group_tracker(update)

    # Claim art with plain /dragon reply
    if update.effective_chat.type in ('group','supergroup') and update.message.reply_to_message:
        tnorm = update.message.text.strip().lower()
        if tnorm in ('/dragon', 'dragon', '/dragon@' + (context.bot.username or '').lower()):
            claim = get_art_claim(update.effective_chat.id, update.message.reply_to_message.message_id)
            mid = update.message.reply_to_message.message_id
            chat_id = update.effective_chat.id
            if claim:
                art, err = claim_art(update.effective_user.id, claim['art_id'],chat_id,mid,update.effective_user.full_name)
                if err:
                    if str(err).startswith('TAKEN:'):
                        await update.message.reply_text(art_claim_taken_text((get_art_template(claim['art_id']) or {'name':'این آرت'})['name'],str(err).split(':',1)[1]),parse_mode='HTML')
                    else: await update.message.reply_text(err)
                    return
                text = art_claim_success_text(art['name'],update.effective_user.full_name,art['collection_total'])
                await update.message.reply_text(text, parse_mode='HTML')
                return

    if update.effective_chat.type=='private': sync_player_identity(update.effective_user)
    phrase_edit=context.user_data.get('boss_phrase_edit')
    if phrase_edit and update.effective_chat.type=='private':
        phrase=' '.join(update.message.text.strip().split())[:50]
        if not phrase:
            await update.message.reply_text('عبارت نمی‌تواند خالی باشد.'); return
        with db() as c:
            duplicate=c.execute('SELECT 1 FROM player_bosses WHERE owner_id=? AND active=1 AND lower(attack_phrase)=lower(?) AND id<>?',(update.effective_user.id,phrase,int(phrase_edit))).fetchone()
            if duplicate:
                await update.message.reply_text('این عبارت برای یکی دیگر از باس‌هایت استفاده شده؛ عبارت دیگری انتخاب کن.'); return
            c.execute('UPDATE player_bosses SET attack_phrase=? WHERE id=? AND owner_id=? AND active=1',(phrase,int(phrase_edit),update.effective_user.id))
        context.user_data.pop('boss_phrase_edit',None)
        await update.message.reply_text(f'✅ عبارت حمله باس تغییر کرد: <code>{html.escape(phrase)}</code>',parse_mode='HTML')
        return
    art_sell_owned=context.user_data.get('art_sell_owned')
    if art_sell_owned and update.effective_chat.type=='private':
        try:
            price=normalize_user_integer(update.message.text)
        except ValueError:
            await update.message.reply_text('❌ قیمت معتبر نیست. فقط عدد صحیح بفرست؛ مثال: 1000',parse_mode='HTML'); return
        if price<1:
            await update.message.reply_text('قیمت نامعتبر است.'); return
        if price>200000:
            await update.message.reply_text('حداکثر قیمت فروش آرت 200٬000 سکه است.'); return
        oid=int(art_sell_owned)
        with db() as c:
            row=c.execute('SELECT o.*, a.name AS art_name FROM art_owned o JOIN art_templates a ON a.id=o.art_id WHERE o.id=? AND o.user_id=?',(oid,update.effective_user.id)).fetchone()
            if not row:
                await update.message.reply_text('این آرت مال تو نیست.'); return
            c.execute('INSERT INTO art_market(seller_id,art_owned_id,art_id,price,created_at) VALUES(?,?,?,?,?) ON CONFLICT(art_owned_id) DO UPDATE SET price=excluded.price,created_at=excluded.created_at',
                      (update.effective_user.id, oid, row['art_id'], price, int(time.time())))
        context.user_data.pop('art_sell_owned', None)
        context.user_data.pop('art_sell_prompt_message_id', None)
        context.user_data.pop('art_sell_prompt_chat_id', None)
        await update.message.reply_text(f'<b>{html.escape(str(row["art_name"]))} به قیمت {price:,} به فروش گذاشته شد !</b>',parse_mode='HTML'); return
    bank_action=context.user_data.get('bank_action')
    if bank_action and update.effective_chat.type=='private':
        raw=update.message.text.strip()
        p=player_for(update.effective_user)
        if raw.casefold() in ('همه','all'):
            amount=int(p['coins'] if bank_action=='bank_deposit' else p['bank'])
        else:
            try: amount=normalize_user_integer(raw)
            except ValueError:
                await update.message.reply_text('❌ مقدار نامعتبر است؛ فقط عدد صحیح یا «همه» بفرست.',reply_markup=bank_keyboard(update.effective_user.id)); return
        source='coins' if bank_action=='bank_deposit' else 'bank'
        if amount<=0 or amount>int(p[source]):
            await update.message.reply_text(f'❌ مقدار باید بین 1 و {int(p[source]):,} باشد.',reply_markup=bank_keyboard(update.effective_user.id)); return
        if bank_action=='bank_deposit':
            with db() as c:
                changed=c.execute('UPDATE players SET coins=coins-?,bank=bank+? WHERE user_id=? AND coins>=?',(amount,amount,update.effective_user.id,amount)).rowcount
            result=f'📥 {amount:,} سکه تو صندوقچه گذاشته شد.'
        else:
            with db() as c:
                changed=c.execute('UPDATE players SET bank=bank-?,coins=coins+? WHERE user_id=? AND bank>=?',(amount,amount,update.effective_user.id,amount)).rowcount
            result=f'📤 {amount:,} سکه از صندوقچه برداشته شد.'
        if not changed:
            fresh=player_for(update.effective_user)
            available=int(fresh['coins'] if bank_action=='bank_deposit' else fresh['bank'])
            await update.message.reply_text(f'❌ موجودی تغییر کرده؛ مبلغ باید حداکثر <b>{available:,}</b> باشد. دوباره تلاش کن.',parse_mode='HTML',reply_markup=bank_keyboard(update.effective_user.id)); return
        context.user_data.pop('bank_action',None)
        context.user_data.pop('bank_prompt_message_id',None)
        context.user_data.pop('bank_prompt_chat_id',None)
        fresh=player_for(update.effective_user)
        await update.message.reply_text(f'✅ {result}\n💰 کیف پول: {fresh["coins"]:,} 🪙\n🔐 صندوقچه: {fresh["bank"]:,} 🪙',reply_markup=bank_keyboard(update.effective_user.id)); return
    if await clan_creation_text(update,context): return
    if is_owner(update.effective_user) and update.effective_chat.type=='private' and owner_state(update.effective_user.id)[0] in ('owner_add','owner_remove'):
        await owner_asset_text(update,owner_state(update.effective_user.id)[0]); return
    if is_owner(update.effective_user) and update.effective_chat.type=='private':
        _ow_flow, _ = owner_state(update.effective_user.id)
        if _ow_flow:
            if _ow_flow in ('custom_dragon_images','custom_edit_photos','custom_edit_single_photo','owner_fusion_photo','explore_image','welcome_image','panel_asset_upload','start_private_photo','exclusive_dragon_images','art_photo','art_edit_photo','boss_photo') and not (_ow_flow=='panel_asset_upload' and (update.message.text or '').strip()=='حذف'):
                await update.message.reply_text(
                    'در این مرحله باید عکس بفرستی (نه متن).\n'
                    'اگر اشتباهی آمدی /start بزن تا از اول شروع شود.'
                )
                return
            await owner_text(update, context)
            return
    normalized=' '.join(update.message.text.replace('🐉','').strip().split())
    normalized_fa=normalized.replace('ي','ی').replace('ك','ک')
    if normalized_fa in ('گزارش خاموش','گزارش روشن'):
        if not is_main_owner(update.effective_user.id):
            return
        value='0' if normalized_fa=='گزارش خاموش' else '1'
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('owner_live_reports',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(value,))
            c.execute('INSERT INTO owner_audit(owner_id,action,details,created_at) VALUES(?,?,?,?)',(update.effective_user.id,'reports_toggle',('off' if value=='0' else 'on'),int(time.time())))
        await update.message.reply_text('گزارش زنده خاموش شد.' if value=='0' else 'گزارش زنده روشن شد.')
        return

    # Black Magic: reply-to-player, consume one item, then apply configurable timed strikes.
    if update.effective_chat.type in ('group','supergroup') and normalized_fa in ('جادوی سیاه','black magic'):
        msg=update.message; caster=update.effective_user; target_msg=msg.reply_to_message
        if not target_msg or not target_msg.from_user or target_msg.from_user.is_bot or target_msg.from_user.id==caster.id:
            await msg.reply_text('برای اجرای جادوی سیاه، روی پیام یک بازیکن ریپلای کن و «جادوی سیاه» بنویس.'); return
        target=target_msg.from_user
        with db() as c: ice_state=c.execute('SELECT frozen_until FROM pvp_status WHERE user_id=?',(caster.id,)).fetchone()
        if ice_state and int(ice_state['frozen_until'])>int(time.time()):
            await msg.reply_text('<b>'+ice_block_message()+'</b>',parse_mode='HTML'); return
        caster_player=player_for(caster); target_player=player_for(target)
        magic_level=setting_int('weapon_unlock_black_magic',int(WEAPON_CATALOG['black_magic']['level']),1,2000)
        if int(caster_player.get('level',1))<magic_level:
            await msg.reply_text(f'<b>🔒 جادوی سیاه تا سطح {magic_level} قفل است.</b>',parse_mode='HTML'); return
        if not can_battle_dragon(target_player):
            await msg.reply_text('<b>اژدهایی برای حمله نداره چطور دلت میاد ؟ 🥀</b>',parse_mode='HTML'); return
        hits=setting_int('black_magic_hits',3,1,20)
        dmin=setting_int('black_magic_damage_min',20,1,100000)
        dmax=setting_int('black_magic_damage_max',70,dmin,100000)
        interval=setting_int('black_magic_interval',3,1,3600)
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            inv=c.execute("SELECT amount FROM inventory WHERE user_id=? AND item='black_magic'",(caster.id,)).fetchone()
            if not inv or int(inv['amount'])<1:
                await msg.reply_text('🌑 جادوی سیاه نداری؛ از فروشگاه تهیه کن.'); return
            c.execute("UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item='black_magic' AND amount>0",(caster.id,))
        create_local_backup(force=True)
        for hit_index in range(hits):
            if hit_index: await asyncio.sleep(interval)
            with db() as c:
                current=c.execute('SELECT hp,max_hp,dead_until FROM players WHERE user_id=?',(target.id,)).fetchone()
                if not current or int(current['hp'])<=0 or int(current['dead_until'] or 0)>int(time.time()): break
                damage=random.randint(dmin,dmax)
                new_hp=max(0,int(current['hp'])-damage)
                c.execute('UPDATE players SET hp=?,dead_until=CASE WHEN ?=0 THEN ? ELSE dead_until END WHERE user_id=?',(new_hp,new_hp,int(time.time())+PVP_RESPAWN_SECONDS,target.id))
                c.execute('UPDATE dragon_owned SET hp=? WHERE user_id=? AND is_active=1',(new_hp,target.id))
            template=get_setting('black_magic_text') or 'جادوی سیاه روی اسم_حریف اعمال شد!\n🕸️ دمیج وارد شده: دمیج\n❤️ جان: جان_فعلی / جان_کل'
            rendered=(html.escape(str(template)).replace('اسم_حریف',html.escape(target.full_name)).replace('مقدار_دمیج',str(damage)).replace('{damage}',str(damage)).replace('دمیج وارد شده: دمیج',f'دمیج وارد شده: {damage}').replace('جان_فعلی',f'{new_hp:,}').replace('جان_کل',f'{int(current["max_hp"]):,}'))
            await msg.reply_text('<b>'+rendered+'</b>',parse_mode='HTML')
            if new_hp<=0: break
        return

    # ===== سیستم هیل گروهی =====
    if update.effective_chat.type in ('group','supergroup') and normalized_fa in ('هیل','heal','هیل کن','درمان'):
        uid = update.effective_user.id
        with db() as c: st=c.execute('SELECT frozen_until FROM pvp_status WHERE user_id=?',(uid,)).fetchone()
        if st and int(st['frozen_until'])>int(time.time()):
            await update.message.reply_text('<b>'+ice_block_message()+'</b>',parse_mode='HTML'); return
        p = player_for(update.effective_user)
        if not p.get('has_dragon') or p.get('dragon_stage') == 'egg':
            await update.message.reply_text('برای استفاده از هیل باید اژدها داشته باشی.'); return
        now = int(time.time())
        max_heals = 5
        with db() as c:
            row = c.execute("SELECT value FROM settings WHERE key=?", (f'heal_boxes_{uid}',)).fetchone()
            used = int(row['value']) if row else 0
            cd_row = c.execute("SELECT value FROM settings WHERE key=?", (f'heal_cd_{uid}',)).fetchone()
            cd_until = int(cd_row['value']) if cd_row else 0
            if used >= max_heals:
                if now < cd_until:
                    left = cd_until - now
                    await update.message.reply_text(
                        f'فعلا جعبه هیل‌هات تموم شده {max_heals}/0\n'
                        f'⏳ {left//60} دقیقه و {left%60} ثانیه دیگه امتحان کن.'
                    )
                    return
                used = 0
                c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                          (f'heal_boxes_{uid}', '0'))
            if int(p['hp']) >= int(p['max_hp']):
                await update.message.reply_text('❤️ خونت کامل است؛ نیازی به هیل نداری.'); return
            missing = max(0, int(p['max_hp']) - int(p['hp']))
            remaining_boxes = max_heals - used
            heal_amount = max(15, int(missing / max(1, remaining_boxes)))
            heal_amount = min(heal_amount, missing)
            new_hp = min(int(p['max_hp']), int(p['hp']) + heal_amount)
            c.execute('UPDATE players SET hp=? WHERE user_id=?', (new_hp, uid))
            c.execute('UPDATE dragon_owned SET hp=? WHERE user_id=? AND is_active=1', (new_hp, uid))
            used += 1
            c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                      (f'heal_boxes_{uid}', str(used)))
            if used >= max_heals:
                c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                          (f'heal_cd_{uid}', str(now + 5 * 60)))
        short_lines = [
            f'❤️ +{heal_amount} هیل شد',
            f'🩹 زخم‌ها التیام یافت (+{heal_amount})',
            f'✨ انرژی حیاتی برگشت (+{heal_amount})',
            f'🐉 اژدها نفس تازه کرد (+{heal_amount})',
        ]
        left_boxes = max_heals - used
        await update.message.reply_text(
            f'{random.choice(short_lines)}\n'
            f'❤️ {new_hp:,}/{int(p["max_hp"]):,}\n'
            f'📦 جعبه هیل: {max_heals}/{left_boxes}'
        )
        return

    if normalized_fa in ('آرت من', 'ارت من'):
        await show_active_art(update.message, update.effective_user.id)
        return
    if normalized_fa in ('کالکشن ارت', 'کالکشن آرت'):
        await open_art_home(update.message, update.effective_user.id)
        return
    if normalized_fa in ('بازار ارت', 'بازار آرت'):
        await show_art_market(update.message, update.effective_user.id, 0)
        return
    if normalized_fa in ('ارت فروش', 'آرت فروش', 'فروش ارت های من', 'لیست فروش ارت'):
        await show_my_art_listings(update.message, update.effective_user.id)
        return
    if normalized_fa in ('امار من', 'آمار من'):
        class _U: pass
        fake=update.effective_message
        # reuse profile for self without reply by temporary inject
        p=player_for(update.effective_user)
        title=title_text(p['level'])
        title_bit=f'🏅 {html.escape(title)}' if title!='بی‌لقب' else '🏅 بدون لقب'
        body=(
            f'👤 <b>{html.escape(update.effective_user.full_name)}</b>\n'
            f'🆔 <code>{update.effective_user.id}</code>\n'
            f'{title_bit}\n'
            f'🐉 اژدها: <b>{html.escape(p.get("dragon_name") or "ندارد")}</b>\n'
            f'⭐ سطح: <b>{int(p.get("level") or 1)}</b>\n'
            f'🪙 سکه: <b>{int(p.get("coins") or 0):,}</b>\n'
            f'❤️ جان: {int(p.get("hp") or 0):,}/{int(p.get("max_hp") or 0):,}\n'
            f'⚔️ قدرت: {int(p.get("power") or 0):,}'
        )
        photo=None
        art_id=user_profile_art_id(update.effective_user.id)
        if art_id:
            art=get_art_template(art_id)
            if art and art.get('photo'):
                photo=art['photo']
                body=f'🖼 آرت پروفایل: <b>{html.escape(art["name"])}</b>\n'+body
        if photo: await reply_asset(update.message,photo,caption=body,parse_mode='HTML')
        else: await update.message.reply_text(body, parse_mode='HTML')
        return
    if normalized_fa in ('من', 'پروفایل من', 'اطلاعات من'):
        p = player_for(update.effective_user)
        await update.message.reply_text(player_profile_html(update.effective_user, p), parse_mode='HTML')
        return
    if normalized_fa in ('برترین', 'برترین ها', 'برترین‌ها', 'رتبه', 'لیدربورد'):
        await update.message.reply_text(
            '🏆 <b>تالار برترین‌های قلمرو</b>\nدسته را انتخاب کن:',
            parse_mode='HTML',
            reply_markup=leaderboard_keyboard(update.effective_user.id)
        )
        return
    if normalized_fa in ('اسکواد','قبیله من','اسکواد من','قبیله'):
        own=get_user_clan(update.effective_user.id)
        if not own:
            await update.message.reply_text('عضو هیچ قبیله‌ای نیستی. قبیله‌ها عمومی نیستند و فقط با دعوت می‌توانی عضو شوی.',reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton('➕ ساخت قبیله',callback_data=user_cb(update.effective_user.id,'clan_create'))]])); return
        await send_clan_profile_message(update.message,update.effective_user.id,int(own['id']))
        return


    if update.effective_chat.type in ('group','supergroup') and update.message.reply_to_message and normalized_fa in ('دعوت اسکواد','دعوت قبیله'):
        own=get_user_clan(update.effective_user.id)
        if not own or int(own['owner_id'])!=int(update.effective_user.id):
            await update.message.reply_text('فقط رییس قبیله می‌تواند دعوت کند.'); return
        target=update.message.reply_to_message.from_user
        if not target or target.is_bot:
            await update.message.reply_text('هدف معتبر نیست.'); return
        if get_user_clan(target.id):
            await update.message.reply_text('این بازیکن عضو قبیله دیگری است.'); return
        with db() as c:
            count=int(c.execute('SELECT COUNT(*) FROM clan_members WHERE clan_id=?',(own['id'],)).fetchone()[0])
            if count>=int(own['max_members'] or 50):
                await update.message.reply_text('ظرفیت قبیله پر شده است.'); return
            c.execute("INSERT INTO clan_invites(clan_id,inviter_id,invitee_id,status,created_at) VALUES(?,?,?,'pending',?) ON CONFLICT(clan_id,invitee_id,status) DO UPDATE SET inviter_id=excluded.inviter_id,created_at=excluded.created_at",(own['id'],update.effective_user.id,target.id,int(time.time())))
            inv=c.execute("SELECT id FROM clan_invites WHERE clan_id=? AND invitee_id=? AND status='pending'",(own['id'],target.id)).fetchone()
        kb=InlineKeyboardMarkup([[InlineKeyboardButton('❌ رد کردن',callback_data=user_cb(target.id,f'clan_invite_reject_{inv["id"]}')),InlineKeyboardButton('✅ پیوستن',callback_data=user_cb(target.id,f'clan_invite_accept_{inv["id"]}'))]])
        try:
            await context.bot.send_message(target.id,f'<b>{html.escape(update.effective_user.full_name)}</b> تو را به قبیله <b>{html.escape(own["name"])}</b> دعوت کرده !\n\nآیا می‌پذیری؟',parse_mode='HTML',reply_markup=kb)
            await update.message.reply_text('✅ دعوت در پیام خصوصی بازیکن ارسال شد.')
        except Exception:
            await update.message.reply_text('❌ دعوت ارسال نشد؛ بازیکن باید ابتدا ربات را در خصوصی با /start فعال کند.')
        return


    if update.effective_chat.type in ('group','supergroup') and update.message.reply_to_message:
        if normalized_fa in ('اژدهای این','اژدهای اینو','اژدهای این شخص','اژدهای این ربات'):
            await show_replied_player_info(update,'dragon'); return
        if normalized_fa in ('امار این','آمار این','امار اینو','آمار اینو','مشخصات این'):
            await show_replied_player_info(update,'stats'); return
    if normalized in ('رینگ اژدها','رینگ','اژدها رینگ','اژدهارینگ'):
        p=player_for(update.effective_user); await show_ring(update.message,update.effective_user.id,p,show_back=False); return
    if normalized.startswith('تبدیل'):
        parts=normalized.split()
        if len(parts)!=2 or not parts[1].isdigit(): await update.message.reply_text('قالب: تبدیل 1000'); return
        amount=int(parts[1]); p=player_for(update.effective_user)
        if amount<=0 or amount>p['diamonds']: await update.message.reply_text('💎 موجودی الماس کافی نیست.'); return
        coins=amount*100
        with db() as c: c.execute('UPDATE players SET diamonds=diamonds-?,coins=coins+? WHERE user_id=? AND diamonds>=?',(amount,coins,update.effective_user.id,amount))
        await update.message.reply_text(f'✅ {amount:,} الماس به {coins:,} سکه تبدیل شد.'); return

    if is_dragon_panel_request(normalized):
        if is_owner(update.effective_user) and update.effective_chat.type=='private' and normalized in ('اژدها','پنل اژدها','پنل','/ezh','پنل من','پنلم'):
            await update.message.reply_text('🛠 پنل مالک DRAGON REALM V5',reply_markup=owner_keyboard(update.effective_user.id))
        else:
            p=player_for(update.effective_user)
            await send_user_panel(update.message, update.effective_user, '🐉 <b>پنل اژدها</b>\n'+player_profile_html(update.effective_user, p))
        return
    # A reply containing a currency amount transfers it to the replied-to player.
    if update.effective_chat.type in ('group','supergroup') and update.message.reply_to_message and update.message.reply_to_message.from_user:
        if await transfer_currency_from_reply(update,context): return

    # Magic activations in groups
    magic_raw=' '.join(update.message.text.strip().split())
    if update.effective_chat.type in ('group','supergroup') and magic_raw in ('Protection Magic','Black Magic','جادوی حفاظت','جادوی سیاه'):
        with db() as c:
            inv=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(update.effective_user.id, magic_raw)).fetchone()
            if not inv or int(inv['amount'])<1:
                await update.message.reply_text('Magic item not found in your Equipment.'); return
            c.execute('UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item=? AND amount>0',(update.effective_user.id, magic_raw))
            if magic_raw in ('جادوی حفاظت','Protection Magic'):
                c.execute('INSERT INTO magic_effects(user_id,effect,charges,expires_at) VALUES(?,?,?,?) ON CONFLICT(user_id,effect) DO UPDATE SET charges=excluded.charges,expires_at=excluded.expires_at',
                          (update.effective_user.id,'shield',1,int(time.time())+1800))
                await update.message.reply_text('🛡 Protection Magic activated! 35% reflected damage for 30 minutes.')
            else:
                c.execute('INSERT INTO magic_effects(user_id,effect,charges,expires_at) VALUES(?,?,?,?) ON CONFLICT(user_id,effect) DO UPDATE SET charges=3,expires_at=0',
                          (update.effective_user.id,'black',3,0))
                await update.message.reply_text('🌑 Black Magic activated! Your next 3 attacks deal damage over time.')
        return

    # Solo attack phrases without reply → small coin reward with anti-spam
    solo_phrases=('اژدها حمله','اژدهاحمله','حمله اژدها')
    norm_solo=' '.join(update.message.text.replace('🐉','').strip().lower().split())
    if update.effective_chat.type in ('group','supergroup') and not update.message.reply_to_message and norm_solo in solo_phrases:
        uid=update.effective_user.id
        now=int(time.time())
        last=get_setting(f'solo_atk_{uid}')
        if last and now-int(last)<300:
            await update.message.reply_text('⏳ هر 5 دقیقه یک‌بار می‌تونی این کار رو بکنی.'); return
        # soft ban tracker
        count_key=f'solo_spam_{uid}_{time.strftime("%Y%m%d%H")}'
        cnt=int(get_setting(count_key) or 0)+1
        with db() as c:
            c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(count_key,str(cnt)))
            c.execute('INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value',(f'solo_atk_{uid}',str(now)))
        if cnt>=12:
            with db() as c:
                c.execute('INSERT OR REPLACE INTO banned_users(user_id,username,first_name,banned_by,banned_at,reason) VALUES(?,?,?,?,?,?)',
                          (uid, update.effective_user.username or '', update.effective_user.full_name or '', 0, now, 'اسپم حمله بدون ریپلای'))
            await update.message.reply_text('⛔ به‌خاطر اسپم برای 1 روز از بازی محروم شدی.'); return
        reward=random.randint(40,140)
        lines=[
            f'یه انسان که داشت از پشت بهت نزدیک می‌شد رو کشتی +{reward} سکه',
            f'یکی داشت آروم‌آروم به سمتت میومد که بهت حمله کنه ولی تو سریع‌تر بودی +{reward} سکه',
            f'سایه مشکوکی رو دیدی و قبل از حمله نابودش کردی +{reward} سکه',
            f'یه غارتگر مخفی رو غافلگیر کردی +{reward} سکه',
            f'کمین دشمن رو به هم زدی +{reward} سکه',
        ]
        update_player(uid, coins=player_for(update.effective_user)['coins']+reward)
        await update.message.reply_text(random.choice(lines)); return


    # Gift code redeem (any chat)
    code_try = ''.join(update.message.text.strip().split()).upper()
    if 3 <= len(code_try) <= 40 and not code_try.startswith('/'):
        with db() as c:
            g = c.execute('SELECT * FROM gift_codes WHERE code=? COLLATE NOCASE', (code_try,)).fetchone()
        if g:
            stored_code=g['code']
            if not int(g['is_active'] if 'is_active' in g.keys() else 1) or int(g['expired_at'] if 'expired_at' in g.keys() else 0):
                await update.message.reply_text('⛔ این کد غیرفعال یا منقضی شده است؛ دریافت جدید ممکن نیست. جایزه دارندگان قبلی محفوظ است.'); return
            if int(g['used'] or 0) >= int(g['max_uses'] or 1):
                await update.message.reply_text('این کد قبلاً استفاده شده.'); return
            if g['reward_type'] in ('pending', '', None):
                await update.message.reply_text('این کد هنوز به جایزه‌ای وصل نشده.'); return
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                c.execute('UPDATE gift_codes SET used=used+1, first_claimer=COALESCE(first_claimer,?) WHERE code=? AND used<max_uses',
                          (update.effective_user.id, stored_code))
                changed = c.execute('SELECT changes()').fetchone()[0]
                if not changed:
                    c.rollback()
                elif g['reward_type']=='dragon':
                    stock_row=c.execute('SELECT stock_remaining,gift_remaining FROM custom_dragons WHERE dragon_key=?',(g['reward_key'],)).fetchone()
                    if stock_row:
                        stock_left=int(stock_row['stock_remaining'] if stock_row['stock_remaining'] is not None else -1)
                        gift_left=int(stock_row['gift_remaining'] if stock_row['gift_remaining'] is not None else -1)
                        if (stock_left>=0 and stock_left<=0) or (gift_left>=0 and gift_left<=0):
                            c.rollback()
                            await update.message.reply_text('⛔ سهمیه این اژدهای محدود تمام شده است؛ کد فعلاً قابل دریافت نیست.'); return
                        if stock_left>=0: c.execute('UPDATE custom_dragons SET stock_remaining=stock_remaining-1 WHERE dragon_key=? AND stock_remaining>0',(g['reward_key'],))
                        if gift_left>=0: c.execute('UPDATE custom_dragons SET gift_remaining=gift_remaining-1 WHERE dragon_key=? AND gift_remaining>0',(g['reward_key'],))
                    # Consume the code, finite dragon stock, and the actual egg in one transaction.
                    uid=update.effective_user.id
                    key=g['reward_key']
                    had_before=c.execute('SELECT 1 FROM dragon_owned WHERE user_id=? AND dragon_key=? UNION SELECT 1 FROM user_eggs WHERE user_id=? AND dragon_key=? LIMIT 1',(uid,key,uid,key)).fetchone() is not None
                    egg_cur=c.execute('INSERT INTO user_eggs(user_id,dragon_key,acquired_at,hatched) VALUES(?,?,?,0)',(uid,key,int(time.time())))
                    c.execute('INSERT INTO gift_code_claims(code,user_id,dragon_key,egg_id,was_owned_before,claimed_at) VALUES(?,?,?,?,?,?)',(stored_code,uid,key,int(egg_cur.lastrowid),1 if had_before else 0,int(time.time())))
            if not changed:
                await update.message.reply_text('این کد قبلاً استفاده شده.'); return
            uid = update.effective_user.id
            if g['reward_type'] == 'dragon':
                key = g['reward_key']
                d = dragon_meta(key)
                # auto expand slot if full
                if player_dragon_count(uid) >= player_slot_count(uid):
                    with db() as c:
                        c.execute('INSERT INTO player_slots(user_id,slots) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET slots=MIN(15,slots+1)',
                                  (uid, player_slot_count(uid)+1))
                egg_photo=None
                with db() as c:
                    row=c.execute('SELECT file_id FROM dragon_assets WHERE dragon_key=? AND stage_index=0',(key,)).fetchone()
                    if row: egg_photo=row['file_id']
                caption=f'اژدهای <b>{html.escape(d.get("name",key))}</b> رو برنده شدی 🎁'
                if egg_photo:
                    await reply_asset(update.message,egg_photo,caption=caption,parse_mode='HTML')
                else:
                    await update.message.reply_text(caption, parse_mode='HTML')
            elif g['reward_type'] == 'coins':
                amount = int(g['reward_amount'] or 0)
                if amount < 1:
                    await update.message.reply_text('مبلغ جایزه نامعتبر است.'); return
                with db() as c:
                    c.execute('UPDATE players SET coins=coins+? WHERE user_id=?', (amount, uid))
                await update.message.reply_text(f'🎁 {amount:,} سکه به موجودی‌ات اضافه شد!')
            elif g['reward_type'] == 'boss':
                try:
                    tid=int(g['reward_key'])
                except Exception:
                    await update.message.reply_text('جایزه باس نامعتبر است.'); return
                with db() as c:
                    t=c.execute('SELECT * FROM boss_templates WHERE id=?',(tid,)).fetchone()
                    if not t:
                        await update.message.reply_text('باس پیدا نشد.'); return
                    already_boss=c.execute('SELECT 1 FROM player_bosses WHERE owner_id=? AND boss_code=? COLLATE NOCASE',(uid,t['boss_code'])).fetchone()
                    if already_boss:
                        duplicate_bonus=max(500,int(t['reward_coins'] or 5000)//10)
                        c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(duplicate_bonus,uid))
                    else:
                        c.execute('UPDATE player_bosses SET active=0 WHERE owner_id=?',(uid,))
                        c.execute(
                            "INSERT INTO player_bosses(owner_id,name,power,hp,max_hp,guard_hp,guard_max,daily_uses,attack_phrase,level,dialogues,active,created_at,boss_code) "
                            "VALUES(?,?,?,?,?,?,?,?,?,?,?,1,?,?)",
                            (uid,t['name'],t['power'],t['max_hp'],t['max_hp'],t['guard_max'],t['guard_max'],
                             t['daily_uses'],t['attack_phrase'],t['level'],t['dialogues'],int(time.time()),t['boss_code']))
                if already_boss:
                    await update.message.reply_text(f'باس «{html.escape(t["name"])}» رو از قبل داشتی؛ {duplicate_bonus:,} سکه گرفتی 🎁',parse_mode='HTML')
                else:
                    await update.message.reply_text(f'باس <b>{html.escape(t["name"])}</b> رو برنده شدی 🎁', parse_mode='HTML')
            else:
                await update.message.reply_text('جایزه نامشخص بود.')
            return


    # Peace treaty: صلح 500 7
    if update.effective_chat.type in ('group','supergroup') and update.message.reply_to_message and update.message.reply_to_message.from_user:
        m = re.fullmatch(r'صلح\s+(\d+)\s+(\d+)', update.message.text.strip())
        if m:
            amount=int(m.group(1)); days=int(m.group(2))
            target=update.message.reply_to_message.from_user
            if target.is_bot or target.id==update.effective_user.id:
                await update.message.reply_text('هدف پیمان معتبر نیست.'); return
            if days<1 or days>30 or amount<1:
                await update.message.reply_text('مقدار یا روز نامعتبر است.'); return
            now=int(time.time())
            with db() as c:
                cd=c.execute('SELECT until_at FROM peace_cooldown WHERE user_id=?',(update.effective_user.id,)).fetchone()
                if cd and int(cd['until_at'])>now:
                    await update.message.reply_text(f'تا {int(cd["until_at"])-now} ثانیه دیگر نمی‌توانی پیمان جدید ببندی.'); return
            src=player_for(update.effective_user)
            title=title_text(src['level'])
            title_bit=f' {html.escape(title)}' if title!='بی‌لقب' else ''
            kb=InlineKeyboardMarkup([
                [InlineKeyboardButton('✅ برقرار کردن', callback_data=f'peace_yes_{update.effective_user.id}_{target.id}_{amount}_{days}')],
                [InlineKeyboardButton('❌ نه', callback_data=f'peace_no_{update.effective_user.id}_{target.id}')]
            ])
            await update.message.reply_to_message.reply_text(
                f"🤝 <b>پیشنهاد پیمان دوستی</b>" + chr(10) +
                f"از طرف: <b>{html.escape(update.effective_user.full_name)}</b>{title_bit}" + chr(10)+chr(10) +
                f"⏳ مدت پیمان: <b>{days}</b> روز" + chr(10) +
                f"💰 جریمه شکستن پیمان: <b>{amount:,}</b> سکه" + chr(10)+chr(10) +
                "اگر قبول کنی تا پایان مهلت نمی‌توانید به هم حمله کنید." + chr(10) +
                "در صورت حمله، پیمان می‌شکند و جریمه از مهاجم به طرف مقابل منتقل می‌شود." + chr(10)+chr(10) +
                "این پیمان را می‌پذیری؟",
                parse_mode='HTML', reply_markup=kb)
            return

    attack_text=' '.join(update.message.text.replace('🐉','').strip().lower().split())
    if update.effective_chat.type!='private' and not update.message.reply_to_message and attack_text in ('اژدها حمله','اژدهاحمله','حمله اژدها'):
        p0=player_for(update.effective_user)
        if not can_battle_dragon(p0):
            await update.message.reply_text('🐉 هنوز اژدهایی نداری؛ با تخم نمی‌توانی حمله کنی.')
        else:
            await update.message.reply_text('برای حمله، روی پیام بازیکن یا باس ریپلای کن.')
        return
    if update.effective_chat.type!='private' and update.message.reply_to_message:
        with db() as c:
            owned=c.execute('SELECT * FROM player_bosses WHERE owner_id=? AND active=1 AND lower(trim(attack_phrase))=? ORDER BY id DESC LIMIT 1',
                            (update.effective_user.id,attack_text)).fetchone()
        if owned:
            await owned_boss_attack(update,context,owned); return
    if update.effective_chat.type!='private' and update.message.reply_to_message:
        linked=None
        with db() as c:
            linked=c.execute('SELECT event_id FROM boss_messages WHERE chat_id=? AND message_id=?',(update.effective_chat.id,update.message.reply_to_message.message_id)).fetchone()
            if linked:
                ev=c.execute('SELECT attack_phrase FROM boss_events WHERE id=?',(linked['event_id'],)).fetchone()
                custom=' '.join(str(ev['attack_phrase'] or '').lower().split()) if ev else ''
            else: custom=''
        if attack_text in ('اژدها حمله','اژدهاحمله','حمله اژدها') or (custom and attack_text==custom):
            if linked or (update.message.reply_to_message.from_user and update.message.reply_to_message.from_user.id==context.bot.id) or update.message.reply_to_message.photo:
                await attack_boss(update,context)
            else:
                await pvp_attack(update,context)

async def skip_cmd(update,context):
    if not await clan_creation_text(update,context):
        await update.message.reply_text('در حال حاضر مرحله‌ای برای رد کردن نداری.')

async def cancel_pending_operation(update,context):
    msg=update.effective_message; user=update.effective_user
    if not msg or not user or update.effective_chat.type!='private': return False
    raw=(msg.text or '').strip().casefold()
    if raw not in ('لغو','انصراف','cancel','/cancel'): return False
    flow=owner_state(user.id)[0] if is_owner(user) else ''
    has_user_data=bool(getattr(context,'user_data',None))
    if not flow and not has_user_data: return False
    if is_owner(user): clear_owner_state(user.id)
    try: context.user_data.clear()
    except Exception: pass
    await msg.reply_text('✅ عملیات به‌طور کامل لغو شد؛ مرحله‌ها و داده‌های موقت پاک شدند. اطلاعات و وسایل قبلی حذف نشدند. هر زمان خواستی از اول شروع کن.',reply_markup=owner_keyboard(user.id) if is_owner(user) else None)
    return True


async def owner_forward_router(update, context):
    """Resolve forwarded channel/group messages while owner is adding forced joins."""
    msg=update.effective_message; user=update.effective_user
    if not msg or not user or not is_owner(user) or update.effective_chat.type!='private':
        return
    if await cancel_pending_operation(update,context):
        raise ApplicationHandlerStop
    flow,payload=owner_state(user.id)
    if flow and not owner_can_flow(user.id,flow):
        clear_owner_state(user.id); return
    if flow in ('start_help_content','start_help_confirm'):
        # This router runs before text/photo routers, so it must persist the actual
        # newest message content here; otherwise the saved guide silently stays old.
        set_owner_state(user.id,'start_help_confirm',
                        help_source_chat=update.effective_chat.id,
                        help_source_message=msg.message_id,
                        help_source_text=(msg.text or msg.caption or ''),
                        help_source_media=bool(msg.photo or msg.document or msg.video or msg.animation or msg.audio or msg.voice))
        await msg.reply_text('پیام راهنمای جدید دریافت شد. برای انتشار همین نسخه «آره، ذخیره کن» را بزن؛ برای صبر کردن «نه، صبر کن» را بزن.',reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton('✅ آره، ذخیره کن',callback_data='owner_help_confirm')],[InlineKeyboardButton('⏳ نه، صبر کن',callback_data='owner_help_wait')]]))
        return
    if flow not in ('force_join_add','force_join_add_forward'):
        return
    origin=getattr(msg,'forward_origin',None)
    chat=getattr(origin,'chat',None) if origin else None
    if not chat:
        chat=getattr(msg,'forward_from_chat',None)
    if not chat:
        return
    chat_id=int(chat.id); title=getattr(chat,'title',None) or getattr(chat,'username',None) or str(chat_id)
    link=''
    username=getattr(chat,'username',None)
    if username: link='https://t.me/'+username
    else:
        try: link=await context.bot.export_chat_invite_link(chat_id)
        except Exception: link=''
    if not link:
        link=payload.get('force_join_link') or ''
    if not link:
        set_owner_state(user.id,'force_join_add_forward',forward_chat_id=chat_id,forward_title=title)
        await msg.reply_text(f'کانال/گروه «{title}» پیدا شد. چون خصوصی است، لینک دعوتش را هم بفرست تا روی دکمه قرار بگیرد.')
        return
    items=get_force_joins(); items=[it for it in items if int(it.get('chat_id') or 0)!=chat_id]
    items.append({'chat_id':chat_id,'title':title,'invite_link':link})
    save_force_joins(items); clear_owner_state(user.id)
    await msg.reply_text(f'✅ «{title}» با شناسه {chat_id} به جوین اجباری اضافه شد.')


async def photo_router(update,context):
    group_tracker(update)
    if is_owner(update.effective_user) and owner_state(update.effective_user.id)[0]=='start_help_confirm':
        return
    # Backup import has priority over game photo workflows.
    if is_owner(update.effective_user) and update.effective_chat.type=='private' and owner_state(update.effective_user.id)[0]=='backup_import_wait':
        try:
            await restore_backup_document(update,context)
        except Exception as exc:
            log.exception('Backup restore failed')
            await update.effective_message.reply_text('❌ بازیابی انجام نشد و دیتابیس فعلی حفظ شد. فایل را بررسی کن یا بکاپ سالم‌تری بفرست.')
        return
    if await clan_creation_photo(update,context): return
    if is_owner(update.effective_user) and update.effective_chat.type=='private' and owner_state(update.effective_user.id)[0]:
        flow,_=owner_state(update.effective_user.id)
        if not owner_can_flow(update.effective_user.id,flow):
            clear_owner_state(update.effective_user.id); return
        try:
            await owner_photo(update,context)
        except Exception as exc:
            log.exception('owner_photo failed: %s', exc)
            try:
                await update.message.reply_text('❌ پردازش عکس خطا داد؛ دوباره بفرست یا از پنل مالک مرحله را از نو شروع کن.')
            except Exception:
                pass
        return



async def replied_dragon_cmd(update, context):
    # Claim art if reply to art drop
    msg = update.effective_message
    if msg and msg.reply_to_message and update.effective_chat.type in ('group','supergroup'):
        claim = get_art_claim(update.effective_chat.id, msg.reply_to_message.message_id)
        mid = msg.reply_to_message.message_id
        chat_id = update.effective_chat.id
        if claim:
            art, err = claim_art(update.effective_user.id, claim['art_id'],chat_id,mid,update.effective_user.full_name)
            if err:
                if str(err).startswith('TAKEN:'):
                    art_info=get_art_template(claim['art_id']) or {'name':'این آرت'}
                    await msg.reply_text(art_claim_taken_text(art_info['name'],str(err).split(':',1)[1]),parse_mode='HTML')
                else: await msg.reply_text(err)
                return
            text = art_claim_success_text(art['name'],update.effective_user.full_name,art['collection_total'])
            await msg.reply_text(text, parse_mode='HTML')
            return
    if update.effective_chat.type=='private':
        await msg.reply_text('این دستور فقط برای دریافت آرت است؛ در گروه روی پیام آرت ریپلای کن.')
        return
    await msg.reply_text('برای دریافت آرت، /dragon را فقط در پاسخ به پیام آرت ارسال کن.')

async def replied_stats_cmd(update, context):
    if update.effective_chat.type=='private':
        await update.effective_message.reply_text('این دستور را در گروه و در پاسخ به پیام یک بازیکن بفرست.')
        return
    await show_replied_player_info(update,'stats')

async def explore_cmd(update,context):
    group_tracker(update)
    uid=update.effective_user.id
    cn,ce,cl=explore_cost('normal'),explore_cost('epic'),explore_cost('legendary')
    def _lab(c):
        return 'رایگان' if c<=0 else f'{c:,} 🪙'
    await update.message.reply_text(bold_visible_numbers(get_setting('explore_text') or '🧭 <b>چطوری کاوشگر؟ شروع کن ببینم</b>'),parse_mode='HTML',reply_markup=InlineKeyboardMarkup([
        [InlineKeyboardButton((f'normal {cn:,} 🪙' if cn>0 else 'normal free'),callback_data=user_cb(uid,'explore_normal'))],
        [InlineKeyboardButton((f'epic {ce:,} 🪙' if ce>0 else 'epic free'),callback_data=user_cb(uid,'explore_epic'))],
        [InlineKeyboardButton((f'legendary {cl:,} 🪙' if cl>0 else 'legendary free'),callback_data=user_cb(uid,'explore_legendary'))],
    ]))
async def shop_cmd(update,context):
    group_tracker(update); uid=update.effective_user.id; p=player_for(update.effective_user); rows=[]
    for key,base in WEAPON_CATALOG.items():
        meta=weapon_meta(key) if base.get('slot')=='weapon' else dict(base)
        price=shop_item_price(key,meta['price']); label=shop_item_label(key,meta['name'])
        required=int(meta.get('level',1)); prefix='🔒 ' if int(p.get('level',1))<required else '🛒 '
        if meta.get('slot')=='weapon':
            row=[InlineKeyboardButton(f'{prefix}{label} · سطح {required} · {price:,} 🪙',callback_data=user_cb(uid,f'weapon_info_shop_{key}')),
                 InlineKeyboardButton('🛒 خرید',callback_data=user_cb(uid,f'buy_{key}'))]
        else:
            row=[InlineKeyboardButton(f'{prefix}{label} · سطح {required} · {price:,} 🪙',callback_data=user_cb(uid,f'buy_{key}'))]
        rows.append(row)
    for key,price,label in (('potion',200,'❤️ معجون هیل کوچک'),('energy',150,'⚡ شارژ انرژی +500')):
        price=shop_item_price(key,price); label=shop_item_label(key,label)
        rows.append([InlineKeyboardButton(f'{label} | {price:,} 🪙',callback_data=user_cb(uid,f'buy_{key}'))])
    rows.append([InlineKeyboardButton('⬅️ بازگشتن',callback_data=user_cb(uid,'home'))])
    await update.message.reply_text('🏪 <b>بازارچه</b>\nبرای مشخصات و ارتقای هر سلاح روی «اطلاعات» بزن.',parse_mode='HTML',reply_markup=InlineKeyboardMarkup(rows))


async def dragon_cmd(update,context):
    group_tracker(update)
    if is_owner(update.effective_user) and update.effective_chat.type=='private':
        await update.message.reply_text('🛠 پنل مالک DRAGON REALM V5',reply_markup=owner_keyboard(update.effective_user.id)); return
    p=player_for(update.effective_user); await send_user_panel(update.message,update.effective_user,'🐉 <b>پنل اژدها</b>\n'+player_profile_html(update.effective_user,p))
async def rest_cmd(update,context):
    await start_sleep(update,context)
async def attack_cmd(update,context):
    # Slash commands are delivered in groups even with Telegram privacy mode enabled.
    group_tracker(update)
    if update.effective_chat.type == 'private':
        await update.message.reply_text('این دستور را داخل گروه و در ریپلای پیام بازیکن یا باس اجرا کن.')
        return
    target = update.message.reply_to_message
    if not target:
        p=player_for(update.effective_user)
        if not can_battle_dragon(p):
            await update.message.reply_text('🐉 هنوز اژدهایی نداری؛ با تخم نمی‌توانی حمله کنی.')
        else:
            await update.message.reply_text('برای حمله، روی پیام بازیکن یا باس ریپلای کن.')
        return
    if target and target.from_user and target.from_user.id == context.bot.id:
        await attack_boss(update,context)
    elif target and target.photo:
        await attack_boss(update,context)
    else:
        await pvp_attack(update,context)

async def help_cmd(update,context):
    await update.message.reply_text('🐉 راهنمای بازی\n/start پنل بازی یا پنل مالک\n/ezh بازکردن پنل در گروه\n/dragon اژدهای من\n/explore کاوش\nدر گروه: روی پیام باس یا بازیکن ریپلای کن و بنویس «اژدها حمله» یا /attack. برای اطلاعات کاربر: /mydragon یا /stats را در پاسخ بفرست.\n/rest بازیابی انرژی\nبرای رینگ: «رینگ اژدها» | تبدیل الماس: «تبدیل 1000»')


async def dispatch_random_arts(bot):
    with db() as c:
        arts = [dict(r) for r in c.execute('SELECT * FROM art_templates WHERE active=1 AND COALESCE(exclusive,0)=0').fetchall()]
        groups = [int(r['chat_id']) for r in c.execute('SELECT chat_id FROM groups_seen WHERE active=1').fetchall()]
    if not arts or not groups:
        return 0
    sent = 0
    now = int(time.time())
    for chat_id in groups:
        with db() as c:
            used = {int(r['content_id']) for r in c.execute(
                "SELECT content_id FROM scheduled_group_history WHERE kind='art' AND chat_id=?", (chat_id,)
            ).fetchall()}
        candidates = [a for a in arts if int(a['id']) not in used]
        if not candidates:
            with db() as c:
                c.execute("DELETE FROM scheduled_group_history WHERE kind='art' AND chat_id=?", (chat_id,))
            candidates = list(arts)
        art = random.choice(candidates)
        chance=int(art.get('drop_chance') or 0)
        if chance>0 and random.randint(1,100)>min(100,chance):
            continue
        mid = await send_art_to_chat(bot, chat_id, art)
        if mid:
            sent += 1
            with db() as c:
                c.execute(
                    "INSERT OR REPLACE INTO scheduled_group_history(kind,chat_id,content_id,sent_at) VALUES('art',?,?,?)",
                    (chat_id, art['id'], now)
                )
    return sent


async def dispatch_random_bosses(bot):
    with db() as c:
        templates = [dict(r) for r in c.execute('SELECT * FROM boss_templates').fetchall()]
        groups = [int(r['chat_id']) for r in c.execute('SELECT chat_id FROM groups_seen WHERE active=1').fetchall()]
    if not templates or not groups:
        return 0
    sent = 0
    now = int(time.time())
    for chat_id in groups:
        with db() as c:
            used = {int(r['content_id']) for r in c.execute(
                "SELECT content_id FROM scheduled_group_history WHERE kind='boss' AND chat_id=?", (chat_id,)
            ).fetchall()}
        candidates = [t for t in templates if int(t['id']) not in used]
        if not candidates:
            with db() as c:
                c.execute("DELETE FROM scheduled_group_history WHERE kind='boss' AND chat_id=?", (chat_id,))
            candidates = list(templates)
        item = random.choice(candidates)
        chance=int(item.get('drop_chance') or 0)
        if chance>0 and random.randint(1,100)>min(100,chance):
            continue
        expires = now + max(3600, int(item.get('expires_at') or 86400))
        with db() as c:
            cur = c.execute(
                'INSERT INTO boss_events(name,bio,hp,max_hp,active,created_at,boss_code,power,attack_phrase,daily_uses,guard_hp,guard_max,expires_at,level,owner_id,dialogues,reward_coins) '
                'VALUES(?,?,?,?,1,?,?,?,?,?,?,?,?,?,?,?,?)',
                (item['name'], item['bio'], item['max_hp'], item['max_hp'], now, item['boss_code'], item['power'], item['attack_phrase'],
                 item['daily_uses'], item['guard_hp'], item['guard_max'], expires, item['level'], item['owner_id'], item['dialogues'],
                 int(item['reward_coins'] if item.get('reward_coins') is not None else 5000))
            )
            event_id = cur.lastrowid
        boss = {
            'name': item['name'], 'bio': item['bio'], 'hp': item['max_hp'], 'max_hp': item['max_hp'],
            'expires_at': expires, 'attack_phrase': item['attack_phrase'], 'guard_hp': item['guard_hp'],
            'guard_max': item['guard_max'], 'power': item['power'], 'daily_uses': item['daily_uses'], 'level': item['level']
        }
        try:
            if item.get('photo'):
                if media_is_document(item['photo']): message = await bot.send_document(chat_id,media_file_id(item['photo']),caption=boss_caption(boss,event_id),parse_mode='HTML')
                else: message = await bot.send_photo(chat_id,item['photo'],caption=boss_caption(boss,event_id),parse_mode='HTML')
            else:
                message = await bot.send_message(chat_id, boss_caption(boss, event_id), parse_mode='HTML')
            with db() as c:
                c.execute('INSERT OR REPLACE INTO boss_messages(event_id,chat_id,message_id) VALUES(?,?,?)',
                          (event_id, chat_id, message.message_id))
                c.execute("INSERT OR REPLACE INTO scheduled_group_history(kind,chat_id,content_id,sent_at) VALUES('boss',?,?,?)",
                          (chat_id, item['id'], now))
            sent += 1
        except Exception as exc:
            log.warning('random boss %s: %s', chat_id, exc)
            with db() as c:
                c.execute('UPDATE boss_events SET active=0 WHERE id=?', (event_id,))
    return sent


async def scheduled_dispatch(app):
    # Boss-only scheduler. Art/character drops have been fully retired.
    while True:
        try:
            if get_setting('maintenance_mode')=='1':
                await asyncio.sleep(60)
                continue
            now=int(time.time())
            with db() as c:
                expired_bosses=c.execute('SELECT id FROM boss_events WHERE active=1 AND expires_at>0 AND expires_at<=?',(now,)).fetchall()
                for eb in expired_bosses:
                    c.execute('UPDATE boss_events SET active=0 WHERE id=? AND active=1',(eb['id'],))
                due_fusions=c.execute('SELECT id FROM pending_fusions WHERE completed=0 AND finish_at<=?',(now,)).fetchall()
            for eb in expired_bosses:
                await sync_boss_messages(app.bot,int(eb['id']),escaped=True)
            for job in due_fusions:
                await complete_pending_fusion(app.bot,job['id'])
            with db() as c:
                configs=c.execute("SELECT * FROM scheduled_content WHERE kind IN ('boss','art') AND enabled=1").fetchall()
            for cfg in configs:
                if now-int(cfg['last_sent'] or 0) < float(cfg['interval_hours'] or 24)*3600:
                    continue
                kind=cfg['kind']
                try:
                    if kind=='art':
                        await dispatch_random_arts(app.bot)
                    else:
                        await dispatch_random_bosses(app.bot)
                    with db() as c:
                        c.execute('UPDATE scheduled_content SET last_sent=? WHERE kind=?',(now,kind))
                except Exception as exc:
                    log.exception('Scheduled %s dispatch failed: %s', kind, exc)
        except Exception as exc:
            log.exception('Scheduler loop error: %s',exc)
        await asyncio.sleep(60)


async def on_my_chat_member(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """When bot is added to a group, send configured join message."""
    try:
        m = update.my_chat_member
        if not m:
            return
        chat = m.chat
        if chat.type not in ('group', 'supergroup'):
            return
        old_s = m.old_chat_member.status if m.old_chat_member else None
        new_s = m.new_chat_member.status if m.new_chat_member else None
        # Bot joined
        if new_s in ('member', 'administrator') and old_s in ('left', 'kicked', None, 'restricted'):
            with db() as c:
                c.execute(
                    'INSERT INTO groups_seen(chat_id,title,active,seen_at) VALUES(?,?,1,?) '
                    'ON CONFLICT(chat_id) DO UPDATE SET title=excluded.title,active=1,seen_at=excluded.seen_at',
                    (chat.id, chat.title or str(chat.id), int(time.time()))
                )
            raw = get_setting('group_join_message')
            if raw:
                try:
                    data = json.loads(raw)
                    sc, sm = int(data['chat_id']), int(data['message_id'])
                    await context.bot.copy_message(chat_id=chat.id, from_chat_id=sc, message_id=sm)
                    return
                except Exception:
                    pass
            text = raw or 'برای بهتر کار کردن ربات، ربات باید ادمین باشد.'
            # if raw was plain text not json
            if raw and not (raw.startswith('{') or raw.startswith('[')):
                text = raw
            try:
                await context.bot.send_message(chat.id, text)
            except Exception as exc:
                log.warning('group join msg failed: %s', exc)
    except Exception as exc:
        log.warning('on_my_chat_member: %s', exc)


async def post_init(app):
    # post_init runs before Application.start(); create_task here triggers a PTB warning.
    task = asyncio.create_task(scheduled_dispatch(app), name='dragon-realm-scheduler')
    app.bot_data['scheduler_task'] = task


async def perform_broadcast(bot, owner_id, source_chat_id, source_message_id, scope='all', reply_chat_id=None):
    groups=[]; users=[]
    with db() as c:
        if scope in ('all','groups'): groups=[int(r['chat_id']) for r in c.execute('SELECT chat_id FROM groups_seen WHERE active=1').fetchall()]
        if scope in ('all','users'): users=[int(r['user_id']) for r in c.execute('SELECT user_id FROM players').fetchall()]
        cur=c.execute('INSERT INTO broadcast_records(source_chat_id,source_message_id,caption,created_at,scope,is_banner) VALUES(?,?,?,?,?,1)',(source_chat_id,source_message_id,'پیام همگانی',int(time.time()),scope))
        broadcast_id=cur.lastrowid
    sent_g=sent_u=failed=0
    for chat_id in groups+users:
        try:
            copied=await bot.copy_message(chat_id=chat_id,from_chat_id=source_chat_id,message_id=source_message_id)
            with db() as c: c.execute('INSERT OR REPLACE INTO broadcast_deliveries(broadcast_id,chat_id,message_id) VALUES(?,?,?)',(broadcast_id,chat_id,copied.message_id))
            if chat_id in groups: sent_g+=1
            else: sent_u+=1
            await asyncio.sleep(.035)
        except Exception as exc:
            failed+=1; log.info('Broadcast delivery failed to %s: %s',chat_id,exc)
    with db() as c: c.execute('UPDATE broadcast_records SET sent_groups=?,sent_users=?,failed=? WHERE id=?',(sent_g,sent_u,failed,broadcast_id))
    if reply_chat_id:
        await bot.send_message(reply_chat_id,f'📣 ارسال پایان یافت.\nگروه‌ها: {sent_g} | خصوصی‌ها: {sent_u} | ناموفق: {failed}')
    return sent_g,sent_u,failed

async def broadcast_router(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user=update.effective_user; msg=update.effective_message
    if not user or not msg or msg.chat.type!='private' or not is_owner(user): return
    if await cancel_pending_operation(update,context):
        raise ApplicationHandlerStop
    flow,payload=owner_state(user.id)
    if flow and not owner_can_flow(user.id,flow):
        clear_owner_state(user.id); return
    # Save group-join greeting (any format via copy later)
    if flow=='group_join_msg':
        if msg.text and msg.text.strip() in ('پیش‌فرض', 'default'):
            with db() as c:
                c.execute("DELETE FROM settings WHERE key='group_join_message'")
            clear_owner_state(user.id)
            await msg.reply_text('پیام عضویت به متن پیش‌فرض برگشت.')
            raise ApplicationHandlerStop
        data = json.dumps({'chat_id': msg.chat_id, 'message_id': msg.message_id}, ensure_ascii=False)
        with db() as c:
            c.execute("INSERT INTO settings(key,value) VALUES('group_join_message',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value", (data,))
        clear_owner_state(user.id)
        await msg.reply_text('✅ پیام عضویت گروه ذخیره شد. وقتی ربات به گروه اضافه شود همین پیام کپی می‌شود.')
        raise ApplicationHandlerStop
    if flow!='broadcast_content': return
    if msg.text and msg.text.strip() in ('گروه‌ها','خصوصی'): return
    scope=payload.get('broadcast_scope','all')
    # Store this exact message as a reusable banner before delivery.
    with db() as c:
        cur=c.execute('INSERT INTO broadcast_records(source_chat_id,source_message_id,caption,created_at,scope,is_banner) VALUES(?,?,?,?,?,1)',(msg.chat_id,msg.message_id,(msg.text or msg.caption or 'رسانه')[:300],int(time.time()),scope))
        banner_id=cur.lastrowid
    sent_g=sent_u=failed=0
    with db() as c:
        groups=[int(r['chat_id']) for r in c.execute('SELECT chat_id FROM groups_seen WHERE active=1').fetchall()] if scope in ('all','groups') else []
        users=[int(r['user_id']) for r in c.execute('SELECT user_id FROM players').fetchall()] if scope in ('all','users') else []
    for chat_id in groups+users:
        try:
            copied=await context.bot.copy_message(chat_id=chat_id,from_chat_id=msg.chat_id,message_id=msg.message_id)
            with db() as c: c.execute('INSERT OR REPLACE INTO broadcast_deliveries(broadcast_id,chat_id,message_id) VALUES(?,?,?)',(banner_id,chat_id,copied.message_id))
            if chat_id in groups: sent_g+=1
            else: sent_u+=1
            await asyncio.sleep(.035)
        except Exception as exc:
            failed+=1; log.info('Broadcast failed for %s: %s',chat_id,exc)
    with db() as c: c.execute('UPDATE broadcast_records SET sent_groups=?,sent_users=?,failed=? WHERE id=?',(sent_g,sent_u,failed,banner_id))
    clear_owner_state(user.id)
    await msg.reply_text(f'✅ ارسال انجام شد و پیام به‌عنوان بنر #{banner_id} ذخیره شد.\nگروه‌ها: {sent_g} | خصوصی‌ها: {sent_u} | ناموفق: {failed}')
    raise ApplicationHandlerStop


async def cancel_cmd(update,context):
    if await cancel_pending_operation(update,context): return
    await update.effective_message.reply_text('عملیات فعالی برای لغو وجود ندارد.')


async def post_shutdown(app):
    task = app.bot_data.get('scheduler_task')
    if task and not task.done():
        task.cancel()
        try: await task
        except asyncio.CancelledError: pass

def main():
    if not BOT_TOKEN: raise SystemExit('متغیر محیطی BOT_TOKEN تنظیم نشده است.')
    init_db(); create_local_backup(force=True); app=Application.builder().token(BOT_TOKEN).post_init(post_init).post_shutdown(post_shutdown).build()
    app.add_handler(TypeHandler(Update,banned_user_guard),group=-4)
    app.add_handler(CommandHandler('start',start))
    app.add_handler(CommandHandler('dragon',replied_dragon_cmd))
    app.add_handler(CommandHandler(['ezh','panel','dragonpanel'],dragon_cmd))
    app.add_handler(CommandHandler('explore',explore_cmd)); app.add_handler(CommandHandler('shop',shop_cmd)); app.add_handler(CommandHandler('rest',rest_cmd))
    app.add_handler(CommandHandler('help',help_cmd)); app.add_handler(CommandHandler('attack',attack_cmd)); app.add_handler(CommandHandler('skip',skip_cmd)); app.add_handler(CommandHandler('cancel',cancel_cmd))
    app.add_handler(CommandHandler('mydragon',replied_dragon_cmd)); app.add_handler(CommandHandler('stats',replied_stats_cmd))
    app.add_handler(MessageHandler(filters.ALL, broadcast_router),group=-2)
    app.add_handler(MessageHandler(filters.ALL, owner_forward_router),group=-3)
    app.add_handler(MessageHandler(filters.PHOTO | filters.Document.ALL,photo_router))
    app.add_handler(MessageHandler(filters.Sticker.ALL, sticker_router))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND,text_router))
    app.add_handler(CallbackQueryHandler(callback))
    try:
        from telegram.ext import ChatMemberHandler
        app.add_handler(ChatMemberHandler(on_my_chat_member, ChatMemberHandler.MY_CHAT_MEMBER))
    except Exception:
        pass
    app.run_polling(drop_pending_updates=True, allowed_updates=Update.ALL_TYPES, bootstrap_retries=3)

if __name__=='__main__':
    main()
