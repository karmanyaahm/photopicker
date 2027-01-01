#!/usr/bin/env python3
"""Pick your 10 favorite photos out of hundreds, in a local web dashboard.

    nix run . -- /path/to/photos

Videos count as one photo, shown as a grid of 4 frames, until you pick frames
from them. Each picked frame then counts as its own photo.

Your files are only read, never changed or copied, and only this computer can
open the page. Everything you choose is kept in data/ next to this script, and
small JPEG thumbnails in cache/, saved the first time each is shown.
"""
import argparse, hashlib, io, itertools, json, math, os, random, re, shutil, subprocess, sys, tempfile, threading, time, webbrowser, zipfile
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlsplit

from PIL import Image, ImageChops, ImageOps, ImageStat

SIZE = 10    # photos in a generated set. How many to end up with is state['goal']
TYPES = {'.jpg', '.jpeg', '.png', '.webp', '.gif'}
HEIC = {'.heic', '.heif'}
VIDEO = {'.mp4', '.mov', '.m4v', '.webm', '.mkv', '.3gp', '.avi'}
try:
    import pillow_heif
    pillow_heif.register_heif_opener()
except ImportError:
    pillow_heif = None    # some .heic files are really JPEGs, so they are tried anyway


# ---------- picking ----------
#
# Every mode gets more than 10 items, oldest first, and a Context, and returns 10
# of them. Locked photos are already chosen, so they are never offered to a mode.

EVENT_GAP = 3 * 3600    # a quiet gap this long starts a new event
BURST_GAP = 5           # photos this close together are one burst
SWAP_RANGE = 30 * 60    # a photo can be swapped for others taken this long before or after it


class Context:
    def __init__(self, when, is_photo, cats, tag):
        self.when, self.is_photo, self.cats, self.tag = when, is_photo, cats, tag


def slices(items, n):
    """Cut a list into n runs of equal count."""
    return [items[len(items) * k // n:len(items) * (k + 1) // n] for k in range(n)]


def split(items, is_break):
    groups = []
    for i in items:
        if not groups or is_break(groups[-1][-1], i):
            groups.append([])
        groups[-1].append(i)
    return groups


def one_per_group(groups):
    """At most one item per group, with the chosen groups spread over the timeline.

    Only when there are fewer than 10 groups do some give a second item."""
    if len(groups) >= SIZE:
        return {random.choice(random.choice(s)) for s in slices(groups, SIZE)}
    left, out = [random.sample(g, len(g)) for g in groups], set()
    while len(out) < SIZE:    # one from every group per round, until there are 10
        left = [g for g in left if g]
        for g in random.sample(left, min(len(left), SIZE - len(out))):
            out.add(g.pop())
    return out


def pick_random(ids, ctx):
    """Every item has the same chance."""
    return set(random.sample(ids, SIZE))


def pick_fair(ids, ctx):
    """One from each of 10 slices holding equal numbers of items."""
    return one_per_group(slices(ids, SIZE))


def pick_event(ids, ctx):
    """Chronological fair over events instead of items, one item per event."""
    return one_per_group(split(ids, lambda a, b: ctx.when(b) - ctx.when(a) > EVENT_GAP))


def pick_time(ids, ctx):
    """One per stretch of time, all stretches equally long.

    Stretches with nothing in them are ignored, so they are made shorter until
    at least 10 have something."""
    start, end = ctx.when(ids[0]), ctx.when(ids[-1])
    count = SIZE
    while True:
        width = (end - start) / count
        groups = split(ids, lambda a, b: width and int((ctx.when(a) - start) / width) != int((ctx.when(b) - start) / width))
        if len(groups) >= SIZE or width < 1:
            return one_per_group(groups)
        count += max(1, count // 10)


def pick_category(ids, ctx):
    """The number you set for each category, at random within it.

    If that leaves gaps, uncategorized items fill them, then any others."""
    out = set()
    for cat in ctx.cats:
        free = [i for i in ids if ctx.tag(i) == cat['id']]
        out.update(random.sample(free, min(len(free), cat['n'])))
    wanted = {c['id'] for c in ctx.cats if c['n']}
    for ok in (lambda t: t is None, lambda t: t in wanted, lambda t: True):
        free = [i for i in ids if i not in out and ok(ctx.tag(i))]
        out.update(random.sample(free, min(len(free), SIZE - len(out))))
    return out


MODES = {'random': pick_random, 'fair': pick_fair, 'event': pick_event,
         'time': pick_time, 'category': pick_category}


def collapse(ids, locked, ctx, choose=random.choice):
    """Keep one photo from each burst, or its locked ones. Videos and frames all stay."""
    photos = [i for i in ids if ctx.is_photo(i)]
    keep = set(ids) - set(photos)
    for burst in split(photos, lambda a, b: ctx.when(b) - ctx.when(a) > BURST_GAP):
        keep.update(locked.intersection(burst) or [choose(burst)])
    return [i for i in ids if i in keep]


def pick(mode, ids, locked, ctx, bursts=False):
    """10 items that are not locked, or all of them if there are fewer."""
    fresh = [i for i in ids if i not in locked]
    if len(fresh) <= SIZE:
        return fresh
    pool = [i for i in collapse(ids, locked, ctx) if i not in locked] if bursts else fresh
    if len(pool) > SIZE:
        out = MODES[mode](pool, ctx)
    else:    # too few bursts: fill up with their other photos
        out = set(pool) | set(random.sample([i for i in fresh if i not in pool], SIZE - len(pool)))
    return [i for i in ids if i in out]


def face_off(items, duels, want):
    """Find the top `want` by knockout: (ranked so far, next pair or None, choices left).

    An item is in the running for the next place while nothing still unranked has
    beaten it. Everything is worked out from the saved duels, so it can stop and
    resume any time."""
    rest, ranked = set(items), []
    wins, lost = {i: 0 for i in items}, {i: set() for i in items}
    for win, lose in duels:
        if win in rest and lose in rest:
            wins[win] += 1
            lost[lose].add(win)
    while rest and len(ranked) < want:
        top = [i for i in rest if not lost[i] & rest]
        if not top:    # contradictory answers after the group changed
            fewest = min(len(lost[i] & rest) for i in rest)
            top = [min((i for i in rest if len(lost[i] & rest) == fewest), key=lambda i: (-wins[i], i))]
        if len(top) > 1 and len(rest) > want - len(ranked):
            top.sort(key=lambda i: (wins[i], hashlib.sha1(i.encode()).digest()))
            after = want - len(ranked) - 1
            return ranked, top[:2], len(top) - 1 + after * max(1, math.ceil(math.log2(len(items))) - 1)
        for i in sorted(top, key=lambda i: (-wins[i], i)):
            ranked.append(i)
            rest.discard(i)
    return ranked, None, 0


# ---------- reading the folder ----------

def name_date(name):
    """(time, has_clock_time) from a filename like IMG_20200102_030405, or None."""
    m = re.search(r'(20\d\d)-?([01]\d)-?([0-3]\d)(?:[-_ T]?([0-2]\d)[-.:]?([0-5]\d)[-.:]?([0-5]\d))?', name)
    if m:
        try:
            when = datetime(*(int(x or 0) for x in m.groups()))
            if name.startswith('PXL_'):    # Pixel filenames are in UTC
                when = when.replace(tzinfo=timezone.utc)
            return when.timestamp(), m[4] is not None
        except ValueError:
            pass


def zone(text):
    """timezone from EXIF like '+00:00', or None to mean this computer's own."""
    m = re.fullmatch(r'([+-])(\d\d):([0-5]\d)', str(text or '').strip('\0 '))
    if m and int(m[2]) <= 14:
        minutes = int(m[2]) * 60 + int(m[3])
        return timezone(timedelta(minutes=-minutes if m[1] == '-' else minutes))


# A file's modification date only says when it was last copied, so a file with no
# other date is marked undated. It still has that date, for a place in the list.

def read_photo(path):
    with Image.open(path) as im:
        exif, (w, h) = im.getexif(), im.size
    if exif.get(0x0112, 1) in (5, 6, 7, 8):
        w, h = h, w
    when = None
    details = exif.get_ifd(0x8769)
    for value, fraction, offset in ((details.get(0x9003), details.get(0x9291), details.get(0x9011) or details.get(0x9010)),
                                    (exif.get(0x0132), None, details.get(0x9010))):
        try:
            when = datetime.strptime(str(value).strip('\0 '), '%Y:%m:%d %H:%M:%S').replace(tzinfo=zone(offset)).timestamp()
            digits = str(fraction or '').strip('\0 ')
            when += float('0.' + digits) if digits.isdecimal() and digits.isascii() else 0
            break
        except (ValueError, OverflowError, OSError):
            pass
    info = {'ratio': round(w / h, 3)}
    if when is None:
        named = name_date(path.name)
        when = named[0] if named else path.stat().st_mtime
        info['undated'] = not named
    return {'time': when, **info}


def read_video(path):
    info = json.loads(subprocess.run(
        ['ffprobe', '-v', 'error', '-select_streams', 'V:0', '-show_format', '-show_streams',
         '-of', 'json', str(path)], capture_output=True, check=True, timeout=60, stdin=subprocess.DEVNULL).stdout)
    stream, fmt = info['streams'][0], info['format']
    w, h = stream['width'], stream['height']
    turn = [d['rotation'] for d in stream.get('side_data_list', []) if 'rotation' in d]
    turn = turn or [stream.get('tags', {}).get('rotate', 0)]
    if int(float(turn[0])) % 180:
        w, h = h, w
    # The filename says when recording started; creation_time is often the end.
    named = name_date(path.name)
    when = named[0] if named and named[1] else None
    if when is None:
        try:
            made = datetime.strptime(fmt['tags']['creation_time'][:19], '%Y-%m-%dT%H:%M:%S')
            if made.year > 1990:
                when = made.replace(tzinfo=timezone.utc).timestamp()
        except (KeyError, ValueError):
            pass
    undated = when is None and not named
    if when is None:
        when = named[0] if named else path.stat().st_mtime
    return {'time': when, 'undated': undated, 'ratio': round(w / h, 3), 'ms': int(float(fmt['duration']) * 1000)}


def scan(folder, skip=()):
    """Returns (items sorted by time, counts of what was left out)."""
    have_ffmpeg = shutil.which('ffmpeg') and shutil.which('ffprobe')
    skipped = {'heic': 0, 'video': 0, 'broken': 0}
    paths = []
    for root, dirs, names in os.walk(folder):
        dirs[:] = [d for d in dirs if not d.startswith('.') and Path(root, d) not in skip]
        for name in names:
            ext = os.path.splitext(name)[1].lower()
            if name.startswith('.'):
                continue
            if ext in TYPES | HEIC or ext in VIDEO and have_ffmpeg:
                paths.append(Path(root, name))
            elif ext in VIDEO:
                skipped['video'] += 1

    def read(path):
        try:
            info = (read_video if path.suffix.lower() in VIDEO else read_photo)(path)
        except Exception:
            return None
        rel = os.fsencode(path.relative_to(folder))
        return {'id': hashlib.sha1(rel).hexdigest()[:16], 'name': rel.decode('utf-8', 'replace'),
                'path': path, **info}

    with ThreadPoolExecutor(8) as pool:
        items = list(pool.map(read, paths))
    failed = [p for p, i in zip(paths, items) if i is None]
    skipped['heic'] = sum(p.suffix.lower() in HEIC for p in failed) if not pillow_heif else 0
    skipped['broken'] = len(failed) - skipped['heic']
    # The video half of a Live Photo often has no date, but its photo does.
    dates = {p.with_suffix(''): (i['time'], p) for p, i in zip(paths, items) if i and 'ms' not in i and not i.get('undated')}
    for p, i in zip(paths, items):
        if i and 'ms' in i and i['undated'] and p.with_suffix('') in dates:
            i.update(time=dates[p.with_suffix('')][0], undated=False, photo=dates[p.with_suffix('')][1])
    return sorted(filter(None, items), key=lambda p: (p['time'], p['name'])), skipped


# ---------- video frames ----------

FFMPEG = threading.Semaphore(max(2, (os.cpu_count() or 4) // 3))    # frame grabs at once


def grab(path, ms, px):
    """One frame as an image, at most px on its longer side."""
    for back in (0, 200, 1000, 3000):    # the last frame can be a little before the end
        at = max(0, ms - back) / 1000
        with FFMPEG:
            out = subprocess.run(
                ['ffmpeg', '-v', 'error', '-nostdin', '-threads', '4', '-ss', f'{at:.3f}', '-i', str(path),
                 '-map', '0:V:0', '-frames:v', '1', '-vf',
                 f"scale=w='min({px},iw)':h='min({px},ih)':force_original_aspect_ratio=decrease",
                 '-f', 'image2pipe', '-c:v', 'png', '-'], capture_output=True, timeout=120).stdout
        if out:
            return Image.open(io.BytesIO(out)).convert('RGB')
    raise ValueError('No frame there')


def quarter_frames(path, ms, px):
    """Picks 4 frames, one per quarter of the video, that look as different as possible.

    Returns their times and images.
    Tries 3 moments per quarter and keeps the combination whose two most alike
    frames differ most. Near-blank frames are used only if a quarter has no other."""
    times = [ms * (2 * k + 1) // 24 for k in range(12)]
    with ThreadPoolExecutor(4) as pool:
        images = list(pool.map(lambda t: grab(path, t, px), times))
    small = [im.resize((24, 24)) for im in images]
    blank = [max(ImageStat.Stat(im).stddev) < 6 for im in small]
    groups = [[k for k in range(q * 3, q * 3 + 3)] for q in range(4)]
    groups = [[k for k in g if not blank[k]] or g for g in groups]
    diff = {(a, b): sum(ImageStat.Stat(ImageChops.difference(small[a], small[b])).mean)
            for a, b in itertools.combinations(range(12), 2)}

    def score(combo):
        gaps = [diff[p] for p in itertools.combinations(combo, 2)]
        return min(gaps), sum(gaps)
    best = max(itertools.product(*groups), key=score)
    return [times[k] for k in best], [images[k] for k in best]


def video_exif(p, ms):
    """EXIF for a picture made from a video: its date, camera, lens and location."""
    exif, details = Image.Exif(), {}
    if p.get('photo'):    # a Live Photo: start from everything its photo knows
        with Image.open(p['photo']) as im:
            old = im.getexif()
            details = {k: v for k, v in old.get_ifd(0x8769).items() if k not in (0x927C, 0xA002, 0xA003, 0xA005)}
            for tag in (0x010F, 0x0110, 0x0131):
                if tag in old:
                    exif[tag] = old[tag]
            if old.get_ifd(0x8825):
                exif[0x8825] = dict(old.get_ifd(0x8825))
    info = json.loads(subprocess.run(
        ['ffprobe', '-v', 'error', '-select_streams', 'V:0', '-show_format', '-show_streams', '-of', 'json', str(p['path'])],
        capture_output=True, check=True, timeout=60, stdin=subprocess.DEVNULL).stdout)
    tags = {k.lower(): str(v).strip() for part in (info['streams'][0], info['format']) for k, v in part.get('tags', {}).items()}

    def first(*names):
        return next((tags[n] for n in names if tags.get(n)), None)
    apple = 'com.apple.quicktime.'
    for tag, value in ((0x010F, first(apple + 'make', 'com.android.manufacturer', 'make')),
                       (0x0110, first(apple + 'model', 'com.android.model', 'model')),
                       (0x0131, first(apple + 'software', 'software'))):
        if value:
            exif[tag] = value
    lens = first(apple + 'camera.lens_model', 'com.apple.quicktime.camera.lens_model-eng')
    focal = first(apple + 'camera.focal_length.35mm_equivalent', apple + 'camera.focal_length.35mm_equivalent-eng')
    if lens:
        details[0xA434] = lens
    if focal and focal.isdecimal():
        details[0xA405] = int(focal)
    place = re.match(r'([+-]\d+\.?\d*)([+-]\d+\.?\d*)([+-]\d+\.?\d*)?', first(apple + 'location.iso6709', 'location', 'location-eng') or '')
    if place:
        def degrees(text):
            n = abs(float(text))
            return int(n), int(n * 60 % 60), round(n * 3600 % 60, 4)
        gps = {0: b'\2\3\0\0', 1: 'S' if place[1][0] == '-' else 'N', 2: degrees(place[1]),
               3: 'W' if place[2][0] == '-' else 'E', 4: degrees(place[2])}
        if place[3]:
            gps.update({5: b'\1' if place[3][0] == '-' else b'\0', 6: abs(float(place[3]))})
        exif[0x8825] = gps
    if not p['undated']:
        offset = re.search(r'([+-]\d\d):?(\d\d)$', first(apple + 'creationdate') or '')
        when = datetime.fromtimestamp(p['time'] + (ms or 0) / 1000, timezone.utc)
        place_zone = f'{offset[1]}:{offset[2]}' if offset else details.get(0x9011) or details.get(0x9010)
        when = when.astimezone(zone(place_zone))
        stamp, away = when.strftime('%Y:%m:%d %H:%M:%S'), when.strftime('%z')
        exif[0x0132] = stamp
        details.update({0x9003: stamp, 0x9004: stamp, 0x9291: f'{when.microsecond // 1000:03}'})
        details.update(dict.fromkeys((0x9010, 0x9011, 0x9012), f'{away[:3]}:{away[3:5]}'))
    details.setdefault(0x9000, b'0232')
    exif[0x8769] = details
    return exif


# ---------- saved sets, locks and thumbnails ----------

class Store:
    """An item is a photo, a whole video ('<id>') or one video frame ('<id>-<ms>')."""

    def __init__(self, folder, home):
        data, self.thumbs = home / 'data', home / 'cache'
        for d in (data, self.thumbs):
            d.mkdir(parents=True, exist_ok=True, mode=0o700)
        self.media, self.skipped = scan(folder, (data, self.thumbs))
        self.byid = {p['id']: p for p in self.media}
        self.file = data / (hashlib.sha1(os.fsencode(folder)).hexdigest()[:16] + '.json')
        self.cache_bytes = sum(e.stat().st_size for e in os.scandir(self.thumbs))
        self.mutex = threading.Lock()
        self.video_mutex = {p['id']: threading.Lock() for p in self.media if 'ms' in p}
        self.decoding = threading.Semaphore(4)    # photos at once

    def load(self):
        state = {'goal': 10, 'sets': [], 'locked': [], 'starred': [], 'banned': [], 'frames': {}, 'cats': [], 'tags': {},
                 'bursts': False, 'shifts': {}, 'duels': [], 'quarters': {}}
        if self.file.exists():
            state.update(json.loads(self.file.read_text()))
        return state

    def save(self, state):
        tmp = self.file.with_suffix('.tmp')
        tmp.write_text(json.dumps(state, indent=1))
        tmp.replace(self.file)

    @staticmethod
    def public(state):
        return {k: v for k, v in state.items() if k not in ('quarters', 'duels')}

    def find(self, item):
        """(file, ms) for an item; ms is None unless it is a video frame."""
        pid, _, ms = item.partition('-')
        p = self.byid.get(pid)
        if not p or ms and not ('ms' in p and ms.isdecimal() and int(ms) <= p['ms']):
            return None
        return p, int(ms) if ms else None

    def dated(self, item):
        found = self.find(item)
        return bool(found) and not found[0].get('undated')

    def when(self, item):
        p, ms = self.find(item)
        return p['time'] + (ms or 0) / 1000, p['name'], ms or 0

    def pool(self, state):
        """Everything not banned, oldest first, and what is locked."""
        locked = {i for i in state['locked'] if self.find(i)}
        banned = set(state['banned'])
        items = set(locked)
        for pid in self.byid:
            items.update([f'{pid}-{ms}' for ms in state['frames'].get(pid, [])] or [pid])
        items = {i for i in items if not self.is_banned(i, banned)}
        items -= {self.shown(state, i) for i in locked} - locked    # already in, as a locked photo's stand-in
        return sorted(items, key=self.when), locked

    @staticmethod
    def is_banned(item, banned):
        return item in banned or item.split('-')[0] in banned    # a banned video takes its frames along

    # A shift shows another item from around the same time in place of the original:
    #     {original: {'seconds': -3.2, 'photo': the one shown}}
    # Each set has its own. state['shifts'] holds those made outside a set, and
    # new sets start with them.

    def shown(self, state, item, shifts=None):
        other = (state['shifts'] if shifts is None else shifts).get(item, {}).get('photo')
        return other if other and self.find(other) else item

    def start_shifts(self, state, photos):
        """Swaps for a new set: all those of locked photos, others unless they repeat a photo."""
        locks = [i for i in photos if i in state['locked']]
        out = {i: state['shifts'][i] for i in locks if self.shown(state, i) != i}
        used = {self.shown(state, i) for i in state['locked']} | set(photos) - set(locks)
        for i in photos:
            other = self.shown(state, i)
            if i not in locks and other not in used:
                used.add(other)
                out[i] = state['shifts'][i]
        return out

    def settle_locks(self, state):
        """Lock the photos now showing, instead of originals that stand for them."""
        shown = [self.shown(state, i) for i in state['locked']]
        for i in state['locked'] + shown:
            state['shifts'].pop(i, None)
        state['locked'] = shown

    def release(self, state, gone):
        """Drop locks and swaps that show an item for which gone(item) is true."""
        state['locked'] = [i for i in state['locked'] if not gone(self.shown(state, i))]
        if any(gone(i) for i in state['locked']):    # the original goes, what it shows stays
            self.settle_locks(state)
        state['shifts'] = {i: s for i, s in state['shifts'].items() if not gone(i) and not gone(s['photo'])}

    def shift(self, item, to, number=None):
        with self.mutex:
            state = self.load()
            if not self.dated(item) or not self.dated(to) or abs(self.when(item)[0] - self.when(to)[0]) > SWAP_RANGE:
                raise ValueError('Those photos were not taken close enough together.')
            if number is None:
                shifts = state['shifts']
            else:
                if not 0 <= number < len(state['sets']) or item not in state['sets'][number]['photos']:
                    raise ValueError('That set does not have that photo.')
                shifts = state['sets'][number].setdefault('shifts', {})
            if to == item:
                shifts.pop(item, None)
            else:
                shifts[item] = {'seconds': round(self.when(to)[0] - self.when(item)[0], 3), 'photo': to}
            self.save(state)
            return state

    def context(self, state):
        def tag(item):    # a frame has its video's category unless given its own
            item = self.shown(state, item)
            return state['tags'].get(item) or state['tags'].get(item.split('-')[0])
        return Context(lambda i: self.when(i)[0], lambda i: 'ms' not in self.find(i)[0] and self.dated(i), state['cats'], tag)

    def generate(self, mode):
        with self.mutex:
            state = self.load()
            items, locked = self.pool(state)
            if mode in ('fair', 'event', 'time'):    # undated files have no place on a timeline
                dated = [i for i in items if self.dated(i)]
                items = dated if len(set(dated) - locked) >= SIZE else items
            photos = pick(mode, items, locked, self.context(state), state['bursts'])
            if not photos:
                raise ValueError('Every photo is locked or banned.')
            state['sets'].append({'mode': mode, 'time': time.time(), 'bursts': state['bursts'],
                                  'photos': photos, 'shifts': self.start_shifts(state, photos)})
            self.save(state)
            return state

    def face_off(self, source, state=None):
        state = state or self.load()
        items, locked = self.pool(state)
        if source == 'starred':
            items = [i for i in state['starred'] if self.find(i)]
        elif source == 'sets':
            items = {self.shown(state, i, s.get('shifts', {})) for s in state['sets'] for i in s['photos'] if self.find(i)}
        items = set(items) - locked - {self.shown(state, i) for i in locked}
        items = sorted((i for i in items if not self.is_banned(i, state['banned'])), key=self.when)
        if state['bursts']:    # always the same photo, so the choices stay valid
            items = collapse(items, set(), self.context(state), lambda burst: burst[len(burst) // 2])
        ranked, pair, left = face_off(items, state['duels'], max(0, state['goal'] - len(locked)))
        return {'ranked': ranked, 'pair': pair, 'left': left, 'items': len(items),
                'locked': sorted(locked, key=self.when), 'undo': bool(state['duels'])}

    def duel(self, win, lose):
        with self.mutex:
            state = self.load()
            if win == lose or not self.find(win) or not self.find(lose):
                raise ValueError('That photo is no longer in the folder.')
            state['duels'].append([win, lose])
            self.save(state)
            return state

    def undo_duel(self):
        with self.mutex:
            state = self.load()
            if state['duels']:
                state['duels'].pop()
                self.save(state)
            return state

    def save_face_off(self, source):
        with self.mutex:
            state = self.load()
            result = self.face_off(source, state)
            if result['pair']:
                raise ValueError('The face-off is not finished yet.')
            photos = sorted(result['ranked'] + result['locked'], key=self.when)
            state['sets'].append({'mode': 'faceoff', 'time': time.time(), 'bursts': state['bursts'],
                                  'photos': photos, 'shifts': self.start_shifts(state, photos)})
            self.save(state)
            return state

    def star(self, item, on):
        with self.mutex:
            state = self.load()
            state['starred'] = [i for i in state['starred'] if i != item]
            if on:
                if not self.find(item):
                    raise ValueError('That photo is no longer in the folder.')
                state['starred'].append(item)
            self.save(state)
            return state

    def ban(self, item, on):
        """Leave an item out of everything new. Only noted here: the file is not touched."""
        with self.mutex:
            state = self.load()
            state['banned'] = [i for i in state['banned'] if i != item]
            if on:
                if not self.find(item):
                    raise ValueError('That photo is no longer in the folder.')
                state['banned'].append(item)
                self.release(state, lambda i: self.is_banned(i, [item]))
            self.save(state)
            return state

    def tag(self, item, cat):
        with self.mutex:
            state = self.load()
            if cat is None:
                state['tags'].pop(item, None)
            elif self.find(item) and cat in [c['id'] for c in state['cats']]:
                state['tags'][item] = cat
            else:
                raise ValueError('That photo or category no longer exists.')
            self.save(state)
            return state

    def set_cats(self, cats):
        cats = [{'id': str(c['id'])[:40], 'name': str(c['name']).strip()[:40], 'n': int(c['n'])} for c in cats]
        names = [c['name'].lower() for c in cats]
        if not all(names) or len(set(names)) < len(names) or len({c['id'] for c in cats}) < len(cats):
            raise ValueError('Every category needs its own name.')
        if len(cats) > 9:
            raise ValueError('At most 9 categories.')
        if min([c['n'] for c in cats], default=0) < 0 or sum(c['n'] for c in cats) > SIZE:
            raise ValueError(f'The numbers can add up to at most {SIZE}.')
        with self.mutex:
            state = self.load()
            ids = {c['id'] for c in cats}
            state['cats'] = cats
            state['tags'] = {i: t for i, t in state['tags'].items() if t in ids}
            self.save(state)
            return state

    def set_goal(self, n):
        with self.mutex:
            state = self.load()
            have = sum(bool(self.find(i)) for i in state['locked'])
            if not 1 <= n <= 999:
                raise ValueError('Choose a number from 1 to 999.')
            if n < have:
                raise ValueError(f'{have} photos are locked. Unlock some first.')
            state['goal'] = n
            self.save(state)
            return state

    def set_bursts(self, on):
        with self.mutex:
            state = self.load()
            state['bursts'] = on
            self.save(state)
            return state

    def lock(self, item, on):
        with self.mutex:
            state = self.load()
            if on and any(self.shown(state, i) == item for i in state['locked']):
                return state
            if on and item in state['locked']:    # locked, but showing another photo: keep both
                self.settle_locks(state)
            locked = [i for i in state['locked'] if i != item]
            if on:
                state['shifts'].pop(item, None)    # lock exactly this photo
                if not self.find(item):
                    raise ValueError('That photo is no longer in the folder.')
                if self.is_banned(item, state['banned']):
                    raise ValueError('That photo is banned. Unban it first.')
                if state['frames'].get(item):
                    raise ValueError('This video has picked frames. Lock one of those instead.')
                if sum(bool(self.find(i)) for i in locked) >= state['goal']:
                    raise ValueError(f"All {state['goal']} spots are locked. Unlock one or raise the number at the top right.")
                locked.append(item)
            state['locked'] = locked
            self.save(state)
            return state

    def pick_frame(self, pid, ms, on):
        with self.mutex:
            state = self.load()
            if not self.find(f'{pid}-{ms}'):
                raise ValueError('That frame does not exist.')
            frames = set(state['frames'].get(pid, []))
            (frames.add if on else frames.discard)(ms)
            state['frames'][pid] = sorted(frames)
            if not frames:
                del state['frames'][pid]
            # Picked frames replace the whole video, and a removed frame is gone.
            drop = pid if on else f'{pid}-{ms}'
            self.release(state, lambda i: i == drop)
            self.save(state)
            return state

    def quarters(self, pid, px=0):
        """Times of the 4 frames that stand for a video, and their images if px is given."""
        p = self.byid[pid]
        with self.video_mutex[pid]:
            stamp = p['path'].stat().st_mtime_ns
            known = self.load()['quarters'].get(pid)
            if known and known['stamp'] == stamp:
                times, images = known['ms'], None
            else:
                times, images = quarter_frames(p['path'], p['ms'], px or 240)
                with self.mutex:
                    state = self.load()
                    state['quarters'][pid] = {'stamp': stamp, 'ms': times}
                    self.save(state)
        if px and not images:
            with ThreadPoolExecutor(4) as pool:
                images = list(pool.map(lambda t: grab(p['path'], t, px), times))
        return times, images

    def render(self, item, px):
        p, ms = self.find(item)
        if ms is not None:
            return grab(p['path'], ms, px)
        if 'ms' in p:
            parts = self.quarters(item, px // 2)[1]
            (w, h) = parts[0].size
            gap = max(2, max(w, h) // 80)
            sheet = Image.new('RGB', (w * 2 + gap, h * 2 + gap))
            for k, part in enumerate(parts):
                sheet.paste(part, ((w + gap) * (k % 2), (h + gap) * (k // 2)))
            return sheet
        with self.decoding, Image.open(p['path']) as im:
            im.draft('RGB', (px, px))
            im = ImageOps.exif_transpose(im)
            im.thumbnail((px, px))
            return im.convert('RGB')

    def zip_locked(self, out):
        """The locked items, oldest first. Photos are the original files, untouched."""
        state = self.load()
        items = sorted({self.shown(state, i) for i in state['locked'] if self.find(i)}, key=self.when)
        if not items:
            raise ValueError('Nothing is locked yet.')
        with zipfile.ZipFile(out, 'w') as z:    # pictures are already compressed
            for n, item in enumerate(items, 1):
                p, ms = self.find(item)
                path, stem, ext = p['path'], p['path'].stem, p['path'].suffix
                if 'ms' not in p:
                    data = path.read_bytes()
                    if ext.lower() in HEIC and data.startswith(b'\xff\xd8'):
                        ext = '.jpg'    # a JPEG under the wrong name would not open everywhere
                else:
                    image = self.render(item, 100000)    # full size
                    buf = io.BytesIO()
                    image.save(buf, 'JPEG', quality=95, subsampling=0, exif=video_exif(p, ms))
                    data, ext = buf.getvalue(), '.jpg'
                    stem += '_4frames' if ms is None else f'_at_{ms / 1000:.3f}s'
                entry = zipfile.ZipInfo(f'{n:02}_{stem}{ext}', max(time.localtime(self.when(item)[0])[:6], (1980, 1, 1, 0, 0, 0)))
                entry.external_attr = 0o644 << 16
                z.writestr(entry, data)

    def image(self, item, px, keep):
        path = self.find(item)[0]['path']
        stamp = path.stat().st_mtime_ns
        key = hashlib.sha1(os.fsencode(path) + f'|{stamp}|{item}|{px}'.encode()).hexdigest()
        out = self.thumbs / f'{key}.jpg'
        if out.exists():
            return out.read_bytes()
        buf = io.BytesIO()
        self.render(item, px).save(buf, 'JPEG', quality=85)
        if keep:
            tmp = out.with_suffix(f'.{threading.get_ident()}.tmp')
            tmp.write_bytes(buf.getvalue())
            with self.mutex:
                self.cache_bytes += len(buf.getvalue()) if not out.exists() else 0
                tmp.replace(out)
        return buf.getvalue()


# ---------- web server ----------

class Server(ThreadingHTTPServer):
    daemon_threads = True

    def handle_error(self, request, client_address):
        pass    # a browser dropping a half-loaded image is normal


class Handler(BaseHTTPRequestHandler):
    store = None

    def log_message(self, *args):
        pass

    def reply(self, body, kind='application/json', code=200, cache='no-store'):
        if not isinstance(body, bytes):
            body = json.dumps(body).encode()
        self.send_response(code)
        self.send_header('Content-Type', kind)
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', cache)
        self.send_header('Cross-Origin-Resource-Policy', 'same-origin')
        self.send_header('X-Frame-Options', 'DENY')
        self.end_headers()
        self.wfile.write(body)

    def local(self):
        """Refuse requests that other websites try to send here."""
        port = self.server.server_port
        hosts = {f'127.0.0.1:{port}', f'localhost:{port}'}
        origin = self.headers.get('Origin')
        if self.headers.get('Host') in hosts and (not origin or urlsplit(origin).netloc in hosts) \
                and self.headers.get('Sec-Fetch-Site', 'none') in ('none', 'same-origin'):
            return True
        self.reply({'error': 'Forbidden'}, code=403)

    def do_GET(self):
        if not self.local():
            return
        s, path = self.store, urlsplit(self.path).path
        m = re.fullmatch(r'/(thumb|large|peek|quarters)/([0-9a-f]{16}(?:-[0-9]{1,9})?)', path)
        if path == '/':
            self.reply(Path(__file__).with_name('page.html').read_bytes(), 'text/html; charset=utf-8')
        elif path == '/api/all':
            media = {p['id']: {k: p[k] for k in ('name', 'time', 'ratio', 'ms', 'undated') if k in p} for p in s.media}
            self.reply({'media': media, 'range': SWAP_RANGE, 'skipped': s.skipped, 'state': s.public(s.load())})
        elif path == '/api/download':
            with tempfile.TemporaryFile() as f:    # gone as soon as it is sent
                try:
                    s.zip_locked(f)
                except ValueError as e:
                    return self.reply({'error': str(e)}, code=400)
                except Exception:
                    return self.reply({'error': 'Could not read one of the locked files.'}, code=500)
                size = f.tell()
                f.seek(0)
                self.send_response(200)
                self.send_header('Content-Type', 'application/zip')
                self.send_header('Content-Length', str(size))
                self.send_header('Cache-Control', 'no-store')
                self.send_header('Cross-Origin-Resource-Policy', 'same-origin')
                self.end_headers()
                shutil.copyfileobj(f, self.wfile)
        elif path == '/api/cache':
            self.reply(s.cache_bytes)
        elif path in ('/api/faceoff/all', '/api/faceoff/sets', '/api/faceoff/starred'):
            self.reply(s.face_off(path.rsplit('/', 1)[1]))
        elif m and s.find(m[2]):
            try:
                if m[1] == 'quarters':
                    return self.reply(s.quarters(m[2])[0])
                body = s.image(m[2], {'thumb': 480, 'peek': 900, 'large': 2200}[m[1]], m[1] == 'thumb')
            except Exception:
                return self.reply({'error': 'Cannot read that file'}, code=500)
            self.reply(body, 'image/jpeg', cache='private, max-age=3600')
        else:
            self.reply({'error': 'Not found'}, code=404)

    def do_POST(self):
        if not self.local():
            return
        try:
            data = json.loads(self.rfile.read(int(self.headers.get('Content-Length') or 0)))
            s, path = self.store, self.path
            if path == '/api/generate' and data['mode'] in MODES:
                state = s.generate(data['mode'])
            elif path == '/api/lock':
                state = s.lock(str(data['id']), bool(data['on']))
            elif path == '/api/star':
                state = s.star(str(data['id']), bool(data['on']))
            elif path == '/api/shift':
                number = data.get('set')
                state = s.shift(str(data['id']), str(data['to']), None if number is None else int(number))
            elif path == '/api/ban':
                state = s.ban(str(data['id']), bool(data['on']))
            elif path == '/api/frame':
                state = s.pick_frame(str(data['id']), int(data['ms']), bool(data['on']))
            elif path == '/api/tag':
                state = s.tag(str(data['id']), data['cat'])
            elif path == '/api/cats':
                state = s.set_cats(data['cats'])
            elif path == '/api/goal':
                state = s.set_goal(int(data['n']))
            elif path == '/api/bursts':
                state = s.set_bursts(bool(data['on']))
            elif path == '/api/duel':
                state = s.duel(str(data['win']), str(data['lose']))
            elif path == '/api/undo':
                state = s.undo_duel()
            elif path == '/api/faceoff' and data['source'] in ('all', 'sets', 'starred'):
                state = s.save_face_off(data['source'])
            else:
                return self.reply({'error': 'Not found'}, code=404)
            self.reply(s.public(state))
        except (ValueError, KeyError, TypeError) as e:
            self.reply({'error': str(e)}, code=400)


def find_home():
    """The folder this script is in. `nix run` works from a read-only copy, so
    then the checkout around the current folder, or ~/Downloads/photopicker."""
    here = Path(__file__).resolve().parent
    if os.access(here, os.W_OK) and not here.is_relative_to('/nix/store'):
        return here
    cwd = Path.cwd()
    for d in (cwd, *cwd.parents, Path.home() / 'Downloads/photopicker'):
        if (d / 'photopicker.py').is_file() and (d / 'flake.nix').is_file():
            return d
    return cwd / 'photopicker-data'


def main():
    ap = argparse.ArgumentParser(description='Pick your 10 favorite photos in a local web dashboard.')
    ap.add_argument('folder', type=Path)
    ap.add_argument('-p', '--port', type=int, default=8765)
    ap.add_argument('--no-open', action='store_true', help="don't open the browser")
    ap.add_argument('--home', type=Path, help='folder to keep data/ and cache/ in (default: next to the code)')
    args = ap.parse_args()
    folder = args.folder.expanduser().resolve()
    if not folder.is_dir():
        sys.exit('That folder does not exist.')
    home = (args.home.expanduser() if args.home else find_home()).resolve()
    print(f'Saving to {home}\nReading photo dates...', flush=True)
    store = Handler.store = Store(folder, home)
    skip = store.skipped
    if not store.media:
        sys.exit('No photos found there.' + (' HEIC files need pillow-heif, which nix run includes.' if skip['heic'] else ''))
    try:
        server = Server(('127.0.0.1', args.port), Handler)
    except OSError:    # port taken
        server = Server(('127.0.0.1', 0), Handler)
    url = f'http://127.0.0.1:{server.server_port}/'
    videos = sum('ms' in p for p in store.media)
    print(f'{len(store.media) - videos} photos, {videos} videos. Dashboard: {url}  (Ctrl+C to stop)')
    if skip['heic']:
        print(f"{skip['heic']} HEIC files skipped. They need pillow-heif, which nix run includes.")
    if skip['video']:
        print(f"{skip['video']} videos skipped. To include them, install ffmpeg.")
    if skip['broken']:
        print(f"{skip['broken']} files could not be read.")
    sys.stdout.flush()
    if not args.no_open:
        webbrowser.open(url)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print()


if __name__ == '__main__':
    main()
