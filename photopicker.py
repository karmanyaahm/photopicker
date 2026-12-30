#!/usr/bin/env python3
"""Pick your 10 favorite photos out of hundreds, in a local web dashboard.

    nix run . -- /path/to/photos

Videos count as one photo, shown as a grid of 4 frames, until you pick frames
from them. Each picked frame then counts as its own photo.

Your files are only read, never changed or copied, and only this computer can
open the page. Everything you choose is kept in data/ next to this script, and
small JPEG thumbnails in cache/, saved the first time each is shown.
"""
import argparse, hashlib, io, itertools, json, math, os, random, re, shutil, subprocess, sys, threading, time, webbrowser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlsplit

from PIL import Image, ImageChops, ImageOps, ImageStat

SIZE = 10
TYPES = {'.jpg', '.jpeg', '.png', '.webp', '.gif'}
HEIC = {'.heic', '.heif'}
VIDEO = {'.mp4', '.mov', '.m4v', '.webm', '.mkv', '.3gp', '.avi'}
try:
    import pillow_heif
    pillow_heif.register_heif_opener()
    TYPES |= HEIC
except ImportError:
    pass


# ---------- picking ----------
#
# Every mode gets the items oldest first, the locked ones, and a Context, and
# returns the chosen items. Locked items are always in, and use up their slot.

EVENT_GAP = 3 * 3600    # a quiet gap this long starts a new event
BURST_GAP = 5           # photos this close together are one burst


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


def one_per_group(groups, locked):
    """At most one item per group, with the chosen groups spread over the timeline.

    Only when there are fewer than 10 groups do some give a second item."""
    need = SIZE - len(locked)
    taken = [len(locked.intersection(g)) for g in groups]
    left = [[i for i in g if i not in locked] for g in groups]
    out = set(locked)
    if len(groups) >= SIZE:
        empty = [s for s in slices(range(len(groups)), SIZE) if not any(taken[g] for g in s)]
        turns = [[random.choice(s) for s in random.sample(empty, need)]]
    else:
        turns = iter(lambda: [g for g in range(len(groups)) if left[g] and taken[g] == min(
            taken[h] for h in range(len(groups)) if left[h])], None)
    for turn in turns:
        for g in random.sample(turn, min(need, len(turn))):
            pick = random.choice(left[g])
            left[g].remove(pick)
            out.add(pick)
            taken[g] += 1
            need -= 1
        if not need or not any(left):
            return out
    return out


def pick_random(ids, locked, ctx):
    """Every unlocked item has the same chance."""
    return locked | set(random.sample([i for i in ids if i not in locked], SIZE - len(locked)))


def pick_fair(ids, locked, ctx):
    """One from each of 10 slices holding equal numbers of items."""
    return one_per_group(slices(ids, SIZE), locked)


def pick_event(ids, locked, ctx):
    """Chronological fair over events instead of items, one item per event."""
    return one_per_group(split(ids, lambda a, b: ctx.when(b) - ctx.when(a) > EVENT_GAP), locked)


def pick_time(ids, locked, ctx):
    """One per stretch of time, all stretches equally long.

    Stretches with nothing in them are ignored, so they are made shorter until
    at least 10 have something."""
    start, end = ctx.when(ids[0]), ctx.when(ids[-1])
    count = SIZE
    while True:
        width = (end - start) / count
        groups = split(ids, lambda a, b: width and int((ctx.when(a) - start) / width) != int((ctx.when(b) - start) / width))
        if len(groups) >= SIZE or width < 1:
            return one_per_group(groups, locked)
        count += max(1, count // 10)


def pick_category(ids, locked, ctx):
    """The number you set for each category, at random within it.

    If that leaves gaps, uncategorized items fill them, then any others."""
    room, out, slots = SIZE - len(locked), set(locked), []
    for cat in ctx.cats:
        have = sum(ctx.tag(i) == cat['id'] for i in locked)
        slots += [cat['id']] * max(0, cat['n'] - have)
    for cat in random.sample(slots, min(room, len(slots))):
        free = [i for i in ids if i not in out and ctx.tag(i) == cat]
        if free:
            out.add(random.choice(free))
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
    if len(ids) <= SIZE:
        return list(ids)
    pool = collapse(ids, locked, ctx) if bursts else ids
    if len(pool) > SIZE:
        out = MODES[mode](pool, locked, ctx)
    else:    # too few bursts: fill up with their other photos
        rest = [i for i in ids if i not in pool]
        out = set(pool) | set(random.sample(rest, SIZE - len(pool)))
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


def read_photo(path):
    with Image.open(path) as im:
        exif, (w, h) = im.getexif(), im.size
    if exif.get(0x0112, 1) in (5, 6, 7, 8):
        w, h = h, w
    when = None
    for value in (exif.get_ifd(0x8769).get(0x9003), exif.get(0x0132)):
        try:
            when = datetime.strptime(str(value).strip('\0 '), '%Y:%m:%d %H:%M:%S').timestamp()
            break
        except (ValueError, OverflowError, OSError):
            pass
    if when is None:
        when = (name_date(path.name) or [path.stat().st_mtime])[0]
    return {'time': when, 'ratio': round(w / h, 3)}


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
    if when is None:
        when = named[0] if named else path.stat().st_mtime
    return {'time': when, 'ratio': round(w / h, 3), 'ms': int(float(fmt['duration']) * 1000)}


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
            if ext in TYPES or ext in VIDEO and have_ffmpeg:
                paths.append(Path(root, name))
            elif ext in HEIC:
                skipped['heic'] += 1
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
    skipped['broken'] = items.count(None)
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
        state = {'sets': [], 'locked': [], 'starred': [], 'frames': {}, 'cats': [], 'tags': {},
                 'bursts': False, 'duels': [], 'quarters': {}}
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

    def when(self, item):
        p, ms = self.find(item)
        return p['time'] + (ms or 0) / 1000, p['name'], ms or 0

    def pool(self, state):
        """Everything a new set can draw from, oldest first, and what is locked."""
        locked = {i for i in state['locked'] if self.find(i)}
        items = set(locked)
        for pid in self.byid:
            items.update([f'{pid}-{ms}' for ms in state['frames'].get(pid, [])] or [pid])
        return sorted(items, key=self.when), locked

    def context(self, state):
        def tag(item):    # a frame has its video's category unless given its own
            return state['tags'].get(item) or state['tags'].get(item.split('-')[0])
        return Context(lambda i: self.when(i)[0], lambda i: 'ms' not in self.find(i)[0], state['cats'], tag)

    def generate(self, mode):
        with self.mutex:
            state = self.load()
            items, locked = self.pool(state)
            state['sets'].append({'mode': mode, 'time': time.time(), 'bursts': state['bursts'],
                                  'photos': pick(mode, items, locked, self.context(state), state['bursts'])})
            self.save(state)
            return state

    def face_off(self, source, state=None):
        state = state or self.load()
        items, locked = self.pool(state)
        if source == 'starred':
            items = [i for i in state['starred'] if self.find(i)]
        elif source == 'sets':
            items = {i for s in state['sets'] for i in s['photos'] if self.find(i)}
        items = sorted(set(items) - locked, key=self.when)
        if state['bursts']:    # always the same photo, so the choices stay valid
            items = collapse(items, set(), self.context(state), lambda burst: burst[len(burst) // 2])
        ranked, pair, left = face_off(items, state['duels'], SIZE - len(locked))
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
            state['sets'].append({'mode': 'faceoff', 'time': time.time(), 'bursts': state['bursts'],
                                  'photos': sorted(result['ranked'] + result['locked'], key=self.when)})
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

    def set_bursts(self, on):
        with self.mutex:
            state = self.load()
            state['bursts'] = on
            self.save(state)
            return state

    def lock(self, item, on):
        with self.mutex:
            state = self.load()
            locked = [i for i in state['locked'] if i != item]
            if on:
                if not self.find(item):
                    raise ValueError('That photo is no longer in the folder.')
                if state['frames'].get(item):
                    raise ValueError('This video has picked frames. Lock one of those instead.')
                if sum(bool(self.find(i)) for i in locked) >= SIZE:
                    raise ValueError(f'All {SIZE} spots are locked. Unlock one first.')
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
            state['locked'] = [i for i in state['locked'] if i != drop]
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
            (w, h), gap = parts[0].size, max(2, px // 160)
            sheet = Image.new('RGB', (w * 2 + gap, h * 2 + gap))
            for k, part in enumerate(parts):
                sheet.paste(part, ((w + gap) * (k % 2), (h + gap) * (k // 2)))
            return sheet
        with self.decoding, Image.open(p['path']) as im:
            im.draft('RGB', (px, px))
            im = ImageOps.exif_transpose(im)
            im.thumbnail((px, px))
            return im.convert('RGB')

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
            media = {p['id']: {k: p[k] for k in ('name', 'time', 'ratio', 'ms') if k in p} for p in s.media}
            self.reply({'media': media, 'skipped': s.skipped, 'state': s.public(s.load())})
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
            elif path == '/api/frame':
                state = s.pick_frame(str(data['id']), int(data['ms']), bool(data['on']))
            elif path == '/api/tag':
                state = s.tag(str(data['id']), data['cat'])
            elif path == '/api/cats':
                state = s.set_cats(data['cats'])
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
