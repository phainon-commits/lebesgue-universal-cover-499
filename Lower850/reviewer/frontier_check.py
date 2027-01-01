"""Independent frontier topology, byte grammar and bound assembly cross-check."""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import prod
import os
from pathlib import Path
import struct
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))


Q2 = 1 << 56
SCALE = 10**6
CERT = 'f2070928b27abbf47914b42616c95200bd1b72deb307df1422796c2ed982ee37'
TOTALS = (8488743, 13906, 365, 8474527, 32640918)
AXIS = struct.Struct('<bbBI')
TABLE = struct.Struct('<HH56sQQ')
RECORD = struct.Struct('<IQQH')
UNIT = (0, 32, 0, 0)
CUTOFF = Fraction(8390831, 10**7)
MAX_LINE = 16 << 20


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read_exact(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated binary input')
    return data


def limits(axis):
    lo, hi, depth, offset = axis
    require(-16 <= lo < hi <= 48 and 0 <= depth <= 32 and 0 <= offset < 2**depth,
            'invalid dyadic interval')
    step = Fraction(hi - lo, 32 * 2**depth)
    begin = Fraction(lo, 32) + offset * step
    return begin, begin + step


def extent(box):
    return tuple(map(limits, box))


def contains(parent, child):
    return len(parent) == len(child) and all(a <= x < y <= b for (a, b), (x, y) in zip(parent, child))


def table(path):
    with path.open('rb') as source:
        require(read_exact(source, 8) == b'H8CERT1\n', 'wrong H8C signature')
        size = int.from_bytes(read_exact(source, 4), 'little')
        require(0 < size <= 5000, 'invalid H8C metadata size')
        info = json.loads(read_exact(source, size))
        require([info[k] for k in ('format', 'ext1', 'rho1', 'target', 'roots', 'blocks')]
                == ['H8C-1', 128, 72050, 838300, 12, 55], 'unexpected H8C metadata')
        bodies = info['bodies']
        blocks = []
        payload = 0
        for _ in range(55):
            a, b, axes, compressed, expanded = TABLE.unpack(read_exact(source, TABLE.size))
            require(a != b and max(a, b) < len(bodies), 'invalid block trial pair')
            require(0 < compressed < 2**28 and 0 < expanded < 2**30, 'invalid block length')
            blocks.append(((a + 4, b + 4), extent(AXIS.iter_unpack(axes))))
            payload += compressed
        source.seek(payload, 1)
        require(source.read(9) == b'H8CFIN1\n', 'invalid H8C length or footer')
    domain = ((Fraction(-1, 64), Fraction(65, 64)),) * 2 + ((0, 1),) * 6
    roots = [box for _, box in blocks]
    for i, box in enumerate(roots):
        require(contains(domain, box), f'block {i} outside common domain')
        if i < 12:
            require(all(any(y <= a or b <= x for (x, y), (a, b) in zip(box, other))
                        for other in roots[:i]), f'overlapping initial block {i}')
    volume = lambda box: prod(hi - lo for lo, hi in box)
    require(sum(map(volume, roots[:12])) == volume(domain), 'incomplete initial partition')
    return bodies, blocks


def body_limits(bodies):
    sizes = [1536, 192, 320, 448]
    for i, spec in enumerate(bodies, 4):
        kind, n = spec['fam'], spec.get('n', 5)
        if kind == 'R':
            require(n in (9, 11) and spec['div'] == n and spec['lim'] == 9, f'bad regular trial {i}')
            r = {9: 492, 11: 494}[n]
        else:
            require(kind in ('P', 'H') and n in (5, 7, 9) and (kind != 'P' or n == 5)
                    and spec['div'] == 1 and spec['lim'] == 20, f'bad irregular trial {i}')
            r = 460
        stadium(r, spec['lim'])
        sizes.append(64 * n)
    stadium(474, 15)
    stadium(487, 10)
    require(Fraction(7, 100) * (2 * Fraction(65, 64) - 1) >= Fraction(72050, SCALE),
            'R3 translation root stops short of cutoff')
    return sizes


def stadium(r, l):
    certified = Fraction(31415, 10000) * Fraction(r, 1000)**2 + 2 * Fraction(r, 1000) * Fraction(l, 100)
    require(certified > CUTOFF, 'stadium truncation below uniform cutoff')


def split(box, axis):
    require(type(axis) is int and 0 <= axis < len(box), 'split outside active coordinates')
    lo, hi, depth, offset = box[axis]
    require(depth < 32, 'split exceeds dyadic coordinate precision')
    return tuple(box[:axis] + ((lo, hi, depth + 1, 2 * offset + bit),) + box[axis + 1:]
                 for bit in (0, 1))


def sections(data, op, sizes):
    require(data, 'empty area witness')
    if op in ('A', 'B'):
        require(1 <= data[0] <= 96 and len(data) <= (34000 if op == 'A' else 45000), 'invalid extended header')
        count = data[0]
    else:
        require(33 <= data[0] <= 96 and len(data) <= 16800, 'invalid six-body header')
        count = data[0] - 32
    p = 1
    for _ in range(count):
        if op in ('A', 'B'):
            header = 8 if op == 'A' else 6
            require(p + header <= len(data), 'truncated extended column header')
            weight, runs, extra = struct.unpack_from('<IBB', data, p)
            if op == 'A':
                sample = int.from_bytes(data[p + 6:p + 8], 'little')
                require((extra == 255 and sample == 0) or
                        (extra < runs and sample < sizes[6]), 'invalid A bridge or sample')
            else:
                require(extra <= runs, 'too many B replacements')
            p += header
        else:
            header = 1 if count == 1 else 5
            require(p + header <= len(data), 'truncated six-body column header')
            runs = data[p]
            weight = 1 if count == 1 else int.from_bytes(data[p + 1:p + 5], 'little')
            p += header
        require(weight > 0 and 2 <= runs <= 64 and p + 4 * runs <= len(data), 'bad fan segments or weight')
        first = previous = None
        for _ in range(runs):
            encoded, end = struct.unpack_from('<HH', data, p)
            slot, start = divmod(encoded, 2048)
            require(slot < 6 and max(start, end) < sizes[slot] and slot != previous, 'invalid original fan segment')
            if first is None:
                first = slot
            previous = slot
            p += 4
        require(first != previous, 'fan does not close across two distinct slots')
        if op == 'B':
            require(p + 3 * extra <= len(data), 'truncated B replacements')
            previous = -1
            for _ in range(extra):
                bridge, sample = struct.unpack_from('<BH', data, p)
                require(previous < bridge < runs and sample < sizes[6], 'invalid B bridge order or sample')
                previous = bridge
                p += 3
    require(p == len(data), 'extra bytes following area witness')


class Traversal:
    def __init__(self, block, regions, sizes, base_slots, area=None):
        self.block = block
        self.regions = regions
        self.sizes = sizes
        self.base_sizes = tuple(sizes[i] for i in base_slots)
        self.area = area
        self.counts = Counter()
        self.trials = Counter()
        self.minimum = None

    def auto_link(self, box):
        projection = extent(box[:8])
        return any(contains(region, projection) for region in self.regions[self.block + 1:])

    def walk(self, tree, box, original, trial=None, depth=0):
        require(type(tree) is list and len(tree) >= 1 and depth <= 60, 'empty patch node or excessive tree depth')
        op = tree[0]
        if type(op) is int:
            require(len(tree) == 3, 'a split must have both children')
            self.counts['split'] += 1
            for child, subbox in zip(tree[1:], split(box, op)):
                self.walk(child, subbox, original, trial, depth + 1)
        elif op == 'L':
            require(len(tree) == 2 and type(tree[1]) is int and self.block < tree[1] < len(self.regions),
                    'patch link must point strictly forward')
            require(contains(self.regions[tree[1]], extent(box[:8])), 'patch link loses common poses')
            self.counts['link'] += 1
        elif op == 'T':
            require(len(tree) == 3 and trial is None and len(box) == 14, 'invalid or nested T')
            selected = tree[1]
            require(type(selected) is int and 4 <= selected < len(self.sizes), 'unknown extra trial')
            self.trials[selected] += 1
            self.walk(tree[2], box + (UNIT,) * 3, original, selected, depth + 1)
        elif op in ('A', 'B', 'W', 'D'):
            extra = op in ('A', 'B')
            require(not extra or (trial is not None and len(box) == 17), 'extended area leaf outside T')
            if op == 'D':
                require(len(tree) == 1, 'D cannot carry a replacement payload')
                data = original
            else:
                require(len(tree) == 2 and type(tree[1]) is str, 'missing area payload')
                data = bytes.fromhex(tree[1])
            sizes = self.base_sizes + ((self.sizes[trial],) if extra else ())
            sections(data, op, sizes)
            if self.area is not None:
                v = self.area(op, box if extra else box[:14], data, trial)
                if self.minimum is None or v < self.minimum:
                    self.minimum = v
            self.counts[op] += 1
        else:
            raise ValueError(f'unknown patch operation {op!r}')


def assemble(guard, level, retained, patch):
    goal, remainder = divmod(Q2 * level, SCALE)
    require(remainder != 0 and (Q2 * guard) % SCALE != 0 and level <= guard, 'invalid integer grid or guard')
    screened = (Q2 * guard + SCALE - 1) // SCALE
    raw = screened if retained is None else min(screened, retained)
    answer = raw if patch is None else min(raw, patch)
    require(goal < answer <= CUTOFF * Q2, 'assembled numerator beyond validity range')
    return raw, answer, (10**14 * answer - 1) // Q2


class ReplayArea:
    """Use the already reviewed kernels, with independent dispatch and strict goal."""

    def __init__(self, source, level):
        self.source = source
        extension = 'dll' if os.name == 'nt' else 'so'
        self.inputs = ('augment.py', 'patch.py', 'trace.py', 'project.py', 'addcore.py', 'core7.h',
                       'extra.c', 'multi.c', f'extra.{extension}', f'multi.{extension}')
        self.digests = self.checked_inputs()
        os.chdir(source)
        sys.path.insert(0, str(source))
        from augment import Engine, Extended, read_table
        self.records = read_table()[1]
        self.normal = Engine()
        self.extra = {'A': Extended(), 'B': Extended('multi')}
        self.active = {}
        self.goal = Q2 * level // SCALE

    def checked_inputs(self):
        return {name: sha(self.source / name) for name in self.inputs}

    def block(self, block):
        self.record = self.records[block]
        self.normal.bind(self.record)
        self.active.clear()

    def __call__(self, op, box, data, trial):
        if op in self.extra:
            engine = self.extra[op]
            if self.active.get(op) != trial:
                engine.bind(self.record)
                engine.more(trial)
                self.active[op] = trial
            engine.update(box)
            result = engine.lib.augmented(data, len(data), engine.v, self.goal, engine.out)
            require(result == 1, f'{op} kernel rejected payload or pose')
            bound = engine.out[0]
        else:
            bound = self.normal.check(box, data, self.goal)[0]
        require(type(bound) is int and self.goal < bound, f'{op} area numerator does not clear strict target')
        return bound


class DigestedStream:
    def __init__(self, stream):
        self.stream = stream
        self.digest = hashlib.sha256()

    def read(self, size):
        data = self.stream.read(size)
        self.digest.update(data)
        return data

    def readline(self, size):
        data = self.stream.readline(size)
        self.digest.update(data)
        return data


def trace(stream, count, max_index, allowed, guard):
    previous = 0
    for _ in range(count):
        i, n, _, size = RECORD.unpack(read_exact(stream, RECORD.size))
        require(previous < i <= max_index, 'unordered or invalid baseline leaf index')
        previous = i
        require(0 < n * SCALE < guard * Q2 and 1 <= size <= 16800, 'invalid screened numerator or witness length')
        box = tuple(AXIS.iter_unpack(read_exact(stream, 14 * AXIS.size)))
        require(contains(allowed, extent(box)), 'trace box outside its block root')
        yield i, n, box, read_exact(stream, size)
    require(stream.read(1) == b'', 'unconsumed trace bytes')


def patch_for(stream, index):
    line = stream.readline(MAX_LINE + 1)
    require(0 < len(line) <= MAX_LINE, 'missing or oversized patch record')
    item = json.loads(line)
    require(type(item) is list and len(item) == 2 and type(item[0]) is int and item[0] == index,
            'patch order/index differs from independently selected leaf')
    return item[1]


def source_identity(source, main, guard):
    library = 'engine.dll' if os.name == 'nt' else 'engine.so'
    names = ('audit.py', 'verify.py', 'blocks.py', 'bodies.py', 'engine.c', library)
    require(set(main['inputs']) == set(names), 'unexpected baseline implementation manifest')
    identity = hashlib.sha256(CERT.encode())
    for name in names:
        data = (source / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == main['inputs'][name], f'baseline source digest mismatch: {name}')
        if name == 'audit.py':
            declarations = [line.partition(b'=')[2].strip() for line in data.splitlines() if line.startswith(b'GUARD=')]
            require(declarations == [str(guard).encode()], 'requested guard differs from pinned baseline source')
        identity.update(data)
    require(identity.hexdigest() == main['source'], 'baseline source identity mismatch')


def read_block(audit_dir, patch_dir, i, main, block, replay, guard, level):
    path = audit_dir / f'block-{i:02}.json'
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == main['blocks'][i], 'baseline block manifest mismatch')
    meta = json.loads(raw)
    counts = tuple(meta['counts'])
    require(meta['id'] == main['source'] and meta['block'] == i and meta['unresolved'] == 0
            and len(counts) == 5 and counts[0] + 1 == sum(counts[1:4]), 'bad baseline block metadata')
    hist = dict(meta['hist'])
    require(sum(hist.values()) == counts[3] and len(hist) == len(meta['hist']), 'bad baseline histogram')
    expected = Counter({k: n for k, n in hist.items() if k < guard - 838300})
    require(sum(expected.values()) == meta['weak'], 'baseline histogram and weak count disagree')
    observed = Counter()
    trace_minimum = None
    allowed = block + ((0, 1),) * 6
    retained = None
    path_patch = patch_dir / f'f{i:02}.jsonl'
    with path.with_suffix('.bin').open('rb') as original, path_patch.open('rb') as patches:
        stream, patch = DigestedStream(original), DigestedStream(patches)
        for ordinal, (index, numerator, box, witness) in enumerate(
                trace(stream, meta['weak'], counts[3], allowed, guard)):
            if not ordinal%128:
                from guard66 import stop as _stop66
                _stop66()
            observed[numerator * SCALE // Q2 - 838300] += 1
            if trace_minimum is None or numerator < trace_minimum[0]:
                trace_minimum = (numerator, index)
            if numerator * SCALE >= level * Q2:
                replay.counts['retained'] += 1
                if retained is None or numerator < retained:
                    retained = numerator
            else:
                replay.counts['original_subthreshold'] += 1
                if replay.auto_link(box):
                    replay.counts['automatic'] += 1
                else:
                    replay.counts['additional'] += 1
                    try:
                        replay.walk(patch_for(patch, index), box, witness)
                    except (ValueError, RecursionError) as error:
                        raise ValueError(f'leaf {index}: {error}') from error
        require(patch.read(1) == b'', 'unconsumed patch records')
        require(stream.digest.hexdigest() == meta['trace'], 'baseline trace digest mismatch')
        require(observed == expected, 'screened trace histogram mismatch')
        if trace_minimum is not None:
            require(trace_minimum == (meta['minarea'], meta['arg']), 'baseline minimum or index differs from trace')
        require(replay.counts['additional'] + replay.counts['split'] ==
                sum(replay.counts[k] for k in ('link', 'D', 'W', 'A', 'B')), 'patch binary leaf balance failed')
    return counts, retained, replay.minimum, {path_patch.name: patch.digest.hexdigest()}


def compare(report, answer):
    for key in ('target', 'original_subthreshold', 'additional', 'retained', 'raw_min',
                'verified_numerator', 'strict_1e14', 'min_patch', 'audit_digest'):
        require(report[key] == answer[key], f'production report differs at {key}')
    require(report['inputs']['patches'] == answer['patches'], 'production report patch digests differ')
    require(all(report['inputs']['implementation'].get(name) == digest
                for name, digest in answer['numerical_inputs'].items()), 'production report area kernel digests differ')
    counts = answer['counts']
    expected = dict(W=sum(counts.get(k, 0) for k in ('W', 'A', 'B')),
                    seventh=counts.get('A', 0) + counts.get('B', 0), simultaneous=counts.get('B', 0))
    for key in ('D', 'link', 'automatic', 'split'):
        expected[key] = counts.get(key, 0)
    require(all(report['counts'].get(k, 0) == v for k, v in expected.items()), 'production report patch counts differ')
    require(report['case_counts'] == answer['extra_trial_counts'], 'production report extra trial counts differ')


def main(args):
    source = args.source.resolve()
    audit_dir = args.audit.resolve()
    patch_dir = args.patch.resolve()
    report = args.report.resolve() if args.report else None
    cert_path = source / 'dominio_838300.h8c'
    guard, level = args.guard, args.level
    require(838300 < level <= guard <= 839083 and (Q2 * level) % SCALE != 0, 'unsupported level or screening guard')
    partial = args.only_block is not None
    require(not report or (args.replay and not partial), 'report comparison requires full numerical replay')
    if not partial:
        require(sha(cert_path) == CERT, 'H8C certificate digest mismatch')
    bodies, blocks = table(cert_path)
    sizes = body_limits(bodies)
    regions = [b for _, b in blocks]
    audit_raw = (audit_dir / 'audit.json').read_bytes()
    audit = json.loads(audit_raw)
    require(audit['cert'] == CERT and audit['unresolved'] == 0 and len(audit['blocks']) == 55
            and tuple(audit['counts']) == TOTALS and audit['twice_denominator'] == Q2
            and audit['minimum'] * 10**11 > 83830184079 * Q2, 'baseline audit summary invalid')
    source_identity(source, audit, guard)
    numeric = ReplayArea(source, level) if args.replay else None
    stats, trials = Counter(), Counter()
    retained = patch_min = None
    totals = [0] * 5
    patches = {}
    ids = range(55) if not partial else (args.only_block,)
    for i in ids:
        slots, box = blocks[i]
        if numeric:
            numeric.block(i)
        replay = Traversal(i, regions, sizes, (0, 1, 2, 3) + slots, numeric)
        try:
            counts, raw, patch, digest = read_block(audit_dir, patch_dir, i, audit, box, replay, guard, level)
        except (ValueError, RecursionError) as error:
            raise ValueError(f'block {i}: {error}') from error
        totals = [a + b for a, b in zip(totals, counts)]
        stats.update(replay.counts)
        trials.update(replay.trials)
        patches.update(digest)
        if raw is not None and (retained is None or raw < retained):
            retained = raw
        if patch is not None and (patch_min is None or patch < patch_min):
            patch_min = patch
    if not partial:
        require(tuple(totals) == TOTALS, 'baseline aggregate count mismatch')
    answer = dict(target=level, guard=guard, blocks=list(ids), numerical_replay=bool(numeric),
                  counts=dict(stats), patches=patches, extra_trial_counts={str(k): v for k, v in trials.items()},
                  audit_digest=hashlib.sha256(audit_raw).hexdigest())
    for key in ('original_subthreshold', 'retained', 'additional'):
        answer[key] = stats[key]
    if numeric and not partial:
        raw_min, numerator, strict = assemble(guard, level, retained, patch_min)
        answer.update(raw_min=raw_min, verified_numerator=numerator, strict_1e14=strict,
                      min_patch=Q2 if patch_min is None else patch_min)
    if numeric:
        require(numeric.digests == numeric.checked_inputs(), 'numerical implementation files changed during replay')
        answer['numerical_inputs'] = numeric.digests
        if partial:
            answer['sample_min_patch'] = patch_min
    source_identity(source, audit, guard)
    if report:
        compare(json.loads(report.read_bytes()), answer)
        answer['production_report_matches'] = True
    print(json.dumps(answer, indent=2, sort_keys=True))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--source', type=Path, required=True)
    cli.add_argument('--audit', type=Path, required=True)
    cli.add_argument('--patch', type=Path, required=True)
    cli.add_argument('--guard', type=int, required=True)
    cli.add_argument('--level', type=int, required=True)
    cli.add_argument('--replay', action='store_true')
    cli.add_argument('--report', type=Path)
    cli.add_argument('--only-block', type=int, choices=range(55), metavar='0..54')
    main(cli.parse_args())
