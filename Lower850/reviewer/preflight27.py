"""Bind the release, original report, join ledger and all 55 patch streams."""

import argparse
import copy
import hashlib
import json
from pathlib import Path
import re


DEN = 1 << 56
SCALE = 10**6
DOMAIN = 'f2070928b27abbf47914b42616c95200bd1b72deb307df1422796c2ed982ee37'
PATCH_NAMES = tuple(f'f{i:02}.jsonl' for i in range(55))
COUNT_KEYS = ('automatic', 'split', 'link', 'D', 'W', 'seventh', 'simultaneous')


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def natural(value):
    return type(value) is int and value >= 0


def key_in(key, low, high):
    return (type(key) is str and re.fullmatch(r'0|[1-9][0-9]*', key)
            and low <= int(key) < high)


def report_counts(report):
    scalars = {name: report[name] for name in ('original_subthreshold', 'additional', 'retained')}
    require(all(natural(n) for n in scalars.values()), 'noninteger or negative report tally')
    counts = report['counts']
    require(all(k in COUNT_KEYS and natural(v) for k, v in counts.items()), 'unknown or invalid patch tally')
    c = {k: counts.get(k, 0) for k in COUNT_KEYS}
    require(scalars['original_subthreshold'] == c['automatic'] + scalars['additional'], 'frontier balance')
    require(scalars['additional'] + c['split'] == c['link'] + c['D'] + c['W'], 'patch tree balance')
    require(c['simultaneous'] == c['seventh'] <= c['W'], 'extended witness balance')
    require(scalars['retained'] + scalars['original_subthreshold'] <= 8474527, 'too many screened leaves')
    trials, twins = report['case_counts'], report.get('twin_counts', {})
    for tallies in (trials, twins):
        require(all(key_in(k, 4, 24) and natural(n) and n > 0 for k, n in tallies.items()), 'invalid T or U tally')
    require(all(n <= trials.get(k, 0) for k, n in twins.items()), 'U not contained in T plus U')
    return scalars, c, trials, twins


def report_fraction(report, level, guard):
    require(type(report['target']) is int and report['target'] == level and report['domain'] == DOMAIN
            and type(report['twice_den']) is int and report['twice_den'] == DEN, 'report target or domain')
    first = level * DEN // SCALE + 1
    screened = guard * DEN // SCALE + 1
    n, patch, raw, decimal = (report[k] for k in ('verified_numerator', 'min_patch', 'raw_min', 'strict_1e14'))
    require(all(natural(x) for x in (n, patch, raw, decimal)) and n == min(patch, raw)
            and first <= n <= screened and decimal == (n * 10**14 - 1) // DEN, 'report minimum or strict decimal')
    require(report['minimum_uniform'] == first, 'uniform target floor')
    require(raw < screened if report['retained'] else raw == screened, 'retained minimum or sentinel')
    return n


def validate(release, original, joins, streams, fresh=None):
    """Check reports against {patch filename: (SHA-256, byte size, line count)}."""
    level, guard, target, d, rows = (release[k] for k in ('lower', 'guard', 'numerator', 'denominator', 'rows'))
    require(all(natural(n) for n in (level, guard, target, d, rows)) and d == DEN
            and 838300 < level <= guard == 839083 and release['certificate_sha256'] == DOMAIN, 'release target or domain')
    require(level * DEN < target * SCALE and target * 10**7 < 8390831 * DEN, 'release threshold or cutoff margin')
    require(set(streams) == set(PATCH_NAMES), 'incomplete patch file set')
    hashes = {name: streams[name][0] for name in PATCH_NAMES}
    require(original['inputs']['patches'] == hashes, 'original report patch digest')
    require(joins['hashes'] == list(hashes.values()), 'join patch digest')
    hits = joins['hits']
    require(all(key_in(k, 0, 10**9) and natural(n) and n > 0 for k, n in hits.items()), 'join phase tally')
    require(natural(joins['rows']) and rows == joins['rows'] == sum(hits.values())
            == sum(s[2] for s in streams.values()), 'join row count')
    require(natural(joins['bytes']) and joins['bytes'] == sum(s[1] for s in streams.values()), 'join byte count')
    original_counts = report_counts(original)
    require(original['additional'] == rows, 'original report patch row count')
    require(report_fraction(original, level, guard) == target, 'release differs from original report')
    if fresh is not None:
        require(fresh['inputs']['patches'] == hashes, 'fresh replay patch digest')
        require(report_counts(fresh) == original_counts, 'fresh replay count differs')
        require(report_fraction(fresh, level, guard) >= target, 'fresh replay falls short of release')
    return dict(level=level, rows=rows, patch_files=len(hashes), published_numerator=target,
                replay_numerator=None if fresh is None else fresh['verified_numerator'])


def inspect_stream(path):
    digest = hashlib.sha256()
    size = lines = 0
    last = b'\n'
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 18), b''):
            digest.update(chunk)
            size += len(chunk)
            lines += chunk.count(b'\n')
            last = chunk[-1:]
    require(last == b'\n', f'patch row does not end in newline: {path.name}')
    return digest.hexdigest(), size, lines


def bind(root, fresh=None):
    root = Path(root)
    patch = root / 'lower' / 'patch'
    streams = {p.name: inspect_stream(p) for p in patch.glob('*.jsonl')}
    def read(path):
        return json.loads(path.read_bytes())
    return validate(read(root / 'release.json'), read(root / 'lower' / 'original.json'),
                    read(root / 'lower' / 'joins.json'), streams, fresh)


def self_test():
    streams = {name: (hashlib.sha256(name.encode()).hexdigest(), i + 1, 1)
               for i, name in enumerate(PATCH_NAMES)}
    hashes = {name: s[0] for name, s in streams.items()}
    level = 838500
    n = level * DEN // SCALE + 3
    release = dict(lower=level, guard=839083, numerator=n, denominator=DEN,
                   rows=55, certificate_sha256=DOMAIN)
    original = dict(target=level, domain=DOMAIN, additional=55, retained=3,
                    original_subthreshold=60, counts={'automatic': 5, 'split': 2, 'link': 11,
                    'D': 16, 'W': 30, 'seventh': 22, 'simultaneous': 22},
                    case_counts={'5': 7}, twin_counts={'5': 3}, inputs={'patches': hashes, 'implementation': {'engine.dll': 'x'}},
                    min_patch=n, raw_min=n+10, verified_numerator=n, twice_den=DEN,
                    minimum_uniform=n-2, strict_1e14=(n*10**14-1)//DEN)
    joins = dict(hashes=list(hashes.values()), rows=55, hits={'0': 49, '2': 6},
                 bytes=sum(s[1] for s in streams.values()))
    fresh = dict(original, min_patch=n+1, verified_numerator=n+1, strict_1e14=((n+1)*10**14-1)//DEN,
                 inputs={'patches': hashes, 'implementation': {'engine.so': 'y'}})
    good = release, original, joins, streams, fresh
    validate(*good)
    validate(*good[:-1])
    pre_reuse = {k: v for k, v in original.items() if k != 'twin_counts'}
    validate(release, pre_reuse, joins, streams, dict(pre_reuse, twin_counts={}))
    negatives = [
        (0, ('numerator',), n-1, 'release differs'),
        (0, ('denominator',), DEN//2, 'release target'),
        (1, ('strict_1e14',), 0, 'strict decimal'),
        (1, ('inputs', 'patches'), dict(hashes, **{'f54.jsonl': 'x'}), 'original report patch digest'),
        (1, ('counts', 'split'), 3, 'patch tree balance'),
        (1, ('twin_counts', '5'), 8, 'U not contained'),
        (2, ('hashes',), list(reversed(joins['hashes'])), 'join patch digest'),
        (2, ('bytes',), joins['bytes']+1, 'join byte count'),
        (2, ('hits', '2'), 7, 'join row count'),
        (3, ('f54.jsonl',), (hashes['f54.jsonl'], 55, 2), 'join row count'),
        (4, ('inputs', 'patches'), dict(hashes, **{'f00.jsonl': 'x'}), 'fresh replay patch digest'),
        (4, ('counts', 'seventh'), 23, 'extended witness balance'),
        (4, ('retained',), 4, 'fresh replay count differs'),
    ]
    rejected = []
    def reject(data, reason):
        try:
            validate(*data)
        except ValueError as exc:
            require(reason in str(exc), f'expected {reason}: {exc}')
            rejected.append(reason)
        else:
            raise ValueError(f'accepted {reason}')
    for index, keys, value, reason in negatives:
        bad = [copy.deepcopy(entry) for entry in good]
        obj = bad[index]
        for key in keys[:-1]:
            obj = obj[key]
        obj[keys[-1]] = value
        reject(bad, reason)
    reject((release, original, joins, {k: streams[k] for k in PATCH_NAMES[:-1]}, fresh), 'incomplete patch file set')
    too_low = dict(fresh, min_patch=n-1, verified_numerator=n-1, strict_1e14=((n-1)*10**14-1)//DEN)
    reject((*good[:-1], too_low), 'fresh replay falls short of release')
    return dict(positive=3, negative=len(rejected), rejected=rejected)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument('--fresh', type=Path)
    parser.add_argument('--self-test', action='store_true')
    options = parser.parse_args()
    if options.self_test:
        result = self_test()
    else:
        fresh = None if options.fresh is None else json.loads(options.fresh.read_bytes())
        result = bind(options.root, fresh)
    print(json.dumps(result, indent=2))
