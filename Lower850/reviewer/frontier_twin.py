"""Check U extensions independently and reuse the frontier byte and bound checks."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

from frontier_check import (
    CERT, Q2, SCALE, TOTALS, ReplayArea, Traversal, assemble, body_limits,
    compare, patch_for, read_block, require, sha, source_identity, table, trace,
)


class TwinTraversal(Traversal):
    def __init__(self, block, regions, sizes, base_slots, area=None):
        super().__init__(block, regions, sizes, base_slots, area)
        self.base_slots = base_slots
        self.twins = Counter()

    def walk(self, tree, box, original, trial=None, depth=0):
        if not (type(tree) is list and tree and tree[0] == 'U'):
            return super().walk(tree, box, original, trial, depth)
        require(len(tree) == 3 and depth <= 60 and trial is None and len(box) == 14,
                'invalid or nested U')
        slot = tree[1]
        require(type(slot) is int and slot in (4, 5), 'U must duplicate slot 4 or 5')
        selected = self.base_slots[slot]
        require(4 <= selected < len(self.sizes), 'invalid U trial from block table')
        rotation_and_shift = {4: slice(8, 11), 5: slice(11, 14)}[slot]
        new_box = box + box[rotation_and_shift]
        self.trials[selected] += 1
        self.twins[selected] += 1
        self.walk(tree[2], new_box, original, selected, depth + 1)


class TwinReplayArea(ReplayArea):
    def checked_inputs(self):
        return super().checked_inputs() | {'twin.py': sha(self.source / 'twin.py')}


def compare_twin(report, result):
    compare(report, result)
    require(report.get('twin_counts') == result['twin_counts'], 'production report U counts differ')


def read_audit(source, audit_dir, guard):
    raw = (audit_dir / 'audit.json').read_bytes()
    audit = json.loads(raw)
    require(audit['cert'] == CERT and audit['unresolved'] == 0 and len(audit['blocks']) == 55
            and tuple(audit['counts']) == TOTALS and audit['twice_denominator'] == Q2
            and audit['minimum'] * 10**11 > 83830184079 * Q2, 'baseline audit summary invalid')
    source_identity(source, audit, guard)
    return audit, hashlib.sha256(raw).hexdigest()


def check_slice(sample, audit_dir, audit, block, bounds, walker, guard, level):
    path = audit_dir / f'block-{block:02}.json'
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == audit['blocks'][block], 'sample block metadata digest mismatch')
    meta = json.loads(raw)
    data_path = path.with_suffix('.bin')
    require(sha(data_path) == meta['trace'], 'sample trace digest mismatch')
    with sample.open('rb') as payload:
        line = payload.readline(64)
        require(line[:1] == b'[' and b',' in line, 'missing sample leaf index')
        index = int(line[1:line.index(b',')])
        payload.seek(0)
        tree = patch_for(payload, index)
        require(payload.read(1) == b'', 'sample certificate must contain exactly one leaf record')
    with data_path.open('rb') as records:
        rows = trace(records, meta['weak'], meta['counts'][3], bounds + ((0, 1),) * 6, guard)
        row = next((row for row in rows if row[0] == index), None)
    require(row is not None, 'sample leaf absent from trace')
    _, numerator, box, witness = row
    require(numerator * SCALE < level * Q2, 'sample trace leaf already clears target')
    require(not walker.auto_link(box), 'sample trace leaf can be automatically linked')
    walker.walk(tree, box, witness)
    require(walker.twins, 'sample patch does not exercise U')
    return dict(block=block, leaf=index, target=level, guard=guard, baseline_numerator=numerator,
                sample_min_patch=walker.minimum, sample_patch_sha256=sha(sample), counts=dict(walker.counts),
                extra_trial_counts=dict(walker.trials), twin_counts=dict(walker.twins), original_axes=box)


def main(args):
    from pathlib import Path as _GuardPath66
    import sys as _guard_sys66
    _guard_sys66.path.insert(0, str(_GuardPath66(__file__).resolve().parent.parent))
    from guard66 import require_guard as _require_guard66
    _require_guard66()
    source = args.source.resolve()
    audit_dir = args.audit.resolve()
    patch_dir = args.patch.resolve() if args.patch else None
    sample = args.sample.resolve() if args.sample else None
    report = args.report.resolve() if args.report else None
    partial = args.only_block is not None
    require((patch_dir is None) != (sample is None), 'provide one of --patch or --sample')
    require(not sample or (partial and args.replay), 'sample requires --only-block and --replay')
    require(not report or (args.replay and not partial), 'report comparison requires full numerical replay')
    guard, level = args.guard, args.level
    require(838300 < level <= guard <= 839083 and Q2 * level % SCALE != 0, 'unsupported level or screening guard')
    cert_path = source / 'dominio_838300.h8c'
    if not partial:
        require(sha(cert_path) == CERT, 'H8C certificate digest mismatch')
    bodies, blocks = table(cert_path)
    sizes = body_limits(bodies)
    regions = [bounds for _, bounds in blocks]
    audit, audit_digest = read_audit(source, audit_dir, guard)
    numeric = TwinReplayArea(source, level) if args.replay else None
    stats, trials, twins = Counter(), Counter(), Counter()
    retained = patch_min = None
    totals = [0] * len(TOTALS)
    digests = {}
    blocks_to_visit = range(55) if not partial else (args.only_block,)
    for block in blocks_to_visit:
        slots, bounds = blocks[block]
        walker = TwinTraversal(block, regions, sizes, (0, 1, 2, 3) + slots, numeric)
        if numeric:
            numeric.block(block)
        if sample:
            result = check_slice(sample, audit_dir, audit, block, bounds, walker, guard, level)
            require(numeric.digests == numeric.checked_inputs(), 'numerical files changed during sample replay')
            result.update(audit_digest=audit_digest, numerical_inputs=numeric.digests)
            print(json.dumps(result, indent=2, sort_keys=True))
            return
        try:
            counts, raw, patch, patch_digest = read_block(audit_dir, patch_dir, block, audit, bounds, walker, guard, level)
        except (ValueError, RecursionError) as error:
            raise ValueError(f'block {block}: {error}') from error
        totals = [a + b for a, b in zip(totals, counts)]
        stats.update(walker.counts)
        trials.update(walker.trials)
        twins.update(walker.twins)
        digests.update(patch_digest)
        if raw is not None:
            retained = raw if retained is None else min(retained, raw)
        if patch is not None:
            patch_min = patch if patch_min is None else min(patch_min, patch)
    result = dict(target=level, guard=guard, blocks=list(blocks_to_visit), counts=dict(stats),
                  patches=digests, extra_trial_counts={str(k): v for k, v in trials.items()},
                  twin_counts={str(k): v for k, v in twins.items()}, audit_digest=audit_digest,
                  numerical_replay=bool(numeric))
    result.update({key: stats[key] for key in ('original_subthreshold', 'retained', 'additional')})
    if not partial:
        require(tuple(totals) == TOTALS, 'baseline aggregate count mismatch')
    if numeric:
        require(numeric.digests == numeric.checked_inputs(), 'numerical implementation files changed during replay')
        result['numerical_inputs'] = numeric.digests
        if partial:
            result['sample_min_patch'] = patch_min
        else:
            raw, numerator, strict = assemble(guard, level, retained, patch_min)
            result.update(raw_min=raw, verified_numerator=numerator, strict_1e14=strict,
                          min_patch=Q2 if patch_min is None else patch_min)
    source_identity(source, audit, guard)
    if report:
        compare_twin(json.loads(report.read_bytes()), result)
        result['production_report_matches'] = True
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--source', type=Path, required=True)
    cli.add_argument('--audit', type=Path, required=True)
    cli.add_argument('--patch', type=Path)
    cli.add_argument('--sample', type=Path)
    cli.add_argument('--guard', type=int, required=True)
    cli.add_argument('--level', type=int, required=True)
    cli.add_argument('--replay', action='store_true')
    cli.add_argument('--report', type=Path)
    cli.add_argument('--only-block', type=int, choices=range(55), metavar='0..54')
    main(cli.parse_args())
