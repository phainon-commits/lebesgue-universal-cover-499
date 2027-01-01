"""Small positive and fail-closed cases for the independent checker."""

from io import BytesIO
import json
import struct

from frontier_check import (AXIS, Q2, RECORD, SCALE, UNIT, Traversal, assemble,
                            extent, patch_for, split, trace)


def main():
    tested = []

    def rejects(label, call):
        try:
            call()
        except ValueError:
            tested.append(label)
        else:
            raise AssertionError(f'accepted {label}')

    def accepts(label, predicate):
        if not predicate:
            raise AssertionError(f'failed {label}')
        tested.append(label)

    base_box = (UNIT,) * 14
    common = extent(base_box[:8])
    left, right = split(base_box, 0)
    accepts('closed children share exact midpoint', extent(left)[0][1] == extent(right)[0][0])
    regions = [common, extent(left[:8]), extent(right[:8])]
    segments = struct.pack('<HHHH', 0, 1, 2048, 1)
    ordinary = b'\x21\x02' + segments

    def multi(pairs, weight=1):
        return (b'\x01' + struct.pack('<IBB', weight, 2, len(pairs)) + segments +
                b''.join(struct.pack('<BH', *pair) for pair in pairs)).hex()

    def tx(tree, box=base_box):
        walker = Traversal(0, regions, [1536, 192, 320, 448, 320, 576], (0, 1, 2, 3, 4, 5))
        walker.walk(tree, box, ordinary)
        return walker

    valid = ['B', multi([(0, 319), (1, 319)], (1 << 32) - 1)]
    accepts('valid T/B supports shared sample and maximal weight', tx(['T', 4, valid]).counts['B'] == 1)
    switched = tx([7, ['T', 5, ['B', multi([(0, 320)])]], ['T', 4, valid]])
    accepts('separate sibling T bindings', switched.trials == {4: 1, 5: 1})
    accepts('exact links partition both closed children', tx([0, ['L', 1], ['L', 2]]).counts['link'] == 2)
    accepts('split seventh axis within T', tx(['T', 4, [16, valid, valid]]).counts['B'] == 2)
    accepts('original W/D remains legal within T', tx(['T', 4, [15, ['D'], ['W', ordinary.hex()]]]).counts['D'] == 1)
    walker = Traversal(0, regions, [1536] * 6, tuple(range(6)))
    accepts('automatic link only for contained projection', walker.auto_link(left) and not walker.auto_link(base_box))

    for label, tree in (
        ('B without T', valid), ('nested T', ['T', 4, ['T', 5, valid]]),
        ('bool T id', ['T', True, valid]), ('T id out of range', ['T', 6, valid]),
        ('split seventh axis outside T', [16, ['D'], ['D']]), ('bool split', [True, ['D'], ['D']]),
        ('split missing child', [0, ['D']]), ('split with null child', [0, ['D'], None]),
        ('self link', ['L', 0]), ('link with only partial common coverage', ['L', 1]),
        ('link to a sibling projection', [0, ['L', 2], ['L', 2]]),
        ('duplicate bridge', ['T', 4, ['B', multi([(0, 4), (0, 5)])]]),
        ('descending bridges', ['T', 4, ['B', multi([(1, 4), (0, 5)])]]),
        ('out of range bridge', ['T', 4, ['B', multi([(2, 5)])]]),
        ('out of range sample', ['T', 4, ['B', multi([(0, 320)])]]),
        ('zero weight', ['T', 4, ['B', multi([(0, 5)], 0)]]),
        ('truncated B', ['T', 4, ['B', valid[1][:-2]]]),
        ('extra B byte', ['T', 4, ['B', valid[1] + '00']]),
        ('missing T branch', ['T', 4]), ('D carries witness', ['D', ordinary.hex()]),
        ('null placeholder', None),
    ):
        rejects(label, lambda tree=tree: tx(tree))
    rejects('dyadic depth overflow', lambda: tx([0, ['D'], ['D']], ((0, 32, 32, 0),) + base_box[1:]))
    accepts('patch index exact', patch_for(BytesIO(b'[3,["D"]]\n'), 3) == ['D'])
    rejects('wrong patch order', lambda: patch_for(BytesIO(b'[4,["D"]]\n'), 3))
    rejects('bool patch index', lambda: patch_for(BytesIO(b'[true,["D"]]\n'), 1))
    rejects('missing patch record', lambda: patch_for(BytesIO(), 3))

    guard, level = 838600, 838500
    floor = Q2 * level // SCALE
    first = floor + 1
    allowed = extent(base_box)

    def record(index, numerator):
        return (RECORD.pack(index, numerator, 0, len(ordinary)) +
                b''.join(AXIS.pack(*axis) for axis in base_box) + ordinary)

    row = record(1, first)
    accepts('stream reads next strict integer', next(trace(BytesIO(row), 1, 2, allowed, guard))[1] == first)
    rejects('trace duplicate index', lambda: list(trace(BytesIO(row + row), 2, 2, allowed, guard)))
    rejects('trace trailing bytes', lambda: list(trace(BytesIO(row + row), 1, 2, allowed, guard)))
    rejects('trace truncated payload', lambda: list(trace(BytesIO(row[:-1]), 1, 2, allowed, guard)))
    rejects('trace reaches screening guard', lambda: list(trace(BytesIO(record(1, Q2 * guard // SCALE + 1)), 1, 2, allowed, guard)))
    rejects('target exceeds screening guard', lambda: assemble(838400, level, first, first))
    rejects('patch one unit too low', lambda: assemble(guard, level, first, floor))
    rejects('unbounded reported numerator bypasses cutoff', lambda: assemble(839100, 839050, None, None))
    raw, bound, decimal = assemble(guard, level, first + 2, first + 1)
    accepts('integer minima and strict decimal', raw == first + 2 and bound == first + 1 and
            decimal * Q2 < 10**14 * bound <= (decimal + 1) * Q2)
    print(json.dumps({'passed': len(tested), 'cases': tested}, indent=2))


if __name__ == '__main__':
    main()
