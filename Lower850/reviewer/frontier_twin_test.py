"""Synthetic U traversal, diagonal coverage and report checks."""

from fractions import Fraction
import json
import struct

from frontier_check import UNIT, extent
from frontier_twin import TwinTraversal, compare_twin


def main():
    passed = []
    samples = []

    def check(name, value):
        if not value:
            raise AssertionError(name)
        passed.append(name)

    def reject(name, run):
        try:
            run()
        except ValueError:
            passed.append(name)
        else:
            raise AssertionError(f'accepted {name}')

    first = ((0, 32, 1, 0), (0, 32, 2, 1), (0, 32, 3, 3))
    second = ((0, 32, 2, 3), (0, 32, 1, 1), (0, 32, 3, 4))
    original = (UNIT,) * 8 + first + second
    common = extent(original[:8])
    sizes = [1536, 192, 320, 448, 320, 576]
    slots = (0, 1, 2, 3, 5, 4)
    segments = struct.pack('<HHHH', 0, 1, 2048, 1)
    plain = b'\x21\x02' + segments

    def multi(sample):
        return ['B', (b'\x01' + struct.pack('<IBB', 1, 2, 1) + segments + struct.pack('<BH', 0, sample)).hex()]

    single = ['A', (b'\x01' + struct.pack('<IBBH', 1, 2, 0, 10) + segments).hex()]

    def record(op, box, data, trial):
        samples.append((op, box, trial))
        return 100 + len(samples)

    def walk(tree, depth=0):
        samples.clear()
        walker = TwinTraversal(0, [common, common], sizes, slots, record)
        walker.walk(tree, original, plain, depth=depth)
        return walker

    four = walk(['U', 4, multi(575)])
    check('U-4 uses slot-specific axes and actual trial ID', samples == [('B', original + first, 5)]
          and four.twins == {5: 1} and four.trials == {5: 1})
    five = walk(['U', 5, multi(319)])
    check('U-5 uses different slot-specific axes and actual trial ID', samples == [('B', original + second, 4)]
          and five.twins == {4: 1})
    walk([8, ['U', 4, multi(575)], ['U', 4, multi(575)]])
    check('U copies current split boxes rather than roots', samples[0][1][8] == samples[0][1][14]
          and samples[1][1][8] == samples[1][1][14] and samples[0][1][14] != samples[1][1][14])
    walk(['U', 5, [16, multi(319), multi(319)]])
    left, right = (extent(sample[1]) for sample in samples)
    check('post-U seventh split preserves shared midpoint and original axis', left[16][1] == right[16][0]
          and left[13] == right[13] == (left[16][0], right[16][1])
          and left[16][1] == Fraction(9, 16))
    walk(['U', 5, [13, multi(319), multi(319)]])
    check('post-U ordinary split preserves the independent seventh interval',
          all(shape[16] == original[13] for _, shape, _ in samples) and samples[0][1][13] != samples[1][1][13])
    mixed = walk([0, ['T', 5, single], ['U', 4, [9, ['D'], ['W', plain.hex()]]]])
    check('T and U accumulate by the actual trial ID', mixed.trials == {5: 2} and mixed.twins == {5: 1})
    check('under U ordinary witnesses use only fourteen axes', [len(shape) for _, shape, _ in samples] == [17, 14, 14])
    check('A under U binds the repeated actual trial', walk(['U', 5, single]).counts == {'A': 1})
    check('link under U preserves common projection', walk(['U', 5, ['L', 1]]).counts == {'link': 1})

    for label, bad in (
        ('missing U child', ['U', 4]), ('extra U child', ['U', 4, ['D'], ['D']]),
        ('null U child', ['U', 4, None]), ('boolean slot', ['U', True, ['D']]),
        ('non-integer slot', ['U', 4.0, ['D']]), ('ordinary slot outside allowed pair', ['U', 3, ['D']]),
        ('extra slot outside allowed pair', ['U', 6, ['D']]),
        ('nested U inside U', ['U', 4, ['U', 5, ['D']]]),
        ('nested U inside T', ['T', 5, ['U', 4, ['D']]]),
        ('nested T inside U', ['U', 4, ['T', 5, ['D']]]),
        ('B sample valid only for other slot', ['U', 5, multi(575)]),
        ('B without added slot', multi(319)),
        ('U with a missing split sibling', ['U', 4, [14, multi(575)]]),
    ):
        reject(label, lambda bad=bad: walk(bad))
    reject('U at the depth limit needs a child beyond the limit', lambda: walk(['U', 4, ['D']], depth=60))

    report = dict.fromkeys(('target', 'original_subthreshold', 'additional', 'retained', 'raw_min',
                           'verified_numerator', 'strict_1e14', 'min_patch', 'audit_digest'), 0)
    result = report | dict(patches={}, numerical_inputs={'twin.py': 'a'}, counts={'B': 1},
                           extra_trial_counts={'5': 2}, twin_counts={'5': 1})
    report.update(inputs={'patches': {}, 'implementation': {'twin.py': 'a'}},
                  counts={'W': 1, 'seventh': 1, 'simultaneous': 1}, case_counts={'5': 2}, twin_counts={'5': 1})
    compare_twin(report, result)
    passed.append('report compares shared and U-only counts')
    reject('wrong production U-only counts', lambda: compare_twin(report | {'twin_counts': {'5': 2}}, result))
    reject('missing production U-only counts', lambda: compare_twin({k: v for k, v in report.items() if k != 'twin_counts'}, result))
    reject('wrong production shared counts', lambda: compare_twin(report | {'case_counts': {'5': 1}}, result))
    reject('production implementation does not bind twin.py',
           lambda: compare_twin(report | {'inputs': {'patches': {}, 'implementation': {}}}, result))
    print(json.dumps({'passed': len(passed), 'cases': passed}, indent=2))


if __name__ == '__main__':
    main()
