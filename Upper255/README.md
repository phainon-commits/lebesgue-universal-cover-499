# Corrected upper-bound certificates

This directory concerns the planar **convex** universal-cover problem with reflections allowed. The inputs are fixed rational half-planes. A line record `[[A,B,C],label,i,d]` denotes the closed half-plane $Ax+By\le C$. The remaining fields describe its derivation. A zero denominator refers to a specific parent row or to one of two explicit replacements.

| Step | Certificate | Sides | Strict area ceiling |
| --- | --- | ---: | ---: |
| 255/1000000 | [compact186](poly58/compact186.json) | 499 | 0.844075312349875 |
| 240/1000000 | [compact187](poly58/compact187.json) | 499 | 0.844075327857321 |
| 270/1000000 | [compact188](poly58/compact188.json) | 499 | 0.844075336492213 |

The workflow checks the computational obligations of an upper-bound argument. Each ceiling in the table concerns the area of the specified polygon. Inferring a bound on the universal covering constant additionally requires the geometric reduction and the simultaneous choice of a single placement. This is a Python certificate check. The Lean files in the parent repository concern their own, earlier polygons.

## Reproduction

Run the following commands in this directory, in a clean checkout with Python 3.11 or newer. They use only the standard library. The last command writes the deterministic dense certificate to `poly58/dense186.json` and checks it. If present, the generator compares the entire byte stream against the existing file. Use a fresh checkout for a new run.

```sh
sha256sum --strict --check MANIFEST.sha256
python3 -B -I -S -W error -X utf8 -u verify.py fixed
python3 -B -I -S -W error -X utf8 -u verify.py adaptive
python3 -B -I -S -W error -X utf8 -u verify.py compact
python3 -B -I -S -W error -X utf8 -u verify.py dense
```

- `fixed` replays 28 reports. They cover finite comparisons for the small, ordinary and transferred motions, the left-hand entry and continuation, the 121-panel support certificates and their actual right-hand interfaces. The seven-point test is a necessary condition on the directions in its stated range. The extra step values in individual comparison lemmas are regression cases, with no corresponding claim of a universal cover.
- `adaptive` applies the corrected last two slopes and independently subdivides all three angular domains for the three displayed steps. See [adjust.py](uw28/right74/right90/adjust.py). The original unadjusted lists are inputs for comparisons and negative controls. The scalar-only mode leaves three loops unchecked.
- `compact` regenerates the three tables, checks the original support inequalities with outward enclosures and verifies 33 rejection tests per table. [direct.py](direct.py) rechecks all pairs of vertices and constraints with exact integers and independently encloses the area.
- `dense` repeats the construction at a fixed refinement factor of 96 for the first step. Both polygon checks use the cyclic order and strict turns. The separate trapezoid calculation also verifies the parent support data used by the table. Its area sum uses a denominator of $2\cdot10^{72}$ and signed floor and ceiling operations.

The files in [checks.json](checks.json) are represented by canonical JSON digests recorded before the replay. These digests check reproducibility. The tests themselves recompute the inequalities. Input pins include the historical source files used in [local.py](prec28/base/local.py). Keep their original line endings. See [the upstream notice](prec28/base/source/NOTICE.txt) and the repository notices for attribution.
