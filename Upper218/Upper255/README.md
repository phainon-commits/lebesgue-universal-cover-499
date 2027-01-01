# Corrected upper-bound certificates

This directory concerns the planar **convex** universal-cover problem with reflections allowed. The inputs are fixed rational half-planes. A line record `[[A,B,C],label,i,d]` denotes the closed half-plane $Ax+By\le C$. The remaining fields describe its derivation. A zero denominator refers to a specific parent row or to one of two explicit replacements.

| Step | Certificate | Sides | Strict area ceiling |
| --- | --- | ---: | ---: |
| 255/1000000 | [dense186 generator](poly58/table186.py) | 41,249 | 0.844075308908675 |
| 255/1000000 | [compact186](poly58/compact186.json) | 499 | 0.844075312349875 |
| 240/1000000 | [compact187](poly58/compact187.json) | 499 | 0.844075327857321 |
| 270/1000000 | [compact188](poly58/compact188.json) | 499 | 0.844075336492213 |

The [geometric proof in Chinese](PROOF.zh.md) gives the reduction from arbitrary sets of diameter at most one, the choice of one rigid motion satisfying the entire support system, and the conversion into rational polygons. It applies to the two step-255 entries. Their tighter bound gives $\Lambda<0.844075308908675$. The step-240 and step-270 rows are numerical comparisons only.

The workflow checks the numerical parts of this proof with rational and outward-rounded interval arithmetic. It also rechecks the final lists of half-planes and their areas. The analytic implications in the text require mathematical review. The Lean files on the parent branch concern earlier witnesses.

## Reproduction

Run the following commands in this directory, in a clean checkout with Python 3.11 or newer. They use only the standard library. The last command writes the deterministic dense certificate to `poly58/dense186.json` and checks it. If present, the generator compares the entire byte stream against the existing file. Use a fresh checkout for a new run.

```sh
sha256sum --strict --check MANIFEST.sha256
python3 -B -I -S -W error -X utf8 -u verify.py parents
python3 -B -I -S -W error -X utf8 -u verify.py fixed
python3 -B -I -S -W error -X utf8 -u verify.py adaptive
python3 -B -I -S -W error -X utf8 -u verify.py compact
python3 -B -I -S -W error -X utf8 -u verify.py dense
```

- `parents` replays seven reports for the exact parameters, initial curve and symmetries, lower chord, two reflections and extra support. The checks connect the inputs across the lemmas and compare the independent top equation enclosures. See [parents.json](parents.json).
- `fixed` replays 28 reports. They cover finite comparisons for the small, ordinary and transferred motions, the left-hand entry and continuation, the 121-panel support certificates and their actual right-hand interfaces. The seven-point test is a necessary condition on the directions in its stated range. The extra step values in individual comparison lemmas are regression cases, with no corresponding claim of a universal cover.
- `adaptive` applies the corrected last two slopes and independently subdivides all three angular domains for the three displayed steps. See [adjust.py](uw28/right74/right90/adjust.py). The original unadjusted lists are inputs for comparisons and negative controls. The scalar-only mode leaves three loops unchecked.
- `compact` regenerates the three tables, checks the original support inequalities with outward enclosures and verifies 33 rejection tests per table. [direct.py](direct.py) rechecks all pairs of vertices and constraints with exact integers and independently encloses the area.
- `dense` repeats the construction at a fixed refinement factor of 96 for the first step. Both polygon checks use the cyclic order and strict turns. The separate trapezoid calculation also verifies the parent support data used by the table. Its area sum uses a denominator of $2\cdot10^{72}$ and signed floor and ceiling operations.

For both step-255 tables, [supports.py](supports.py) also checks every output row from the geometric inequalities. This second test does not import a generator or read the parent polygon. It includes a two-dimensional contraction test, 17 types of half-planes and 24 rejection tests. Each area threshold is compared to all three upper sums using integers. The generated dense table must have SHA-256 `6c9c489af4c8e6884d4c635d271afd6625f748fa4a476c4d1fe21529a5379f34`.

The reports in [checks.json](checks.json) are represented by canonical JSON digests recorded before the replay. These digests check reproducibility. The tests themselves recompute the inequalities. Input pins include the historical source files used in [local.py](prec28/base/local.py). Keep their original line endings. See [the upstream notice](prec28/base/source/NOTICE.txt) and the repository notices for attribution.
