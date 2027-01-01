# Reproducing the bounds archive

[Results and theorem statements](README.md) · [Release](https://github.com/phainon-commits/lebesgue-universal-cover-499/releases/tag/bounds-2027-01-01) · [Lean source graph](tools/check_modules.py) · [Full lower verifier](Lower850/replay.py)

## Which conclusions depend on what?

The constant in [Defs](LebesgueCover/Defs.lean) uses pairwise distances. [Bounds.same_constant](Bounds.lean) identifies it with the infimum defined using extended metric diameter. The statement includes nonclosed sets and the empty set. No extremizing cover is assumed to exist.

| Result | What the formal proof establishes | Remaining work for the universal bound |
|---|---|---|
| Lower test sets | [LowerEvidence](LowerEvidence.lean) proves admissibility, so every cover contains all 24 tests in possibly different positions. [LowerPoses](LowerPoses.lean) removes reflections for these specific tests. [LowerWindow](LowerWindow.lean) restricts the angle ranges while preserving outer area. | Derive the geometric exclusions and instantiate the certified subdivision on the full input. |
| Lower certificate | [LowerRoots](LowerRoots.lean) proves coverage by the first 12 of the 55 root boxes. [Lower838850](Lower838850.lean) proves local area lemmas, tree induction, linking and the final infimum argument. [SignMinima](generated/sign/SignMinima.lean) treats two complete explicit polynomials. | The geometric origin of the polynomial coefficients and the full set of terminal inequalities are external. No Lean parser accepts the 955 MB ZIP as a proof. |
| Upper area | [UpperCertificate218](UpperCertificate218.lean) proves convexity and Lebesgue volume bounds for both half-plane intersections. | A small area alone gives no covering property. |
| Upper placement | [UpperFixed218](UpperFixed218.lean) uses the two concrete long rows. [UpperG218](UpperG218.lean) handles the 21 retained G rows and proves the last row redundant. | Establish the common placement and the remaining outward comparisons for every constant-width body. |

The joint theorem [Bounds.conditional_bounds](Bounds.lean) exposes `RotationTrees`, `Placement` and `Remaining`. The first follows from `WindowTrees` via [LowerWindow.to_rotation](LowerWindow.lean). A second theorem, `Bounds.of_tests_and_supports`, has two geometric hypotheses. One bounds the area of every convex set containing the 24 tests. The other places each compact convex body of constant width one in the dense table with a single isometry. In particular, the Lean structure `LocalData` takes a feasibility predicate and certified trees as data. Constructing them from the physical poses and bytes is still a proof obligation.

### Lower certificate

The H8C contains 8,474,527 area leaves. Among the 462,645 original leaves requiring further attention, 101,619 are settled by links and 361,026 by explicit patch records. The last eight groups contributed 87,281 records. The 55 streams include 24 empty files. [Per-group counts](Lower850/totals194.json) and the [ten-stage audit](LowerReview/h9report33a.log) must agree, including zero-row groups.

The common lower numerator is $N=60445512758990871$ and $D=2^{56}$. The strict decimal follows from $10^6 N-838850 D=275021886400>0$ and from the exact comparison at 14 decimal places. The [two polynomial checks](lower-sign/README.md) cover 4,194,304 and 16,384 sign assignments. Their local surpluses leave the global numerator unchanged.

### Upper certificate

| Rows | Exact input | Strict upper bound on volume |
|---:|---|---:|
| 746 | [joined218.json](Upper218/Upper255/terra213/joined218.json) | 0.84407416471579134975 |
| 30,764 | [dense218.json](Upper218/Upper255/terra213/dense218.json) | 0.84407416185983639547 |

The containment argument [chooses a maximizing row](UpperSubset.lean), puts the point into its triangle, then uses [finite subadditivity](UpperFan.lean). It does not require disjoint triangles. The integer checks bound their rational sum on a grid of denominator $10^{36}$. The [independent enclosure](UpperReview/README.md) bounds the area of this witness on both sides. Only its upper endpoint can serve as an upper estimate for the covering constant.

[Reference499](Reference499/PROOF.md) is a reading copy of the historical geometric argument cited in [the parent proof](Upper218/Upper255/PROOF.zh.md). The latter's sealed directory omits five ancillary links. The copy includes the figure, the verification, Bernstein and area records and the polygon appendix. Its proof text is compared byte for byte in CI. The old numerical parameters are separate from the two new tables.

## Run the checks

Use a clean checkout of the release tag on x86-64 Linux. The GitHub jobs use the standard Ubuntu 24.04 runner with read-only repository access. The two workflow files are [the component checks](.github/workflows/archive.yml) and [the baseline plus fresh full replay](.github/workflows/verify.yml). They fetch the exact commit and use no private proof inputs or prebuilt project objects.

### Full lower replay

The complete ZIP has **955,339,450 bytes** and 143 members. Use Python 3.11 or newer and Clang on PATH. Keep the checkout clean, with at least 24 GiB free for the asset, expansion and temporary files. Run these commands from the repository root in Bash.

~~~sh
set -euo pipefail
work=$(mktemp -d)
asset="$work/lebesgue-lower-0838850.zip"
curl -fLsS --retry 4 -o "$asset" \
  https://github.com/phainon-commits/lebesgue-universal-cover-499/releases/download/bounds-2027-01-01/lebesgue-lower-0838850.zip
printf '%s  %s\n' 4f71faa3c640eafa175a6cf0f21239d9da76b8f8524fb5fdc5bab9c4459ab727 "$asset" | sha256sum -c -
python3 -B -I -S -W error -X utf8 -u tools/unpack_lower.py "$asset" "$work/lower"
python3 -B -I -S -W error -X utf8 -u "$work/lower/run_linux.py"
python3 -B -I -S -W error -X utf8 -u check_lower.py --package "$work/lower" \
  --checked "$work/lower"/checked-*.json
~~~

Expect `LOWER ZIP PASS`, `LOWER PASS` and one fresh receipt. The launcher compiles four libraries with integer traps, performs 19 stages without a cache, reconciles the two numerators, checks 28 accounting mutations and identifies the receipt by SHA-256. The final command compares its results and the H8C directory with the Lean trial data. Details of the original Windows edition and all changed inputs are in [Lower850](Lower850/README.md). All 56 large data files retain their original digests.

### Checks requiring no large attachment

The first command reconciles the two upper enclosures, the group audits, the lower release manifests and the exact width. The next two verify the lower directory extract and the signed quadratic records. The last two regenerate the upper witnesses and perform the independent numerical checks.

~~~sh
python3 -B -I -S -W error -X utf8 -u tools/check_archive.py
python3 -B -I -S -W error -X utf8 -u check_lower.py --package Lower850 \
  --checked Lower850/history/checked-20270101T020802013917Z.json --header-only
python3 -B -I -S -W error -X utf8 -u LowerReview/checkCritical33.py
python3 -B -I -S -W error -X utf8 -u Upper218/review33.py --parents --rebuild
python3 -B -I -S -W error -X utf8 -u UpperReview/checkCompanion33.py --replay
~~~

### Lean 4.33.1

Use the version in [lean-toolchain](lean-toolchain), with the corresponding `lake`, `lean` and `leanchecker` on PATH. The pinned Linux distribution digest and all runner steps are in the workflow files. In a new Bash shell, set the stack and run

~~~sh
set -euo pipefail
ulimit -s 131072
export LEAN_NUM_THREADS=2
export CERTS=$(mktemp -d)
python3 -B -I -S -X utf8 tools/check_modules.py cache
lake build +LebesgueCover.ConstantWidth:olean
python3 -B -I -S -W error -X utf8 -u upper-area/smoke_area.py "$CERTS/square"
python3 -B -I -S -W error -X utf8 -u upper-area/emit_area.py Upper218/Upper255/terra213 "$CERTS/area"
python3 -B -I -S -W error -X utf8 -u upper-area/test_area.py Upper218/Upper255/terra213 "$CERTS/area"
python3 -B -I -S -W error -X utf8 -u check_upper_g.py Upper218/Upper255 "$CERTS/area"
python3 -B -I -S -W error -X utf8 -u lower-sign/extract_sign.py LowerReview/sign33a.log --check
python3 -B -I -S -W error -X utf8 -u lower-sign/emit_sign.py "$CERTS/sign"
python3 -B -I -S -W error -X utf8 -u lower-sign/test_sign.py "$CERTS/sign"
for part in area sign
do
  cmp "generated/$part/sources.sha256" "$CERTS/$part/sources.sha256"
  (cd "$CERTS/$part" && sha256sum --strict -c sources.sha256)
done
lake env bash -euo pipefail -c 'export LEAN_PATH="$CERTS/area:$LEAN_PATH"; python3 -B -I -S -X utf8 -u tools/check_modules.py check'
~~~

Expected reports include `KERNEL REPLAY PASS`, `SIGN KERNEL PASS` and `ARCHIVE LEAN PASS`. There are 36 [area modules](generated/area/sources.sha256), 11 [polynomial modules](generated/sign/sources.sha256) and 43 further modules including [Bounds.lean](Bounds.lean). These counts do not include the earlier project. A plain `lake build` covers the earlier targets only. CI compares generated data with the frozen sources, checks selected transitive axiom reports against `propext`, `Classical.choice` and `Quot.sound`, and uses Lean's kernel to replay the local modules. This uses the pinned mathlib environment. The JSON-to-Lean translations and independent numerical programs are external checks.

For the 499-gon, 4,854-plane proof and contact lemma, see [the baseline instructions](BASE499.md) and [the extension](EXTENSION.md).
