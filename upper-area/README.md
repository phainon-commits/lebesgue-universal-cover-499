# Upper-area verifier

The two lists of integer half-planes in `joined218.json` and `dense218.json` are the inputs. This stage works with Lean 4.33.1 and the Python standard library. The area check uses only Lean's bundled library. The separate geometric bridge uses Mathlib.

## Reproducible run

From the root of the archive, with Lean 4.33.1 and its matching `leanchecker` on the path, choose a new directory for the generated sources and objects.

```sh
python -B -I -S -W error -X utf8 -u upper-area/emit_area.py Upper218/Upper255/terra213 _area
python -B -I -S -W error -X utf8 -u upper-area/test_area.py Upper218/Upper255/terra213 _area
```

The first command generates modules, compiles them sequentially with `lean -j1 -s65536`, checks the reported axioms and replays every module with Lean's kernel checker. The second command checks the full translation order, recomputes every term separately with Cartesian rational coordinates and exercises rejection cases. It can also be run after `--emit-only`, which skips compilation and kernel checking. The smaller `--compact` run includes only the 746-row list and is unsuitable for the full two-list translation test.

For a two-block square with no input data, run

```sh
python -B -I -S -W error -X utf8 -u upper-area/smoke_area.py _smoke
```

Use one new output directory per command that builds sources. The command invoking the main build on Windows must run under the project's research guard.

## Statements

| Rows | Theorem in `UpperArea` | Strict upper bound on the signed rational fan sum |
|---:|:---|---:|
| 746 | `UpperArea.compact_certificate` | 84407416471579134975 / 10²⁰ |
| 30,764 | `UpperArea.dense_certificate` | 84407416185983639547 / 10²⁰ |

For each list the theorem proves the length, the predicate `Ordered` and the strict comparison. No numeric premise occurs in these theorems. The full source set has 36 modules, including 31 data modules for the dense case. The generator writes `sources.sha256` in compilation order. The two input SHA-256 values are pinned in `emit_area.py`. Python transfers the JSON integer triples and their order to Lean. The labels and interpolation parameters are outside this arithmetic check.

A line is $a x+b y\le c$. Each cyclic pair gives its homogeneous intersection $u=(X,Y,Z)$ by Cramer's rule. The next line gives a second such intersection $v$. For the common line and the two intersections, the kernel checks $c,Z_u,Z_v>0$, a positive wedge $N=X_uY_v-Y_uX_v$ and the exact strict inequality

$$
  N 10^{36} < k (2 Z_u Z_v).
$$

Here $k=\lfloor N 10^{36}/(2Z_uZ_v)\rfloor+1$. The accepted block statements evaluate this check and the complete subtotal by reduction on the actual integer list. The concatenation lemma links the outgoing pair of each block to the incoming pair of the next. The final statement requires the initial and final windows to agree, accounts for both triples straddling the seam and requires exactly one upward crossing by the sequence of normal vectors. The proof adds the inequalities in $\mathbb Q$ without having to evaluate the rational sum to one huge common denominator.

The square controls include a reversed list, parallel lines, a zero center offset, two turns, a wrong subtotal and an unattainable bound. The separate Python tests exercise 18 rejection cases. File identity, translation and the report parser can be audited separately from the kernel proof. The signed fan sum becomes an upper bound on the Lebesgue measure of the actual intersection via the separate geometric modules. Universal placement of arbitrary diameter-one sets requires its own geometric argument.

## Connection to the geometric theorems

The generated directory is a Lean search-path root. The proof stage should use the same Lean toolchain and prepend the absolute path of that directory to `LEAN_PATH` inside the Mathlib project's `lake env`. On Linux one can use

```sh
lake env bash -euc 'export LEAN_PATH="$PWD/_area:$LEAN_PATH"; lean -j1 -s65536 -o .lake/build/lib/lean/UpperCertificate218.olean UpperCertificate218.lean'
```

This last command presupposes that the archive's Mathlib modules through `UpperBound218` have already been built. Their order is `UpperPlacement`, `UpperAreaBridge`, `UpperFan`, `UpperSubset`, `UpperBound218`. Use the generated objects for `UpperAreaCore` and `UpperAreaProof` throughout. The data and the integer-arithmetic proofs all enter `UpperCertificate218` through `import UpperArea`.

The containment lemma in `UpperSubset` uses a maximum over the finite rows. For any point $z$ in the intersection choose $j$ maximizing $n_j\cdot z/c_j$. If $u,v$ are the adjacent intersection points at that row, the two neighboring comparisons imply $\det(u,z)\ge 0$ and $\det(z,v)\ge 0$. The row inequality gives $z=\alpha u+\beta v$ with $\alpha,\beta\ge0$ and $\alpha+\beta\le1$. Thus the polygon lies in the union of the origin-based fan triangles. Finite subadditivity suffices even if triangles overlap.

The standalone volume statements are `UpperPlacement.compact_volume` and `UpperPlacement.dense_volume`. The corresponding statements about the universal covering constant retain explicit placement hypotheses. The driver for the integer calculation alone does not compile these geometric theorems.
