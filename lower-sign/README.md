# Sign-cube certificates

This independent check starts with two explicit integer polynomials selected from the 0.838850 proof. For each polynomial, Lean proves a lower bound for **every** assignment, equality at a specified assignment, the minimum normalized numerator, the exact division remainder and the surplus over the requested threshold.

| Case | Terms | Signs | Assignments covered | Affine leaves | Maximum depth | Minimum numerator | Required numerator | Surplus |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Patch | 209 | 22 | 4,194,304 | 26 | 9 | 60,445,627,354,288,855 | 60,445,512,758,990,871 | 114,595,297,984 |
| Retained | 87 | 14 | 16,384 | 1 | 0 | 60,445,512,796,291,412 | 60,445,512,796,287,150 | 4,262 |

These theorems address two fixed inputs. The geometric reduction to these coefficients, their association with the original tree leaves, the choice of extremal leaves and the verification of other leaves require independent evidence. The theorems allow tied minimizers. The coverage counts in the table are obtained by reading back the finite split tree. The Lean result is quantified directly over all functions assigning signs to singleton masks.

## Run

Use Lean 4.33.1, the corresponding `leanchecker`, and Python 3.11 or newer. From this directory, choose a fresh build directory.

~~~sh
ulimit -s 131072
python3 -B -I -S -W error -X utf8 -u emit_sign.py _sign
python3 -B -I -S -W error -X utf8 -u test_sign.py _sign
~~~

The first command generates 11 modules, compiles sequentially, checks 13 axiom reports, and replays each generated module in the kernel. Add `--emit-only` for source generation without any Lean build or replay. The main build command on Windows requires the project research guard.

The second command parses the Lean literals and traverses the generated partition independently of the price proposer. It checks both signs at every fork, termwise residuals in the original coordinates, the minimum witnesses, the normalizations and 28 negative controls. The Lean module `SignControls` separately exercises a two-variable polynomial and six rejected claims.

## Data boundary

`two_cases.json` contains the two sparse lists exactly as recorded and the associated integer fields used by this proof. Its SHA-256 is `d7d570d07d2e6f553a8029466702cd9a2d043d2b19c9dd25ce8dd3e7a272b9f7`. The input report has SHA-256 `dee378cb7a9d2297666219257c9c29e420ab215560c868ba754dc9e96969de88`. With the [included report](../LowerReview/sign33a.log), use `python3 -B -I -S -W error -X utf8 extract_sign.py ../LowerReview/sign33a.log --check` to check byte-for-byte extraction. Without `--check` the extractor creates a new file and refuses to overwrite an existing one.

## Proof

An integer pair $(m,c)$ denotes $c$ times the product of the signs indexed by the set bits of $m$. All masks here have at most two bits. `decode` isolates the least bit and the remainder as two singleton labels. Zero is a dummy label fixed to $+1$. At mask $a$, the sign at label $i$ is negative exactly when $a$ and $i$ share a bit. The attaining masks are $267187232$ and $382000$.

At a fork Lean verifies both restrictions. Substitution multiplies the coefficient by the known sign and replaces the affected label by zero. This works in the original sign coordinates. No orientation or variable reordering proposed by the generator is trusted.

For prices $p,q$ attached to the term $cxy$, Lean computes the smallest value of $cxy-px-qy$ over the four sign pairs with dummy labels clamped. Calling this value $t$, one has

$$cxy\ge t+px+qy.$$

Adding the bounds gives $C+\sum_i L_i x_i$. `combined_linear` proves that updates to a single label gather the correct coefficients. Consequently $C-\sum_i |L_i|$ is a certified lower bound. Python searches for prices in a convenient sign orientation, then sends original-coordinate prices only. The original report used a transform at one depth-eight leaf. One more binary split replaces that transform by two affine comparisons here.

Set $Q=2^{55}$ and $F=200 Q\,2^{256}$. The normalized integer is $\lfloor P(x)Q/(w F^2)\rfloor$ with the respective total weights $w=2147483648$ and $29149543$. The generated `SignMinima` module exports patch and retained results in the `SignCube` namespace. See `patch_exact`, `patch_quotient`, `patch_required`, `patch_remainder`, and their `retained_` counterparts. The minima are constants printed by the final module. No theorem takes a reported minimum as an unverified assumption.
