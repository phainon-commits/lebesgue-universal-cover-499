# Lebesgue convex universal covers

This branch records the computer-assisted bounds

$$0.83885000000381 < 60445512758990871/2^{56} \leq \Lambda < 0.84407416185983639547.$$

The [lower proof](Lower850/说明.zh.md) and [upper proof](UpperReview/README.md) use external arithmetic.
The new Lean modules verify components and explicit conditional statements.
The [earlier Lean proofs](README.md) are separate, unconditional results.

- [Lower certificate sources](Lower850/README.md) and [two sign-polynomial checks](LowerReview/README.md).
- [Lower Lean guide](LOWER-LEAN.zh.md) and [remaining assumptions](Lower838850.lean).
- [Upper tables](Upper218/README.md) and [support transfer checks](UpperPlacement.lean).
- [Lean area construction](upper-area/README.md) and [real area of the two polygons](UpperCertificate218.lean).

The tagged release and final workflow logs identify the checked revision.
