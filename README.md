# Lebesgue 凸万有覆盖的上下界

**2027-01-01 研究存档**　[完整下界证书 · 955 MB](https://github.com/phainon-commits/lebesgue-universal-cover-499/releases/download/bounds-2027-01-01/lebesgue-lower-0838850.zip)　[Release 与校验值](https://github.com/phainon-commits/lebesgue-universal-cover-499/releases/tag/bounds-2027-01-01)　[复算指南](ARCHIVE.md)　[Lean 联合定理](Bounds.lean)

设平面凸集 $K$ 能容纳每个直径至多为 1 的平面集合的一个全等副本。允许平移、旋转和反射。取所有这类 $K$ 的 Lebesgue 面积下确界 $\Lambda$。本档给出的计算机辅助夹界为

$$
\boxed{0.83885000000381
< \frac{60445512758990871}{2^{56}}
\le \Lambda
< 0.84407416185983639547.}
$$

以中间的有理数为下端点，区间宽度严格小于 $0.00522416185602$。

**形式化范围**　Lean 已证明多边形的凸性与面积上限、24 件试件的直径限制、部分摆放与计算归约。两条新界的联合定理仍有明确前提。下界的全树面积论证和上界的共同摆姿等步骤依赖文稿与外部验证器。

| 复核对象 | 数学论证与数据 | Lean 入口 |
|---|---|---|
| 55 组下界 | [证明与数据](Lower850/说明.zh.md) · [分组和两处独立检查](LowerReview/README.md) | [试件](LowerEvidence.lean) · [位姿](LowerWindow.lean) · [归约说明](LOWER-LEAN.zh.md) |
| 两个符号多项式 | [整数系数来源](LowerReview/METHOD.zh.md) · [分割方法](lower-sign/README.md) | [通用引理](lower-sign/SignCore.lean) · [具体极小值](generated/sign/SignMinima.lean) |
| 746 与 30,764 个半平面 | [支撑与摆姿](Upper218/README.md) · [独立复核](UpperReview/README.md) | [表上算术](generated/area/UpperArea.lean) · [实际面积](UpperCertificate218.lean) · [加强方向](UpperG218.lean) |
| 同一定义下的夹界 | [验收范围和命令](ARCHIVE.md) | [Bounds.conditional_bounds 与 Bounds.of_tests_and_supports](Bounds.lean) |

## Proof status

This is a computer-assisted result. The new Lean theorems about the universal covering constant are **conditional**. The two polygon volume bounds and admissibility of all 24 test bodies are unconditional. In the lower argument different bodies may be placed independently in a single convex set. In the upper argument each body must have a **single placement** satisfying every supporting half-plane.

The [reproduction guide](ARCHIVE.md) identifies the remaining hypotheses, source digests and verification commands. Download the separate release asset for a fresh lower replay. GitHub's automatic source archives omit the large certificate streams.

## Earlier unconditional Lean results

The [499-gon project](BASE499.md) proves $\Lambda<0.84408099$ from the original definition. The [4,854-plane extension](EXTENSION.md) gives the stronger unconditional bound $\Lambda<0.844080985481988250776728067498377050139070577582$. These proofs use earlier witnesses.

[Project notices](NOTICE) · [Third-party sources](THIRD_PARTY_NOTICES.md) · [Upstream geometry](Reference499/NOTICE.txt) · [Blanco Gómez](Lower850/lower/LICENSE-Blanco-Gomez.txt) · [Correia](Lower850/lower/LICENSE-Correia.txt)
