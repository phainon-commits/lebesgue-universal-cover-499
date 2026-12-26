# Lebesgue 凸万有覆盖的 499 边有理见证

对所有直径至多为 1 的平面点集，证明了

$$
\Lambda < 0.84408099.
$$

[Solution.lean](Solution.lean) 的两个主定理均无前提。`Solution.lebesgue_499` 用扩展直径和非负扩展实数的下确界，`Solution.lebesgue_499_pairwise` 用任意两点距离和有限非负实面积的下确界。平面为 `ℂ`，测度为 `MeasureTheory.volume`。等距双射允许旋转、平移和反射。定理对任意点集有效，包含空集和非闭集。

[证明导读](PROOF.zh.md) 从原始量词讲到三次选角、逐边证书和精确面积。[原始数据](data/polygon.json) 保留原字节，SHA-256 为 `022a058a19bdd8add01a1e5d143788d7f1ab93de4ab5f45cf5969d4289b871d0`。其中 `certificate.claimed_upper_bound` 的 `0.844080985437353` 属于此前曲边区域的估计。这个数字不参与这里的多边形面积或万有性证明。

## 从哪里读

| 需要核查的结论 | 源文件及定理 |
| --- | --- |
| 原始定义、面积取下确界 | [Defs](LebesgueCover/Defs.lean) 的 `HasUnitDiameter`、`Covers`、`lebesgueUniversalCoverConst` |
| 完全展开的量词与严格上界 | [UpperBound](LebesgueCover/UpperBound.lean) 的 `polygon499_raw`、`lebesgue_499_from_definition` |
| 直径与实数等价表述 | [Original](LebesgueCover/Original.lean) 的 `hasUnitDiameter_iff_ediam_le`、`ofReal_real_inf_eq` |
| 任意测试集的等距摆放 | [ThreeAngles](LebesgueCover/ThreeAngles.lean) 的 `universal_cover_499` |
| 两类越界及三次选角的连接 | [Classification](LebesgueCover/Classification.lean) 的 `classify_failure` 和 [ThreeAngles](LebesgueCover/ThreeAngles.lean) 的 `place_balanced` |
| 440 条外侧边和 59 条上方边 | [EdgeData](LebesgueCover/EdgeData.lean) 的 `split499`、`outer_ok`、`single_ok`、`joint_ok` |
| 联合证书的实数正确性 | [JointTop](LebesgueCover/JointTop.lean) 的 `joint_le`、`joint_in`、`Trimmed.joint` |
| 顶点生成全部边、严格面积上界 | [Poly499](LebesgueCover/Poly499.lean) 的 `planes499_from_vertices`、`volume_499_lt` |
| 正反测试与公理清单 | [Checks499](LebesgueCover/Checks499.lean) 和 [Audit](LebesgueCover/Audit.lean) |

除 `Solution` 中的两个定理外，公开定义主要位于 `C13b` 与 `C13b.ZG`。上界可单独从 `LebesgueCover.UpperBound` 导入。逐边半平面和精确有理运算给出面积的严格上界。

## 复现

Lean 及 mathlib 均为 `v4.33.1`。mathlib 的 Git 提交为 `0df444a360eaa60ab8c11dca51a86af692955474`。Lean 不调用 Python 或外部数值求解器。所有决定结论的有限证书都通过 Lean 归约或定理推导。

在有相应工具链和标准 Lake 依赖环境的独立机器上，从包根目录执行下列命令。获取依赖和缓存需要网络。

```sh
python3 -I -S -B tools/verify.py --cache
lake build
lake env python3 -I -S -B tools/verify.py --audit
lake env python3 -I -S -B tools/verify.py --replay
```

[手动验证工作流](.github/workflows/verify.yml) 使用 Ubuntu 24.04 和固定 SHA-256 的 Lean 发行包。`--cache` 获取锁定的依赖和所需的 mathlib 缓存。`--audit` 重新检查审计入口，核对每条公理清单只涉及 `propext`、`Classical.choice`、`Quot.sound`。`--replay` 用 Lean 官方的 `leanchecker` 在各模块的导入环境中逐一重放本项目的声明。此步骤使用同一 Lean 内核，依赖预编译的 mathlib。

### 独立核对原始数据

以下三项都是只读复算。Python 3.11 或更高版本只需标准库。

```sh
python -I -S -B tools/generate_polygon.py
python -I -S -B tools/generate_joint.py
python -I -S -B tools/replay_supports.py
```

第一项从 JSON 重建 `Poly499.lean` 并比较全文，逐一检查顶点与边的关系、交点及面积。第二项重算联合证书候选并比较 `EdgeData.lean` 全文，系数搜索使用十进制高精度近似。第三项直接读证书，另行用整数上下界、整数平方根和有向舍入检查全部支撑判据。生成器的 `--write` 选项只用于主动再生成对应源码。

## 工作来源

使用了 [G. Du 的 C₁₃b Lean 项目，固定提交 a2aa324](https://github.com/math-optimization-problems/c13b-lebesgue-universal-cover-constant/tree/a2aa324bf986d3b2ca55a89d92ffbc58abf7dcf4/upper-bound-lean)，保留了其 `Defs` 和 `ConstantWidth`，适配了选角、区间、面积和部分摆放论证。过往 Moser 蠕虫面积基础及 Gu 的选角方法见 [NOTICE](NOTICE) 和 [第三方说明](THIRD_PARTY_NOTICES.md)。本包代码按随附 [Apache-2.0 许可](LICENSE) 分发。

构造沿用 [Gibbs 的斜切框架](https://arxiv.org/abs/1810.10089)、[Gu 的几何论证](https://github.com/fireflySentinel-experiments/optimization-constants-llm-experiment/blob/c9a9682a9bdf9cbc73a839953d35ef35eee84a81/lebesgue-universal-cover/PROOF.md) 和 [Tiruviluamala 的支撑对偶思路](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_13b_v2)。本次在给定 499 边形上直接证明逐边包含，并补齐改变下弦之后的多朝向论证。文献和旧数值结论均不作为 Lean 假设。
