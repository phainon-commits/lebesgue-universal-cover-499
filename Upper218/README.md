# 平面凸万有覆盖的两份有理证书

下列两个有理凸多边形各自都能覆盖任意直径至多一的平面集合，允许平移、旋转和反射。由致密表的严格面积上界得到 $\Lambda<0.844074161859837$。

| 表 | 生效的边 | 面积严格小于 | 验证记录 |
|---|---:|---:|---|
| [紧凑表](Upper255/terra213/joined218.json) | 746 | 0.844074164715792 | [逐项数据](Upper255/terra213/audit218.json) |
| [致密表](Upper255/terra213/dense218.json) | 30,764 | 0.844074161859837 | [逐项数据](Upper255/terra213/auditDense218.json) |

先读[原题与摆姿](Upper255/PROOF.zh.md)、[右弧证明](Upper255/terra213/RIGHT213.zh.md)、[高段和接缝](Upper255/contact214/CONTACT214.zh.md)和[27 节点改进](Upper255/terra213/RIGHT216.zh.md)。本级增量为[长段新行](Upper255/terra213/ENDPOINT217.zh.md)、[高段的 22 个方向](Upper255/contact214/WIDE218.zh.md)和[合并证明](Upper255/terra213/JOINT218.zh.md)。全部上部支撑共用同一摆姿。每行的三个整数 $A,B,C$ 代表闭半平面 $Ax+By\le C$。几何归约见正文。程序复核指定的有理不等式、外舍入、最终多边形及面积。本级构造尚未完整形式化为 Lean 证明。

## 本地复算

在此目录使用 Python 3.11 或更新版本，仅需标准库。以下命令任选一条。第一条从文件读表，第二条还依据父输入重建两张表，第三条先重跑父版五组核验，耗时较长。

    python -B -I -S -W error -X utf8 -u review33.py
    python -B -I -S -W error -X utf8 -u review33.py --rebuild
    python -B -I -S -W error -X utf8 -u review33.py --parents --rebuild

复算入口先验文件清单和原始来源。它还以独立的角度算法重验 22 个方向的 88 项价格、51 处正部和 19 个反例，并将各方向的四个下界与两份最终证书逐项对照。两个算法使用共同的几何引理。随后检查 1,210 个角度树结点、27 个节点的价格与交接条件、每张表的 9 个右弧标量拒绝用例和 34 个表级变异。紧凑表另做 556,516 次顶点与半平面的成对检查。两张表都用法向次序、绕数、有向边和三次有理面积计算。致密表不作平方次枚举。通过时末行包含 CERTIFICATES PASS 和两张表的边数。输出中的 parents_recomputed 标记是否重算原五组检查。

[总记录](proof33.json)给出两张表的实际哈希、向外面积区间和第三次积分上下界。[上一级说明](README213.md)和[更早的父版说明](Upper255/README.md)只适用于各自的旧表。文件清单 MANIFEST.sha256 按字节覆盖交付目录，清单自身除外。原有 143 文件的清单按原字节保留为 PARENT213.sha256，其中 README.md 在此目录改名为 README213.md。上游历史来源 PROOF.md 内有外部资料链接和五个未随原包分发的图文、报告链接，不属于本地复算输入。本次新增的本地链接均已核验。
