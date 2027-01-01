# Lebesgue 凸万有覆盖的两份有理证书

对直径至多一的任意平面集合，允许平移、旋转和反射。两份见证均为闭半平面之交，给出面积下确界 $\Lambda$ 的严格上界。

| 文件 | 有效边 | 严格上界 |
|---|---:|---:|
| [紧凑表](Upper255/terra213/joined213.json) | 700 | 0.844074631941762 |
| [致密表](Upper255/terra213/dense213.json) | 30,718 | 0.844074629063381 |

[合并证明](Upper255/terra213/MERGE213.zh.md) 说明怎样衔接[原放置证明](Upper255/PROOF.zh.md)、[右弧加强](Upper255/terra213/RIGHT213.zh.md)及 [G 段与接缝加强](Upper255/contact214/CONTACT214.zh.md)。全部新支撑均在同一摆姿下成立。每行的前三个整数 $A,B,C$ 表示 $AX+BY\le C$。几何论证由正文给出，程序复核所列数值不等式及有理证书，尚无 Lean 内核对这两张新表的完整形式化证明。

## 本地重放

用 Python 3.11 或以上版本，仅需标准库。在本目录执行第一条命令即可检查文件散列、两份增量证书、实支撑的有理外放及三种面积计算。第二条命令还从父表重建两张新表，第三条命令先重算原包的五组检查，耗时较长。三条命令任选其一。

    python -B -I -S -W error -X utf8 -u replay213.py
    python -B -I -S -W error -X utf8 -u replay213.py --rebuild
    python -B -I -S -W error -X utf8 -u replay213.py --parents --rebuild

全部所选步骤通过时末行包含 REPLAY PASS。默认入口依赖原证明及父检查，输出中 parents_recomputed 表明是否重跑原包。紧凑表另验全部 490,000 次顶点和支撑行的关系，致密表用法向单周和有向边检查。重建时在内存中比较行表，不改写证书。

本目录的 MANIFEST.sha256 包含全部交付文件，清单自身除外。[原包说明](Upper255/README.md)和[原校验清单](Upper255/MANIFEST.sha256)按原始字节保留，原包中的旧面积数值只适用于相应旧表。原表 dense186.json 的生成结果已随包附上。
