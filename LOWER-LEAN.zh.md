# 0.838850 下界的 Lean 归约

平面 Lebesgue 凸万有覆盖允许任意平面等距变换，试件的扩展直径至多为一。[原始定义](LebesgueCover/Defs.lean) 用点对距离表示直径条件。下界模块证明它与 Metric.ediam 的表述等价，并在同一个扩展非负实数域中取面积下确界。

本目录给出具体试件、摆放归约和条件下界三项 Lean 结论。

* [LowerEvidence.lean](LowerEvidence.lean) 中的 admissible 证明具体 24 件都满足直径限制。simultaneous_placements 从万有覆盖的定义推出可在同一覆盖体中分别放入这 24 件，无需给定姿态或搜索树。
* [LowerPoses.lean](LowerPoses.lean) 中的 direct_placements 证明可以让所有试件只作旋转和平移，仍保留各试件局部原点的像。[LowerWindow.lean](LowerWindow.lean) 的 normalized_placements 进一步固定坐标系，限制各试件的旋转角。原定义允许反向等距变换，这里没有限制覆盖问题的定义。
* [LowerWindow.lean](LowerWindow.lean) 的 conditional_lower 接受一个明确前提 WindowTrees。只要对归约范围内的摆放完成面积估计和树证明，即可得到
\[
\Lambda \ \ge\ \frac{60445512758990871}{2^{56}}
 \ >\ 0.83885000000381 .
\]
完整计算机辅助证明还使用 [几何论证](Lower850/area/LOWER.zh.md) 和专门的整数证书复算。Lean 结论保留了上述前提。

## 证明范围

[LowerRoots.lean](LowerRoots.lean) 记录 H8C 的 55 行目录。两列试体编号采用全局编号，原局部编号加四。公共八维区间的整数端点以 \(1/8192\) 为单位。前 12 行的前两维覆盖 \([-1/64,65/64]^2\)，后六维覆盖单位立方体。中心四格、四条边带和四个角均包含公共边界。物理坐标 \(t\) 通过 \(x=(100t+7)/14\) 归一化。若平移向量的模不超过 \(1441/20000\)，则两坐标均落入上述范围。physical_cover 对所有满足这些条件的实数姿态成立。

[Lower838850.lean](Lower838850.lean) 包含替换桥的有向面积、裁剪系数、短圆弧的单位球凸包成员、相邻三角形几乎处处不交、各列加权和、符号顶点取小与重复槽对角限制。Cert 覆盖面积叶、大平移叶、向高编号组的链接、分裂和扩充。固定公共姿态后取所有命中组中的最大编号，排除继续向前链接的可能。实际目录和额外两槽的可用性均由 LocalData.lower 推出。

整数面积用同一个 \(2^{56}\) 分母。signed_row_bound 将整数比较 \(N\le\lfloor 2^{55}m/d\rfloor\) 转换为 \(N/2^{56}\le m/(2d)\)，其中 \(d>0\)。严格小数由下式给出。
\[
10^{14}N=83885000000381\cdot 2^{56}+48245311549456384.
\]
完整余数严格介于零与分母之间。

[LowerTrials.lean](LowerTrials.lean) 证明半径 \(1/2\) 圆盘的直径限制。令 \(n=2k+3,\ \delta=\pi/(2n)\)。相邻顶点角差为 \(4\delta\)，任意两顶点的较小角差不超过 \(\pi-2\delta\)，故半径 \(1/(2\cos\delta)\) 的这些顶点两两距离至多一。取包含顶点的全体单位闭圆盘之交仍满足直径限制。编号 1 至 5 对应 \(n=3,5,7,9,11\)。

[LowerDisks.lean](LowerDisks.lean) 和 [LowerRegular.lean](LowerRegular.lean) 进一步说明上述单位球凸包也等于**以顶点为圆心**的单位闭圆盘之交。对交集内任意两点 \(x,y\)，取使 \(|c\cdot(x-y)|\) 最大的圆心 \(c\)，必要时交换两点，使 \(c\cdot(x-y)\le0\)。取与 \(c\) 距离均为一的两个不同圆心 \(p,q\)。令
\[
u=x-y,\quad t=y-c,\quad P=p-c,\quad Q=q-c,\quad
a=-(c+q),\quad b=-(c+p).
\]
由极值性有 \(a\cdot u,b\cdot u\ge0\)。由 \(y\) 在相应圆盘中有 \(t\cdot P,t\cdot Q\ge0\)。共圆和单位弦条件给 \(a\cdot Q=b\cdot P=0\) 以及 \(a\cdot P=b\cdot Q=|p-q|^2/2>0\)。平面上三个向量与另外三个向量的点积矩阵行列式为零，因而 \(t\cdot u\ge0\)。所以 \(|x-y|\le |t+u|=|x-c|\le1\)。正奇数阶时，两个邻点的下标为 \(i+k+1,i+k+2\) 对 \(n\) 取模。直径结论给两种圆盘交相等。

[LowerGrid.lean](LowerGrid.lean) 与 LowerGrid06 至 LowerGrid23 对应不规则试件。令 \(Q=2^{55}\)。原有序整点表先列右半面，再去掉两个端点反序镜像。每个半表只存自然数 \((x,y+Q)\)。两点任意选择镜像时，最大水平差为 \(x+x'\)。令 \(Y=y+Q\)，则所需整数检验化为
\[
 (x+x')^2+Y^2+Y'^2\le Q^2+2YY'.
\]
检查上三角含对角，归纳证明其覆盖恢复列表中的全部点对。各表的 audit 定理用 decide +kernel，局部放宽递归深度和心跳限制。18 份半表共 3730 个点，展开后有 7424 个点，镜像最坏情形共 403922 对。由这些整数检验与单位球凸包引理得到其余 18 件的直径条件。

## 从等距变换到正向摆放

[LowerMirrors.lean](LowerMirrors.lean) 证明 24 个试件都有经过局部原点的镜轴。圆盘和正试件取横轴，顶点编号在镜像下变为 \(-i \bmod n\)。不规则试件取纵轴，逐表计算两个未复制端点的横坐标均为零，因此反射后仍在完整点表中。若一个等距变换把种子集送入自身，用逆变换搬回任意包含种子的单位圆盘，便可证明该变换也把单位球凸包送入自身。

[LowerRigid.lean](LowerRigid.lean) 对任意平面等距变换 \(g\)，先减去 \(g(0)\)，再把单位向量 \(g(1)-g(0)\) 转到正实轴。所得等距变换保点积，固定实坐标，且把 \(i\) 送到 \(i\) 或 \(-i\)。因此存在 \(\theta\) 使 \(g(z)=e^{i\theta}z+g(0)\) 或 \(g(z)=e^{i\theta}\bar z+g(0)\)。后一种情形将试件先沿方向 \(a\) 的已证镜轴反射，就得到旋转角 \(\theta-2a\) 的摆放。

[LowerPoses.lean](LowerPoses.lean) 把这一步用于同一覆盖体中的所有试件。直接摆放条件 Placed 要求对每个编号 \(j\) 和对应试件中的每个点 \(z\) 有
\[
  e^{i\theta_j}z+t_j \in K,\qquad t_j=g_j(0).
\]
这里的点可以在试件边界上。placed_disk 还去掉了圆盘自身的角度参数。to_geometry 从 RotationTrees 推出 [LowerEvidence.lean](LowerEvidence.lean) 的 conditional_C13b 所需的 GeometryAndTrees tests。

## 旋转角和统一坐标系

[LowerTurns.lean](LowerTurns.lean) 的 step_vertex 把正奇数阶试件的每个顶点送到后一个顶点。由镜像和单位球凸包引理，试件在任意整数倍 \(P_n=2\pi/n\) 旋转下保持不变。设 \(R_3,R_5\) 的初始方向依次为 \(a,b\)。因为
\[
  p=2P_5-P_3=2\pi/15,
\]
可取整数 \(m\)，使 \(\delta=b-a+mp\in[-p/2,p/2)\)。令 \(\gamma=a+mP_3\)，则 \(\gamma+\delta=b+2mP_5\)。故 \(R_3,R_5\) 可分别按 \(\gamma,\gamma+\delta\) 放入同一集合。

[LowerMove.lean](LowerMove.lean) 将 \(K\) 沿整体等距变换取原像。该变换先在 \(\delta<0\) 时关于横轴反射，再旋转 \(\gamma\)，最后平移至圆盘中心。因为 \(R_3,R_5\) 都关于横轴对称，原像中两者的角度可分别取零和 \(|\delta|\)。其余试件各自用镜轴消去可能引入的反射，再按周期归约。凸性由仿射原像保持，外测度由线性等距同构的保测性、可测嵌入的原像公式及平移不变性保持。无需预设 \(K\) 可测。

[LowerWindow.lean](LowerWindow.lean) 中的 normalize 还证明所有平移中心的两两距离保持不变。结论中圆盘中心为零，圆盘和 \(R_3\) 的角度均为零，\(R_5\) 的角度在 \([0,\pi/15]\)，其余正试件的角度在 \([0,2\pi/n)\)，不规则试件的角度在 \([0,2\pi)\)。除圆盘中心外，此处没有强加平移上界。to_rotation 以等面积将 WindowTrees 推回 RotationTrees。

## 仍需完成的证明

[WindowTrees](LowerWindow.lean) 要求对任意面积小于 0.8390831 且容纳上述规范摆放的凸集，给出一个满足约束的姿态和 55 个单组证书。具体仍需以下工作。

1. 核实圆盘和正试件的实际内接采样点、各试件的内半径以及连续坐标到求解器归一化坐标的编码。
2. 从原始面积假设推得三角形平移截断和其他各体的平移范围，包括 [大平移论证](Lower850/frame/STRONG66.zh.md) 所需的全角度估计。
3. 对实际有序扇形建立完整的绕数、面积计费、弓形补量、三角误差和取整误差证明。已有的局部引理没有把逐叶字节直接翻译成这些前提。
4. 将 H8C 追踪、投影链接、二分、试件扩展与 361026 行补证转化为 Cert 构造并在内核中验收。19 步计算回放及其两个算术核独立于 Lean。

## 源码和数据的对照

从检出的根目录执行下列命令。需要 Python 3.11 或更高版本，只用标准库。精简目录不含 56 份大数据，因此使用 [5655 字节表头的十六进制副本](lower_header.txt) 和 Windows 历史收据。

~~~sh
python3 -B -I -S -W error -X utf8 -u check_lower.py \
  --package Lower850 \
  --checked Lower850/history/checked-20270101T020802013917Z.json \
  --header-only
~~~

完整 ZIP 可去掉 --header-only，将 --package 指向解压目录，并把 --checked 改为同一目录中的完整收据路径。新版支持 history 下原始 Windows 收据和 Linux 新生成的根目录收据。原始 b 版支持旧根目录收据。请先按[包内说明](Lower850/README.md)完成完整文件校验与数值复算。

[check_lower.py](check_lower.py) 在公开版比较两份 124 行清单，只允许 README、保护器、编译记录及其验收记录四处变化，核实其他 120 项的声明摘要保持一致。它直接重算清单中全部 68 个小文件的哈希，另按原生成公式逐个重建 7424 个有序整点，核对全部 1589632 个无序点对的最大距离与各自半表结果。逐次二分得到 440 个区间，对比 110 个试件槽位并检查闭区间边界和内部。脚本不重算 56 个大文件的哈希。脚本负责把字面数据与外部证书对齐，Lean 内核只证明列出的具体数表及几何归约，不调用此脚本。
