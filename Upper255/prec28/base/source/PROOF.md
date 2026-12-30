# 用三个平衡角改进 Lebesgue 凸万有覆盖的面积上界

**研究稿 · 2026 年 12 月 25 日**

设 $\Lambda$ 是能容纳每个直径至多为 $1$ 的平面集合的全等副本的凸集面积下确界。允许平移、旋转和反射。

**候选定理。** 下述紧凸集 $\Omega$ 是万有覆盖，并满足

$$
\boxed{\Lambda\le|\Omega|<\frac{844080985437353}{10^{15}}=0.844080985437353.}
$$

这是计算机辅助证明稿。程序以有理区间检查固定不等式、全段曲率和面积。对任意集合的量词由本文的几何证明处理。尚未经过外部审稿或 Lean 形式化。

## 构造的来由

[Gu 的构造](https://github.com/fireflySentinel-experiments/optimization-constants-llm-experiment/blob/c9a9682a9bdf9cbc73a839953d35ef35eee84a81/lebesgue-universal-cover/PROOF.md) 给出一种选角方法和一条配对的上边界。[Tiruviluamala 的第二版证书](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_13b_v2) 用六边形的一条支撑线加强了上弦估计。本文沿用这两部分，重新确定参数，并改变左下角的构造。斜切与圆弧的历史背景见 [Gibbs](https://arxiv.org/abs/1810.10089)。

关键改变只有一个标量。以 $e$ 表示六边形左下顶角方向，将原来满足 $e\cdot U_e=1/2$ 的下弦端点沿单位圆弧移到 $e\cdot U_e=1/2-0.000279759$。这样可再削去一块面积，但现在仅靠这一方向的投影，无法排除一个物体及其镜像同时穿过下弦的情形。原先依赖 $e$ 方向支撑偏差严格为正的反射论证在此失效。

解决办法是继续转动物体。第一次失败产生两个共享距离限制的越界点，它们强迫第二个平衡角出现。若此时又有一对特定的镜像失败，它们再强迫一个中间角出现。从两边对这个角度的同一对接触点估计，就排除了所有剩余的失败方式。新论证集中在第 5 至 8 节。

![候选凸覆盖与下弦切除量](cut.png)

*图 1。左图按等比例绘出边界。右图固定其余参数，只比较下弦端点移动前后的水平截面，两个坐标轴采用不同倍率。图形用于定位，证明使用下文的精确公式。*

## 1　等宽化、平衡角与坐标

### 1.1　只须处理等宽体

用 $J(x,y)=(-y,x)$ 表示逆时针直角旋转，$\det(x,y)=Jx\cdot y$，$R_\theta$ 表示逆时针旋转 $\theta$。记 $h_K(m)=\max_{x\in K}m\cdot x$。有时以角度代表单位法向。

给定非空集合，取一个包含它的、在直径至多 $1$ 条件下按包含关系极大的集合 $K$。存在性由佐恩引理得到，因为链的并仍符合直径约束。极大性说明 $K$ 等于所有以自身点为圆心、半径为 $1$ 的闭圆盘之交，故为紧凸集。

固定单位法向 $m$，取支撑点 $x$，记 $E=\{x-y:y\in K,\ |x-y|=1\}$。若 $E$ 空，紧性允许 $x$ 沿 $m$ 向外移动一小段，矛盾。$E$ 中任意两个向量的内积至少为 $1/2$，故其凸包与原点距离为正，生成的凸锥闭。该锥含 $m$。否则可取分离向量 $z$，使 $z\cdot m>0$ 且对 $E$ 各点 $e'$ 有 $z\cdot e'\le0$。从 $z$ 减去某个 $e_*\in E$ 的足够小正倍数，保留第一项的正号，并让第二项一致严格为负。于是对 $|x-y|$ 足够接近 $1$ 的点，$|x+tz-y|^2$ 在小正 $t$ 下一致减小。余下的点有统一余量。这又使支撑点可以向外移动。

写 $m=\sum \lambda_i e_i$，其中 $\lambda_i\ge0,\ e_i\in E$，自然有 $\sum\lambda_i\ge1$。取 $p'\in K$，由 $|x-e_i-p'|\le1$ 得 $2(x-p')\cdot e_i\ge|x-p'|^2$。加权求和知 $|x-m-p'|\le1$，所以 $x-m\in K$。这证明 $h_K(m)+h_K(-m)=1$。相反方向的任意一对支撑点差向量的长度至多为 $1$，投影已为 $1$，故差向量必为 $m$。支撑点唯一。空集不需处理。

### 1.2　第一次选角

记

$$
\ell=\pi/3,\quad r=\sqrt3/2,\quad
u=(1,0),\quad v=(1/2,r),\quad w=(-1/2,r),\quad j=Jv,\quad k=-Jw,
$$

$$
\mathcal H=\{x:|m\cdot x|\le1/2\text{ 对 }m=u,v,w\},\qquad
g_K(t)=h_K(R_tu)-h_K(R_tv)+h_K(R_tw)-1/2 .
$$

由于 $u-v+w=0$，平移不改变 $g_K$。等宽性给出 $g_K(t+\ell)=-g_K(t)$。称 $g_K(t)=0$ 的方位为平衡角。此时把原体转动 $-t$，再平移使 $u,v$ 上支撑值同为 $1/2$，则 $w$ 及三个相反方向的支撑值也为 $1/2$。称此操作为归中。归中后 $K\subset\mathcal H$，且原点为 $K$ 的内点，因为对每个单位向量 $m$ 有 $h_K(m)\ge1-1/\sqrt3>0$。

对任意 $0<\delta<\ell/2$，可选一个平衡角，使得归中后

$$
g_K(-\delta)g_K(\delta)\le0 . \tag{1.1}
$$

先对每周期只有有限段、折点取非零值的反周期折线函数考虑。模 $\ell$ 的零点数为奇数，因为横跨 $\ell$ 端点异号。若有两个零点在圆周上的距离为 $\delta$，结论成立。否则以每个零点为中心，数开半径 $\delta$ 内含自身的零点数。所有计数之和是零点总数加上邻近对数的两倍，必有某个开弧内的计数为奇数。将弧提升到实直线，两个端点的函数值异号。一般连续函数可在 $[0,\ell]$ 上用端点互为相反数、折点非零的折线一致逼近，反周期延拓。所选零点取收敛子列，极限给出所需结论。

记 $S,W$ 分别为关于 $v,w$ 的反射。它们均把 $g_K(t)$ 变成 $g_K(-t)$，旋转 $\ell$ 使函数反号，故 (1.1) 对六边形的整个二面体群 $D_6$ 保持成立。

三条负侧边上的接触点用

$$
M(d)=(-1/2,d),\quad N(b)=-v/2+bj,\quad L(c)=-w/2+ck
$$

表示，$|d|,|b|,|c|\le r/3$，三个对面的点分别是 $M(d)+u,N(b)+v,L(c)+w$。$S,W$ 对三元组 $(d,b,c)$ 的作用分别是 $(c,-b,d)$ 和 $(b,d,-c)$。

### 1.3　精确参数

所有十进制输入都是有理数的精确写法，见 [certificate.json](certificate.json)。

| 参数 | 数值 |
|---|---|
| $a$ | $0.1253112450849061$ |
| $b_0$ | $0.0368374080560408$ |
| $c_0$ | $0.1256921801227605$ |
| $\tan(\delta/2)$ | $0.0494449018078645$ |
| $\varepsilon$ | $0.000279759$ |

角均取所给半角正切的两倍反正切。$\delta$ 用于第一次选角及第 3.2 节的上弦估计，不进入边界坐标。设 $\psi=2\arctan(2a)$，$\sigma=\pi/6-\psi$。程序验证 $0<\delta,\psi<\pi/6$。

## 2　构造覆盖体

### 2.1　圆交点与顶部配对

给定 $m,l$，以下 $\mathcal T(m,l)$ 取从 $m$ 指向 $l$ 时位于左侧的单位圆交点。设

$$
\begin{aligned}
\mathcal T(m,l)&=\frac{m+l}{2}+J(l-m)\sqrt{|l-m|^{-2}-1/4},\\
X(b,c)&=\mathcal T(N(b),L(c)),\\
D(c)&=-r/2+c/2+\sqrt{1-(3/4+rc)^2}.
\end{aligned}
$$

直接计算可得

$$
|L(c)-M(d)|^2=3/4+r(c+d)+c^2+d^2-cd . \tag{2.1}
$$

右端在 $[a,r/3]^2$ 对每个变量严格递增，因为两个偏导都至少为 $r+2a-r/3>0$。令 $d_0=D(c_0)$。程序检查 $0<b_0<a<c_0<d_0<D(a)<r/3$。在 $[a,D(a)]$ 内，$D$ 给出 (2.1) 等于 $1$ 时的另一坐标。由对称性、严格单调性及端点 $(a,D(a)),(D(a),a)$ 可知 $D$ 严格递减且 $D(D(c))=c$。

定义

$$
\begin{aligned}
I&=X(a,a),\quad Q=L(a),\quad R=X(b_0,c_0),\quad U=X(-b_0,d_0),\\
l&=R-Q,\quad T=Q+\frac{l-\sqrt{|l|^2-1}\,Jl}{|l|^2},\\
\beta(z)&=j\cdot z-\sqrt{1-(v\cdot z+1/2)^2},\\
\chi(z)&=k\cdot z-\sqrt{1-(w\cdot z+1/2)^2},\\
z_\lambda&=R+\lambda(T-R),\qquad
\Gamma(\lambda)=X\big(-\beta(z_\lambda),D(\chi(z_\lambda))\big),\quad 0\le\lambda\le1,\\
V&=\Gamma(1),\quad G=L(D(a)),\quad P_r=N(a)+v,\quad P_l=G+w.
\end{aligned}
$$

这里 $|l|>1$，$|T-Q|=1$，$R-T=\sqrt{|l|^2-1}\,J(T-Q)$。上面采用 $[0,1]$ 的参数化，和程序 [area.py](area.py) 一致。[geometry.py](geometry.py) 在检查起始切向时用 $s=2\lambda-1$，仅改变导数的正比例因子。

### 2.2　左下角与其余边界

为避免与点的命名混淆，下文的 $D(c)$ 总是函数。六边形顶角 $A,B,C,D,E,F$ 的方向依次为 $90^\circ,30^\circ,330^\circ,270^\circ,210^\circ,150^\circ$。$n_X^0$ 为该方向的单位向量，$n_X^\pm=R_{\pm\sigma}n_X^0$。置

$$
p=n_C^+=R_{-\psi}u,\quad q=n_B^+=R_\ell p,\quad
f=n_F^0=(-r,1/2),\quad e=n_E^0=(-r,-1/2).
$$

有 $n_E^+=-q,\ n_F^+=-p,\ n_A^-=Sq,\ n_C^-=-Sp$。构造还要用到以下点。

$$
\begin{aligned}
F&=(-1/2,r/3),\quad D_H=(0,-2r/3),\quad B=(1/2,r/3),\\
Z&=(1/2,-a),\quad H=Z-u,\quad Z_b=N(-a)+v,\\
R_0&=\frac{f}{2\cos\sigma},\quad
s_0=\sqrt{1-(1/2-(R_0)_1)^2}-(R_0)_2,\quad Z_s=(1/2,-s_0),\\
m&=1/2-\varepsilon-e\cdot Z,\quad
U_e=Z+m e-\sqrt{1-m^2}\,Je,\quad T_e=\mathcal T(Z_s,Z_b),\\
I_e&=Z_b-q,\quad I_c=M(a)+p .
\end{aligned}
$$

由半角公式，$p\cdot Z=1/2$，$Z_b=R_\ell Z=-N(a)$，故 $q\cdot Z_b=1/2$。另外 $M(a)=-Z$，$|G-M(a)|=1$。移动端点后仍有 $|U_e-Z|=1$。

以下按逆时针顺序给出整条边界。标为圆弧的部分均为半径 $1$ 的逆时针短弧，多点折线按顺序连接。

| 起讫点 | 路径 |
|---|---|
| $F,H$ | 直线段 |
| $H,U_e$ | 以 $Z$ 为圆心的弧 |
| $U_e,T_e$ | 下弦 |
| $T_e,I_e$ | 以 $Z_b$ 为圆心的弧 |
| $I_e,N(a),D_H,G$ | 折线 |
| $G,I_c$ | 以 $M(a)$ 为圆心的弧 |
| $I_c,Z,B,P_r$ | 折线 |
| $P_r,I$ | 以 $N(a)$ 为圆心的弧 |
| $I,T$ | 以 $Q$ 为圆心的弧 |
| $T,R,U$ | 折线，含上弦 $RU$ |
| $U,V$ | 曲线 $\Gamma$ |
| $V,P_l$ | 以 $G$ 为圆心的弧 |
| $P_l,F$ | 直线段 |

### 2.3　参数次序与凸性

$\beta,\chi$ 分别是条件 $|z-N(b)|\le1,\ |z-L(c)|\le1$ 对 $b,c$ 给出的较小根。两个函数在定义域内凸。在根号为正时，它们的梯度依次为

$$
\frac{z-N(\beta(z))}{(z-N(\beta(z)))\cdot j},\qquad
\frac{z-L(\chi(z))}{(z-L(\chi(z)))\cdot k}.
$$

例如在 $R$，程序验证 $(R-N(b_0))\cdot j,(R-L(c_0))\cdot k>0$，从而 $\beta(R)=b_0,\chi(R)=c_0$。这类分支判断在各端点都按半径向量的投影检查。沿 $RT$ 两根号在两端为正，内部亦然。$\beta$ 初导数为正。由 $(T-Q)\cdot k>0$ 及相切，$\chi(T)=a$ 且末导数为零。故从 $R$ 到 $T$，$\beta$ 严格增加，$\chi$ 不增。由此 $\Gamma(0)=U$，$|V-G|=1$。

第 9 节的全区间计算给出 $\Gamma'_1,\Gamma'_2<0$，$\det(\Gamma',\Gamma'')>0$，以及两半径向量在 $j,k$ 上的对应投影均正。故曲线正则且切向严格逆时针转动。又因 $\chi$ 末导数为零，微分 $|\Gamma-L(D(\chi(z_\lambda)))|^2=1$ 得 $\Gamma'(1)\perp V-G$。$V-G$ 在第二象限，故末切向为 $J(V-G)$ 的正倍数。

记 $\nu(X,Y)=-J(Y-X)$。按边界次序，三个变动部分的外法向如下，相切点的相同法向只列一次。

$$
\begin{array}{l}
-u,\ U_e-Z,\ \nu(U_e,T_e),\ T_e-Z_b,\ -q,\ -v,\\
-w,\ G-M(a),\ p,\ u,\\
v,\ I-N(a),\ I-Q,\ T-Q,\ \nu(R,U),\ -J\Gamma'(0),\ V-G,\ w.
\end{array}
$$

程序检查每行中间各项都在首末向量夹成的 $60^\circ$ 扇形内，相邻向量行列式严格为正。直线段的走向和短弧的正向也逐一检查。剩下三角处从 $-v$ 到 $-w$、从 $u$ 到 $v$、从 $w$ 到 $-u$，各转 $60^\circ$。故整条闭曲线切向单调转动一周。具体地，从任一切点出发，对其外法向的投影先不增后不减，最后回到原值。因此每条切线均为支撑线。顶角处两侧法向的非负组合也给出支撑线。每个支撑方向只经过一次，等向的直线段连续，曲线恰好绕其凸包的边界一周。记围成的紧凸集为 $\Omega$。原点在三角形 $FD_HB$ 内，故在 $\Omega$ 内。

## 3　上弦与两侧的配对

令 $\Pi$ 为从 $I$ 经过 $T,R,U$ 至 $V$ 的上部边界。本节区分「碰到上弦」和「越过上部」两种性质。

### 3.1　上部的两个坐标

沿 $\Pi$ 的两个平面坐标都严格递减。圆弧 $IT$ 的半径在第二象限，两段直线检查端点坐标差，$\Gamma$ 则由第 2.3 节可知。$I$ 横坐标由对称性为零。故 $\Pi$ 在矩形 $[V_1,0]\times[V_2,I_2]$ 内。程序检查 $V_2>0,\ v\cdot V+1/2>r,\ k\cdot V>0$，于是矩形内每一点在 $v,w,j,k$ 上投影都正。沿每条过 $\Pi$ 的射线向外，$\beta,\chi$ 在有定义处都严格增加。

沿 $\Pi$ 本身则 $\beta$ 严格递减，$\chi$ 不减，端点值为

$$
\begin{array}{c|ccccc}
 &I&T&R&U&V\\ \hline
\beta&a&\beta(T)&b_0&-b_0&-\beta(T)\\
\chi&a&a&c_0&d_0&D(a).
\end{array}
$$

具体检查如下。

- $IT$ 上 $(z-Q)\cdot k>0$，故 $\chi=a$。由 $r<v\cdot z+1/2<1$，$\nabla\beta$ 两分量都正，故 $\beta$ 递减。左侧不等式由矩形下界，右侧由 $I$ 的端点检查给出。
- $TR$ 按第 2.3 节反向读，且 $b_0<\beta(T)<a$。
- $RU$ 上两根号在端点为正。由 $(U-N(-b_0))\cdot(R-U)>0$ 及 $(R-L(c_0))\cdot(U-R)>0$，$\beta$ 的末导数为负，$\chi$ 的初导数为正。两函数凸，故全段满足要求。
- $\Gamma$ 上的投影正号给出 $\beta(\Gamma(\lambda))=-\beta(z_\lambda)$、$\chi(\Gamma(\lambda))=D(\chi(z_\lambda))$。用 $D$ 的递减性即得。

### 3.2　为什么初始角度禁止碰到同一条上弦

这一步使用 Tiruviluamala 的六边形支撑线估计。取 $y\in SK\cap RU$，$n_i=R_\delta m_i$，其中 $(m_0,m_1,m_2)=(u,v,w)$。设

$$
H_*=L(c_0)-M(d_0),\quad -n_2=\alpha(-w)+\mu H_*,\qquad
G_b=\frac{U-N(-b_0)}{(U-N(-b_0))\cdot j},\quad
G_c=\frac{U-L(d_0)}{(U-L(d_0))\cdot k}.
$$

$|H_*|=1$，两系数由行列式解得，均严格为正，$(H_*)_2<0$。用 $h_K(-w)=1/2$ 以及距 $M(d)$ 至多为 $1$ 得

$$
h_K(-n_2)\le\alpha/2+\mu(1+H_*\cdot M(d)).
$$

把 $y-N(-b)$ 和 $y-L(d)$ 分别投影到两个分式的单位分子上，由 $SK$ 内的距离约束，

$$
-b\ge-b_0+G_b\cdot(y-U),\qquad d\ge d_0+G_c\cdot(y-U).
$$

另一方面 $Sy,N(b)\in K$。由等宽性，

$$
g_K(\delta)\ge n_0\cdot Sy-n_1\cdot N(b)-1/2-h_K(-n_2).
$$

合并时 $-b,d$ 的系数分别为 $\sin\delta,-\mu(H_*)_2$，均正。故 $g_K(\delta)\ge \Phi(y)$，其中

$$
\begin{aligned}
\Phi(U)&=n_0\cdot SU-n_1\cdot N(b_0)-1/2-\alpha/2-\mu(1+H_*\cdot M(d_0)),\\
\Phi(y)&=\Phi(U)+(Sn_0+\sin\delta\,G_b-\mu(H_*)_2G_c)\cdot(y-U).
\end{aligned}
$$

程序验证 $\Phi(U)>9.96\times10^{-16}$ 及 $\Phi(R)>0.000025$。故整条闭弦上 $\Phi>0$。若又有 $x\in K\cap RU$，对 $SK$ 作同样推导给出 $g_K(-\delta)>0$。因此在满足 (1.1) 时，$K$ 和 $SK$ 不能同时碰到 $RU$。

## 4　任意平衡角的失败分类

现在只假定 $K$ 已归中，先不要求 (1.1)。用 $X^\pm=h_K(n_X^\pm)-1/2$ 记支撑偏差。相对两顶角在同一上标下的偏差互为相反数。六个 $+$ 偏差中至少三个非正，于是有一对相隔 $120^\circ$ 的非正项。旋转六边形的整数个 $60^\circ$ 后可令

$$
C^+\le0,\quad E^+\le0. \tag{4.1}
$$

由 $p\cdot(M(d)+u)\le1/2$、$(-q)\cdot N(b)\le1/2$ 得 $d\ge-a,\ b\le a$。

### 4.1　只剩两处可能越界

以 $m$ 为圆心的单位圆弧若有外法向 $n'$，只要找到 $p'\in K$ 使 $n'\cdot(p'-m)\le0$，由直径条件便有 $h_K(n')\le1+n'\cdot m$。对短圆弧，线性齐次的法向条件只需检查两个端法向。

- 对 $HU_e$ 用 $M(d)+u$，因外法向的纵坐标非正。
- $B^+\ge0$ 且 $0\in K$，故 $K$ 中有一点 $Z_b+tJq$ 位于 $q\cdot z=1/2$ 上。由 $v\cdot Z_b=1/2,\ v\cdot Jq>0$ 得 $t\le0$。弧 $T_eI_e$ 的外法向与 $Jq$ 内积非负。
- 同理由 $F^+\ge0$ 可取一点 $M(a)+tJp\in K$，其中 $t\ge0$。弧 $GI_c$ 的外法向与 $Jp$ 内积非正。特别地，取 $n'=G-M(a)$，由 $n'\cdot(L(c)-G)\le0$ 及 $n'\cdot k>0$ 得 $c\le D(a)$。
- 对 $P_r I$ 用 $N(b)$，其外法向与 $j$ 内积非负。对 $VP_l$ 用 $L(c)$，其外法向与 $k$ 内积非负。

上述投影在相切端点的零值由垂直关系保证，其余正号见程序。六边形的边及两条斜切线均已满足。若仍有点在 $\Omega$ 外，沿从原点至该点的线段取越界点 $z\in\partial\Omega$，即有 $\lambda z\in K$，$\lambda>1$。只能有 $z\in\Pi$ 或 $z\in U_eT_e$。此时 $z\in K$，且对任意 $p'\in K$ 有 $|z-p'|<1$，因为 $z$ 是 $0,\lambda z$ 的严格凸组合且 $|p'|\le1/\sqrt3$。

### 4.2　两种越界的必要条件

**上部。** 若 $z\in\Pi$，将 $\lambda z$ 到 $N(b),L(c)$ 的距离限制分别写在 $(v,j),(w,k)$ 坐标中，由第 3.1 节的射线单调性，

$$
b\ge\beta(\lambda z)>\beta(z),\qquad c\ge\chi(\lambda z)>\chi(z)\ge a .
$$

因 $SL(c)=M(c)$ 且 $p$ 的第二分量为负，$n_C^-\cdot L(c)=-p\cdot M(c)>1/2$。又 $n=n_A^-$ 两分量为正且 $n\cdot V>1/2$。于是上部越界要求

$$
C^->0,\qquad A^->0. \tag{4.2}
$$

**下弦。** 两端在 $n_E^-$ 上投影都大于 $1/2$。又 $|T_e-Z_s|=1$ 且 $(T_e-Z_s)\cdot(U_e-T_e)>0$，故下弦全在以 $Z_s$ 为圆心的开单位圆盘外。两个端点都低于 $-s_0$，所以 $|z-(M(d)+u)|<1$ 强迫 $d<-s_0$。

取 $l_0=R_0-Z_s$。它是单位向量，程序检查 $(l_0)_2>0,\ l_0\cdot f>0$ 以及
$(l_0\cdot Jf)\cos\sigma-(l_0\cdot f)\sin\sigma>0$。任取满足 $n_F^+\cdot p'\ge1/2$ 的 $p'\in K$，写 $p'-R_0=\alpha f+\nu Jf$，则 $\alpha\cos\sigma+\nu\sin\sigma\ge0$。若 $\nu\ge0$，上列符号给出 $l_0\cdot(p'-R_0)\ge0$，从而

$$
l_0\cdot(p'-(M(d)+u))\ge1+(l_0)_2(-s_0-d)>1,
$$

不可能。因此每个这样的点都有 $\nu<0$，且 $n_F^-\cdot p'>n_F^+\cdot p'$。$F^+\ge0$ 保证至少有一个这样的点。总结得

$$
E^->0,\qquad d<-s_0,\qquad C^-<0. \tag{4.3}
$$

这里完全没有使用 $h_K(e)>1/2$，这正是端点移动后要避免的假设。

### 4.3　只可能有双上弦或双下弦

假定所有 $D_6$ 对称像都未能装入。先看某个满足 (4.1) 的像。

**若从上部越界，** 反射 $S$ 后，新的 $(C^+,E^+,C^-)=(F^-,D^-,F^+)$。由 (4.1)、(4.2)，前两项为负，第三项非负，故 $SK$ 也只能从上部越界。设这一对越界点为 $x,y$。由 $S$ 的坐标作用及 (2.1) 的单调性，

$$
\beta(x)<b<-\beta(y),\qquad c>\chi(x)\ge a,\qquad d>\chi(y)\ge a,
\qquad \chi(y)<D(\chi(x)). \tag{4.4}
$$

最后一式对换二点后仍成立。将 $\Pi$ 分成从 $I$ 到 $R$ 的闭段、开弦 $RU$ 和从 $U$ 到 $V$ 的闭段。若一个点在第一段，另一个必因 $\beta<-b_0$ 落入最后一段。若一个点在最后一段，另一个必因 $\chi<D(d_0)=c_0$ 落入第一段。此时不妨设 $x$ 在第一段，$y=\Gamma(\lambda)$。有 $\beta(x)<\beta(z_\lambda)\le\beta(T)$，所以 $x$ 只能为 $z_{\lambda'}$，其中 $\lambda'<\lambda$。于是 $\chi(x)\ge\chi(z_\lambda)$，得 $D(\chi(x))\le\chi(y)$，与 (4.4) 矛盾。

因此两点都在开弦 $RU$ 上，且 $|b|<b_0,\ d,c>a$。称此为**双上弦**。初始角度有 (1.1)，所以第 3.2 节已排除这种情形。

**若从下弦越界，** 按 $A^-,A^+$ 分三种。

1. 若 $A^-\le0$，关于 $f$ 轴反射。新 $(C^+,E^+,C^-)=(C^-,A^-,C^+)$，满足斜切且不能从上部越界。原体中第 4.2 节的点 $p'$ 反射后在 $n_F^+$ 上投影严格超过 $1/2$，但 $\nu$ 变成正值，故新体也不能从下弦越界。矛盾。
2. 若 $A^->0$ 且 $A^+\le0$，逆时针转 $120^\circ$。新 $(C^+,E^+,C^-,A^-)=(E^+,A^+,E^-,C^-)$，前两项非正，第三项正，第四项负，同时违反两种越界的必要条件。矛盾。
3. 若 $A^->0$ 且 $A^+>0$，用 $W$ 反射。新 $(C^+,E^+,C^-,A^-)=(D^-,B^-,D^+,F^+)$。前三项为负，第四项非负。因此 $WK$ 满足斜切且不能从上部越界。在所有像都失败的假设下，$K,WK$ 必须同时从下弦越界，二者均有 $A^-\ge0$。

这证明了任意归中姿态的分类。余下的工作是从第 3 种情形中找到另外的归中姿态。

## 5　两次下弦越界只可能出现在一小段上

以下四节是移动下弦端点后需要的新论证。记 $W$ 为关于 $w$ 轴的反射。称一对摆放为**双下弦**，是指 $K,WK$ 都已在六边形中归中、都满足两条斜切约束、都从下弦越界，且二者在 $n=n_A^-$ 方向的支撑值都至少为 $1/2$。这个定义对两者互换对称。第 4 节的最后一种情形具有这些性质。

### 5.1　两个越界点共用的距离约束

设 $x\in K$、$y\in WK$ 是各自的下弦越界点。记 $e=n_E^0$。因 $We=-e$ 且 $x,Wy\in K$，有

$$
e\cdot(x+y)=e\cdot(x-Wy)\le 1 .
$$

下弦两端的 $e$ 投影分别为 $1/2-\varepsilon$ 和 $1/2+\zeta$，其中 $\zeta=e\cdot T_e-1/2>\varepsilon$。令

$$
\rho=\frac{2\varepsilon}{\varepsilon+\zeta},\qquad
\Delta=\rho(T_e-U_e),\qquad z(s)=U_e+s\Delta .
$$

所以 $x=z(s)$、$y=z(t)$，其中

$$
s,t\ge0,\qquad s+t\le1. \tag{5.1}
$$

这里 $\rho<0.12478$。两点从 $U_e$ 起沿下弦走过的距离之和，不足整条弦长的八分之一。

还可利用垂直于 $e$ 的投影。因为 $WJe=Je$，完整的距离条件 $|x-Wy|\le1$ 给出

$$
[1-2\varepsilon+2\varepsilon(s+t)]^2+(Je\cdot\Delta)^2(s-t)^2\le1 .
$$

展开，舍去非负项 $4\varepsilon^2(1-s-t)^2$。置 $\kappa=(Je\cdot\Delta)^2/(4\varepsilon)$，则 $s+t+\kappa(s-t)^2\le1$。再用 $(s-t)^2\ge2(t-s)-1$ 及其对称式，得到

$$
t\le B_c-d_cs,\quad s\le B_c-d_ct,\qquad
B_c=\frac{1+\kappa}{1+2\kappa},\quad d_c=\frac{1-2\kappa}{1+2\kappa} . \tag{5.2}
$$

程序验证 $0<\kappa<1/2$、$B_c<0.99891$、$d_c>0.9956$。因此 $s,t$ 都在 $[0,B_c]$ 内，且一项增大时另一项的允许上限会降低。

$W$ 把三项接触坐标 $(d,b,c)$ 变成 $(b,d,-c)$。由两体的斜切约束及 $|x-(M(d)+u)|\le1$，对镜像也同样处理，得到

$$
-a\le d\le f_1(s),\quad -a\le b\le f_1(t),\qquad
f_1(s)=z(s)_2+\sqrt{1-(1/2-z(s)_1)^2}.
$$

$f_1(0)=-a$，因为 $U_e$ 在以 $Z=(1/2,-a)$ 为圆心的下半圆上。根号在两个端点为正，故在全段为正。$f_1$ 凹，且 $f_1'(B_c)>0$，于是 $f_1$ 递增。记 $D_1=f_1(B_c)$，有

$$
-0.12040<D_1<-0.12039,\qquad -a\le d,b\le D_1,\qquad D_1+a<0.005.
$$

取两端的切线并应用 (5.2)，得到

$$
d\le -a+f_1'(0)s,\qquad
D_1-b\ge f_1'(B_c)(B_c-t)\ge f_1'(B_c)d_c s . \tag{5.3}
$$

### 5.2　另一个方向上的支撑点

在 $n$ 方向取 $K$ 的支撑点 $P_n=(1/2+\eta)n+\xi Jn$，其中 $\eta\ge0$。由 $n=S q$ 和 $S N(-a)=N(a)$ 得 $n\cdot N(-a)=-1/2$。用 $|P_n-N(b)|\le1$ 得

$$
\xi\ge Q_1(b)=Jn\cdot N(b)-\sqrt{1-(1/2-n\cdot N(b))^2}.
$$

这里 $n\cdot j>0$，$1/2-n\cdot N(b)$ 从 $1$ 递减到严格正数，舍去 $\eta$ 只会放宽不等式。$Q_1$ 在闭区间 $[-a,D_1]$ 连续凸，在 $D_1$ 处的导数为负。取该处的支撑直线，得

$$
\xi\ge q_m+C(D_1-b),\qquad
q_m=Q_1(D_1)>0.06160,\qquad C=-Q_1'(D_1)>6.03 . \tag{5.4}
$$

对 $WK$ 可将 $b$ 换成 $d$。下文设 $Y=n/2+q_m Jn$，仅用它作线性估计的基点，无须 $Y\in K$。

## 6　第二个平衡角

设 $\gamma=2\arctan(0.05371)$。对 $0\le h\le\gamma$ 记

$$
B_h=R_h n_B^0,\quad A_h=R_h n_A^0,\quad F_h=R_h n_F^0.
$$

于是 $A_h=B_h+F_h$。由反射和等宽性，

$$
g_{WK}(\pi/6-h)
 =h_K(-B_h)+h_K(-F_h)+h_K(A_h)-3/2. \tag{6.1}
$$

例如 $W$ 把角度 $\pi/6-h$、$\pi/2-h$、$5\pi/6-h$ 对应的单位向量依次变成 $-B_h,F_h,A_h$。

### 6.1　用两个单位圆盘限制第一项

取参照点 $P=\mathcal T(U_e,N(D_1))$ 和两个单位向量 $p_1=P-U_e$、$p_2=P-N(D_1)$。实际的圆心是 $x,N(b)$。对于任意 $r'\in K$，分别将 $r'-x$ 和 $r'-N(b)$ 投影到这两个方向，得

$$
p_1\cdot(r'-P)\le s\,p_1\cdot\Delta,\qquad
p_2\cdot(r'-P)\le(b-D_1)p_2\cdot j . \tag{6.2}
$$

程序给出 $p_1\cdot\Delta<0$ 和 $-0.015<p_2\cdot j<0$。因此第一项的右端非正，第二项的右端**非负**，做上界时必须保留第二项。

本节和下节反复用到以下正弦插值。对 $0\le h\le\gamma<\pi$ 及 $D(h)=P_1\cos h+P_2\sin h$，有

$$
D(h)=\frac{\sin(\gamma-h)}{\sin\gamma}D(0)+\frac{\sin h}{\sin\gamma}D(\gamma).
$$

两权重非负且和至少为 $1$。因此两端严格大于常数 $c\ge0$ 足以保证全段严格大于 $c$，非严格版同理。上界可先用这种方法确定导数符号，再取适当的端点值。

写 $B_h=\lambda_h p_1+\mu_h p_2$。分母 $\det(p_1,p_2)>0$。分子 $\det(B_h,p_2),\det(p_1,B_h)$ 在两端都严格为正，故在全段都严格为正。又因 $p_1\cdot B_h$ 在两端为正，

$$
\mu_h'=\frac{p_1\cdot B_h}{\det(p_1,p_2)}>0,\qquad
0<\mu_h\le\mu_\gamma<0.23 .
$$

由 (6.2) 得到

$$
h_K(B_h)\le B_h\cdot P+
\lambda_h s\,p_1\cdot\Delta+\mu_h(b-D_1)p_2\cdot j . \tag{6.3}
$$

### 6.2　得到异号

在 $h=\gamma$ 处，(6.1) 的第一项用 $h_K(-B_\gamma)=1-h_K(B_\gamma)$ 和 (6.3)。第二项用 $(1/2,d)\in K$。第三项用 (5.4) 及 $\eta\ge0$。程序验证 $(F_\gamma)_2,A_\gamma\cdot n,A_\gamma\cdot Jn>0$。合并后 $D_1-b$ 的系数为

$$
C_A=C A_\gamma\cdot Jn+\mu_\gamma p_2\cdot j>0.8375.
$$

现在可以用 (5.3) 的两条估计，得到

$$
\begin{aligned}
g_{WK}(\pi/6-\gamma)&\ge L_0+M_0s,\\
L_0&=-B_\gamma\cdot P-F_\gamma\cdot Z+A_\gamma\cdot Y-1/2>5\times10^{-9},\\
M_0&=-\lambda_\gamma p_1\cdot\Delta-(F_\gamma)_2 f_1'(0)
               + C_A f_1'(B_c)d_c>0.00051 .
\end{aligned}
$$

互换 $K,WK$，得到相同的严格正号。又 $g_{WK}(t)=g_K(-t)$，且 $g_K$ 反周期，故**每个双下弦摆放**都满足

$$
g_K(\pi/6-\gamma)>0,\qquad g_K(\pi/6+\gamma)<0 . \tag{6.4}
$$

取其中的零点 $\theta=\pi/6+h$。若 $h<0$，以 $WK$ 代替 $K$，因为 $g_{WK}(\pi/6-h)=-g_K(\pi/6+h)$。下文可设 $0\le h<\gamma$。

这里没有假定新零点满足第一次选角的乘积条件。需要重新排除第 4 节的两种失败方式。

## 7　第二个角度下的接触点

### 7.1　归中及支撑点的单调性

本节省去 $B_h,A_h,F_h$ 的下标，将它们简记为 $B',A',F'$。记

$$
s_B=h_K(B')-1/2,\quad s_A=h_K(A')-1/2,\quad s_F=h_K(F')-1/2 .
$$

因 $g_K(\theta)=0$，有 $s_A=s_B+s_F$。唯一的归中平移向量 $o$ 满足 $o\cdot B'=s_B,\ o\cdot F'=s_F$，于是 $o\cdot A'=s_A$。新摆放为 $K_*=R_{-\theta}(K-o)$。直接换基得到

$$
JB'\cdot o=\frac{s_B+2s_F}{2r}=\frac{2s_A-s_B}{2r},\quad
JA'\cdot o=\frac{s_F-s_B}{2r},\quad
-JF'\cdot o=\frac{2s_B+s_F}{2r}. \tag{7.1}
$$

以 $p_K(m)$ 记单位法向 $m$ 的支撑点。新接触坐标为

$$
d_*=JB'\cdot(p_K(B')-o),\quad
b_*=JA'\cdot(p_K(A')-o),\quad
c_*=-JF'\cdot(p_K(F')-o).
$$

如果 $m'=R_\alpha m$，$0\le\alpha\le\pi/2$，则

$$
Jm'\cdot p_K(m')\ge Jm'\cdot p_K(m).
\tag{7.2}
$$

事实上 $v'=p_K(m')-p_K(m)$ 满足 $m'\cdot v'\ge0$ 和 $m\cdot v'\le0$。代入 $m=m'\cos\alpha-Jm'\sin\alpha$ 即得。零角时两点相同。顺时针转动则不等号反向。

### 7.2　把上弦投回原六边形

先限制平移量。由 (5.4) 和 $Wy\in K$，

$$
s_A\ge A'\cdot Y-1/2>0.0017,\qquad
s_B\ge B'\cdot Wy-1/2\ge-\varepsilon.
$$

这些下界由第 6.1 节的正弦插值成立。对含 $y$ 的不等式，检查 $y=U_e,U_e+B_c\Delta$ 即可。特别地，$h=0,y=U_e$ 时用 $B_0=-e$ 和 $We=-e$ 得到解析等号。程序也在两端检查了 $A'\cdot n,A'\cdot Jn,(F')_2>0$。

记 $Z_1=(1/2,D_1)$。由以 $(1/2,d)$ 为圆心的单位圆盘及 $d\le D_1$，

$$
s_F\le1/2+F'\cdot Z_1<0.007,\qquad B'\cdot P-1/2<0.0118 .
$$

这里前一个上界在 $h=0$ 检查，后一个在 $h=\gamma$ 检查，因为对应导数 $JF'\cdot Z_1<0$ 和 $JB'\cdot P>0$ 在两端成立，故在全段成立。由 (6.3) 得

$$
-0.0003<s_B<0.0118+0.23\cdot0.015\cdot0.005<0.012,\qquad
0.0017<s_A=s_B+s_F<0.019 .
$$

因此

$$
|o|^2=\frac43(s_A^2-s_As_B+s_B^2)\le\frac43(0.019+0.0003)^2<0.023^2 . \tag{7.3}
$$

事实上 $s_B\ge0$ 时括号内的二次式至多是 $\max(s_A^2,s_B^2)$，$s_B<0$ 时至多是 $(s_A+|s_B|)^2$。

现任取六边形对称 $G'\in D_6$。若 $z\in RU\cap G'K_*$，将它放回原体得 $o+R_\theta(G')^{-1}z\in K$。取法向 $m_0=R_{\pi/6}(G')^{-1}(0,1)$。由于 $(G')^{-1}$ 将顶角方向送到顶角方向，$m_0$ 是原六边形的一个面法向。利用 $G'R_h(G')^{-1}=R_{\det(G')h}$ 及第 3.1 节给出的 $U_1\le z_1\le R_1<0,\ z_2\ge U_2>0$，有

$$
\begin{aligned}
m_0\cdot(o+R_\theta(G')^{-1}z)
&=m_0\cdot o+z_2\cos h+\det(G')\,z_1\sin h\\
&\ge-0.023+U_2\cos\gamma+U_1\sin\gamma\\
&>1/2+0.00374 .
\end{aligned} \tag{7.4}
$$

这与 $K\subset\mathcal H$ 矛盾。第二个平衡角下，十二个对称像都碰不到上弦，排除了双上弦情形。

### 7.3　接触坐标只需单侧估计

我们只需要证明 $d_*,b_*,c_*$ 都大于 $D_1$。以下在转动之前，各取一个切向投影为正的参照点。

- 对 $d_*$ 取 $B_0=-e$。因为 $e\cdot x,e\cdot y\ge1/2-\varepsilon$，所以 $h_K(B_0)\le1/2+\varepsilon$，$B_0\cdot Wy\ge1/2-\varepsilon$。点 $Wy$ 与 $p_K(B_0)-B_0$ 在 $B_0$ 上的投影差至少是 $1-2\varepsilon$。二者距离至多为 $1$，切向投影差至多为 $2\sqrt{\varepsilon}$。于是 $JB_0\cdot p_K(B_0)\ge JB_0\cdot Wy-2\sqrt{\varepsilon}>0$，最后一步只需检查 $y$ 的两端。
- 对 $b_*$ 取 $n=n_A^-$。由 (5.4)，$Jn\cdot p_K(n)=\xi>0$。
- 对 $c_*$ 取 $m=Wn=R_\sigma f$。反射翻转切向，由 (5.4) 施于 $WK$ 得 $-Jm\cdot p_K(m)=\xi'>0$。

对前两项，从 $B_0,n$ 分别逆时针转到 $B',A'$，用 (7.2)。对第三项，当 $h\le\sigma$ 时从 $m$ 顺时针转到 $F'$，把 (7.2) 的顺时针形式乘 $-1$。当 $h\ge\sigma$ 时从 $-m$ 逆时针转到 $-F'$。等宽性给出 $p_K(-m)=p_K(m)-m$，故 $J(-m)\cdot p_K(-m)=\xi'$，而 $J(-F')\cdot p_K(-F')=-JF'\cdot p_K(F')$。

所有转角绝对值至多为 $\sigma+\gamma<\pi/2$，且 $\sin(\sigma+\gamma)<0.14$。将参照点向新的切向投影，旧切向贡献非负，另一个分量的贡献至少为 $-0.14/\sqrt3$，因为参照点在 $\mathcal H$ 中。用 (7.2) 再减去归中平移的投影，得到

$$
d_*,b_*,c_*\ \ge -0.14/\sqrt3-0.023>-0.105>D_1 . \tag{7.5}
$$

### 7.4　重新选择六边形对称

用 $\mathcal R_i=R_{i\pi/3}$ 和 $\mathcal H_i=R_{i\pi/3}H_x$ 记十二个对称，其中 $H_x$ 关于横轴反射。沿六个法向的切坐标依次为 $(d_*,b_*,-c_*,-d_*,-b_*,c_*)$。旋转循环置换，反射还把切向取反。

双下弦要求变换后的前两项均至多为 $D_1$。由 (7.5)，这两项在带符号置换中都必须带负号。这里不要求原来的三项都为正。列出满足条件的四个对称及它们给出的前两项，有

| 对称 | 变换后的 $(d,b)$ | 用 $W$ 配对 |
|---|---|---|
| $\mathcal R_3$ | $(-d_*,-b_*)$ | $\mathcal H_1$ |
| $\mathcal H_1$ | $(-b_*,-d_*)$ | $\mathcal R_3$ |
| $\mathcal H_0$ | $(-d_*,-c_*)$ | $\mathcal R_4$ |
| $\mathcal R_4$ | $(-c_*,-d_*)$ | $\mathcal H_0$ |

因 $W=\mathcal H_4$，双下弦定义又允许互换两个摆放，所以只需查 $\mathcal R_3=-I$ 和 $\mathcal H_0=H_x$。

## 8　横轴反射迫使第三个平衡角出现

### 8.1　排除半转

若 $-K_*$ 是双下弦体，则存在 $z\in[U_e,U_e+B_c\Delta]$，使 $o-R_\theta z\in K$。从 (7.1) 换回未转动的 $u,v$ 方向可得

$$
v\cdot o=\left(\frac{\cos h}{2r}+\sin h\right)s_B
         +\left(\frac{\cos h}{2r}-\sin h\right)s_A .
$$

由第 7.2 节，$s_A>0.0017$ 且 $s_B\ge-\varepsilon$。两个系数在全段都为正。因此

$$
v\cdot o\ \ge\
0.0017\left(\frac{\cos\gamma}{2r}-\sin\gamma\right)
-\varepsilon\left(\frac{1}{2r}+\sin\gamma\right)>\varepsilon+0.00032 .
$$

而 $v\cdot(-R_\theta z)=(e\cdot z)\cos h-(Je\cdot z)\sin h\ge1/2-\varepsilon$。后一个不等式只需检查 $z$ 的两个端点和 $h=0,\gamma$，在 $z=U_e,h=0$ 为定义给出的等号。这样 $v\cdot(o-R_\theta z)>1/2$，与 $K\subset\mathcal H$ 矛盾。

### 8.2　横轴反射的情形

剩下 $K'=H_x R_{-\theta}(K-o)$ 和 $K$ 同为双下弦体。这里不能把半转的投影估计直接套给横轴反射。改用 (6.4) 对两体同时成立这一点。

由于 $g_{K'}(z)=g_K(\theta-z)$，置 $\tau=\pi/6-\gamma$，有

$$
g_K(h-\gamma)=g_{K'}(\pi/6+\gamma)<0,\qquad
g_K(-\tau)=-g_K(\pi/6+\gamma)>0.
$$

因 $2\gamma<\pi/6$，存在 $t\in(\gamma-h,\tau)$ 满足 $g_K(-t)=0$。令

$$
t'=\pi/6-h-t .
$$

则 $t'\in(\gamma-h,\tau)$，而 $g_{K'}(-t')=g_K(\pi/3-t)=0$。这两个零点对应**同一个六边形方位**。将 $K$ 和 $K'$ 分别按 $-t,-t'$ 选取法向并归中，两体之间的线性部分为

$$
R_{t'}H_xR_{-\theta}R_{-t}=R_{\pi/3}H_x .
$$

它交换 $u,v$，并保持六边形不变。剩余平移为零，因为两体在 $u,v$ 上的支撑值都是 $1/2$。故二者前两项接触坐标的关系为 $(d',b')=(-b,-d)$。

### 8.3　从两边估计同一对接触点

对**任意一个**双下弦体 $K$，考察顺时针转动法向 $t\in[0,\tau]$ 后的平衡角。写 $U_t=R_{-t}u,V_t=R_{-t}v$，记这两个方向的支撑偏差为 $s_u,s_v$。

原来的 $d,b\le D_1<0$ 给出

$$
s_u,\ s_v\ \ge\ \tfrac12\cos t-D_1\sin t-\tfrac12\ \ge\ 0 .
$$

右边在 $0$ 为零、在 $\tau$ 严格为正，用正弦插值即可。另一方面，$\tau<\psi$，在角度 $0,-\psi$ 上有 $h_K(u)=1/2$ 和 $h_K(p)\le1/2$。把 $U_t$ 写成 $u,p$ 的非负线性组合，得到

$$
s_u\le \frac{\cos(t-\psi/2)}{2\cos(\psi/2)}-\frac12
 \le\frac{\sqrt{1+4a^2}-1}{2}<0.016 .
$$

由 (7.2) 的顺时针形式，两个未经平移的切坐标分别不超过
$\tfrac12\sin t+d\cos t$ 和 $\tfrac12\sin t+b\cos t$。它们都至多为 $\tfrac12\sin t+D_1\cos t$，该式在区间上递增，在 $\tau$ 小于 $0.095$。归中向量在 $JU_t,JV_t$ 上的投影分别为 $(2s_v-s_u)/(2r)$ 和 $(s_v-2s_u)/(2r)$。所以归中后的两个切坐标都满足单侧界

$$
d_t,\ b_t<0.095+0.016/r<0.115 .
$$

对 $K'$ 和 $t'$ 再做一次。第 8.2 节的交换及反号关系把第二对单侧界变成第一对的下界，即

$$
|d_t|,\ |b_t|<0.115<\min(a,-D_1).
$$

此时三个接触坐标至多一项的绝对值能达到 $\min(a,-D_1)$。任意六边形对称只会置换这三个绝对值。第 4 节的双上弦需要两项超过 $a$，第 5 节的双下弦需要两项至少为 $-D_1$。两者均不可能，必有某个对称像被覆盖。

至此，初始选角消去双上弦。若出现双下弦，第二个平衡角消去所有双上弦和一对双下弦候选。唯一余下的另一对若真的出现，就迫使第三个平衡角出现，并在该角度完成覆盖。证明对每个等宽体成立。

## 9　区间证书与面积

### 9.1　有限检查的范围

运行 [check.py](check.py) 时，验证器只从一个 [certificate.json](certificate.json) 读取四个原始参数、下弦偏移和声称的上界。第二角的辅助常数 $\tan(\gamma/2)=0.05371$ 固定在入口。几何模块用 $10^{-64}$ 的整数格，报告向外舍入到 $10^{-34}$。面积模块另用 $10^{-45}$ 的整数格。两个模块都用整数下取整、上取整和整数平方根外包，除法禁止分母区间含零。所有端点三角函数通过半角公式求值。

本稿列出的 20 项数值界由入口函数 `check_reported_margins` 从外包端点再次核对，见[完整输出](verification.json)。

固定几何检查包含圆交点分支、直线方向、弧端点、法向次序、$\Phi$、下弦两圆盘、第二个零点的截距和斜率、第 7 节的投影与接触点下界，以及第三角的数值余量。完整模式还输出十二个带符号的置换。六个独立的 $+,-$ 偏差各取负、零、正，程序枚举全部 $3^6=729$ 种组合核对第 4 节分支。这项检查只验证离散推理，由几何论证给出分支的前提。

另有一份从文稿公式独立编写的[几何复算程序](new_geometry.py)。它验证第 5 至 8 节的关键数值条件，并交叉检查相应的早期前提。该程序以精确分数为区间端点，仅在平方根处向外舍入。令 $t=\tan(h/2)$、$d=1+t^2$，代入 $\sin h=2t/d$、$\cos h=(1-t^2)/d$。清除正分母后，在八个有理子区间上将各多项式转成 Bernstein 基。基函数非负且和为一，故最小系数的下端点给出整段下界。例如 (7.4) 中排除上弦只需 $U_2(1-t^2)+2U_1t-(1/2+0.023)(1+t^2)>0$。该方法直接验证整段上的符号，见[复算结果](bernstein.json)。

### 9.2　全段曲线

将 $[0,1]$ 等分成 $256$ 个闭区间。每个区间上，把变量的常数项设为整个区间，一阶项设为 $1$，其余项为 $0$，按幂级数的加、乘、倒数和正平方根递推。第 $k$ 项包围该区间所有基点处的 $k$ 阶导数除以 $k!$。例如 $b^2=a,\ b_0>0$ 时有

$$
b_k=\left(a_k-\sum_{i=1}^{k-1}b_i b_{k-i}\right)/(2b_0).
$$

这里的 $a_k,b_k$ 仅表示级数系数。所有逆运算与平方根的正则性都在所在整格检查。所得全段下界如下。

| 被估计的量 | 严格大于 |
|---|---|
| $-\Gamma'_1$ | $0.01284$ |
| $-\Gamma'_2$ | $0.00602$ |
| $\det(\Gamma',\Gamma'')$ | $0.00000203$ |
| $(\Gamma-N(-\beta(z_\lambda)))\cdot j$ | $0.3608$ |
| $(\Gamma-L(D(\chi(z_\lambda))))\cdot k$ | $0.05181$ |

### 9.3　面积积分

先把第 2.2 节所有曲边换成弦，得到按顶点鞋带公式计算的有向多边形面积。每一段逆时针单位圆弧的修正为
$\arctan(\sin\alpha/(1+\cos\alpha))-\sin\alpha/2$，其中 $\alpha$ 是圆心角。由两个单位半径向量的行列式、内积得到正弦、余弦。反正切自变量在 $(0,1)$，取交错级数的前 $22$ 项，余项由下一项和零夹住。

设 $q(\lambda)=\det(\Gamma(\lambda),\Gamma'(\lambda))/2$。代数曲线的修正为
$\int_0^1 q(\lambda)\,d\lambda-\det(U,V)/2$。每个小区间在中心算至 $7$ 次泰勒多项式，奇次项对称积分为零。再在整格上用 $\Gamma$ 至 $9$ 阶的区间系数外包 $q^{(8)}/8!$。若区间半宽为 $l$，取其绝对值上界 $M$，则积分余量不超过 $2Ml^9/9$。所有小区间的余量上界之和小于 $1.11\times10^{-30}$。舍入误差另由区间运算包括在内。

| 组成 | 数值摘录，仅展示近似值 |
|---|---|
| 直边多边形 | $0.843745041539485215$ |
| 六条单位圆弧修正之和 | $0.000335485998879091$ |
| $\Gamma$ 修正 | $0.000000457898988128$ |

实际相加用的是完整区间。得到

$$
\begin{aligned}
0.844080985437352434592226835025130928850824801
&\le|\Omega|\\
&\le0.844080985437352434592226835027349441557260545\\
&<0.844080985437353 .
\end{aligned}
$$

结合第 8 节的全称覆盖论证即得候选定理。

### 9.4　独立的面积差校验

保持同一组 $a,b_0,c_0,\tan(\delta/2)$，先在 $\varepsilon=0$ 时用公开 v2 验证器算面积。记 $U_e$ 的旧位置为 $P_o$，新位置为 $P_n$，半径向量从 $P_o-Z$ 到 $P_n-Z$ 的有向小角为 $\alpha$。这次移动的总面积差恰为

$$
\frac12\det(P_n-P_o,T_e-P_o)+\frac12(\alpha-\sin\alpha).
$$

第一项是改变两条邻边的有向多边形面积差，第二项是被替换部分的有向单位圆弓形面积。这条复算路线给出略宽的区间，包含前一小节的完整结果。圆弓形项约为 $-1.52583\times10^{-11}$，三角形项约为 $-1.33624492\times10^{-7}$。两者均须保留。这项[复算](independent-area.json)只涉及面积，不代替对新下弦的覆盖证明。

### 9.5　不做面积积分的有理多边形版本

另取各段曲线两端的切线交点，用有理矩形向外包围这些交点和原有接合点，得到一个包含 $\Omega$ 的凸多边形。这个 [499 边形](polygon.json) 的精确面积为 $0.8440809897845414473363945<0.84408099$。它给出独立于面积积分的较弱上界。几何证明和整数复算方法见[有理多边形附录](POLYGON.md)。

## 资料和归属

- [Gibbs，2018](https://arxiv.org/abs/1810.10089)，六边形斜切和圆弧的背景。
- [Alex Gu，2026，固定版本 c9a9682](https://github.com/fireflySentinel-experiments/optimization-constants-llm-experiment/blob/c9a9682a9bdf9cbc73a839953d35ef35eee84a81/lebesgue-universal-cover/PROOF.md)，第 1 至 4 节所用选角、构造、配对和反射框架。保留[上游 MIT 声明](NOTICE.txt)。
- [Nakul Tiruviluamala，2026，固定版本 0591637](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_13b_v2)，第 3.2 节所用的上弦支撑线估计及第 9.4 节的面积基准。
- [Optimization Problems，C13b](https://teorth.github.io/optimizationproblems/constants/13b.html)，问题、公开界和独立审查状态。本文不主张优先权或精确最优性。
