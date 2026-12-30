# 归中后的下弦判据

本篇证明左右两支共用的一个终姿判据。它只用同一摆姿的支撑和接触点。下弦取主证明的 $E=E_*$，所需数值范围为
$$
                       .000279\le E\le.0004 .                          \tag{1}
$$

## 1　两端接触圆和法向次序

写 $J(x,y)=(-y,x)$，$R_\theta$ 为逆时针旋转，$r=\sqrt3/2$，$u=(1,0)$，$v=(1/2,r)$，$w=v-u$，$j=Jv$。$K$ 是等宽一紧凸体，$h$ 是其齐次支撑函数。令

$$
 \begin{gathered}
 a\in[.125310885334,.125310885335],\quad
 p=(p_x,-\gamma)=\frac{(1-4a^2,-4a)}{1+4a^2},\quad q=R_{\pi/3}p,\\
 e_f=(-r,-1/2),\quad f=(-r,1/2),\quad
 C_\sigma=rp_x+\gamma/2,\quad S_\sigma=p_x/2-r\gamma>0,\\
 P_f=f/(2C_\sigma),\qquad s_0=\sqrt{1-(1/2-(P_f)_x)^2}-(P_f)_y>.109,\\
 N(b)=-v/2+bj,\quad Z=(1/2,-a),\quad Z_b=-N(a),\quad Z_s=(1/2,-s_0).
 \end{gathered}
$$

$S$ 是关于 $v$ 轴的反射，$S_y$ 是纵轴反射。外法向
$n_C^+=p,\ n_E^+=-q,\ n_C^-=-Sp=-S_yq=S_\sigma Jf-C_\sigma f,\ n_E^-=S_y p=C_\sigma e_f-S_\sigma Je_f$。用 $C^\pm,E^\pm$ 表示相应方向的支撑减 $1/2$。取满足以下条件的任一摆姿

$$
 h(\pm u)=h(\pm w)=1/2,\qquad h(v)\le 1/2,\qquad C^+,E^+\le0 .       \tag{2}
$$

记等宽一体的真实 $u$ 接触为 $(1/2,d)$。仅由两条带可知整个试体在单位闭圆盘内，因四条切线围成的菱形最远顶点半径为一。等宽性又给 $h(n)=1-h(-n)\ge0$ 对所有单位向量成立，故原点在试体内。

令
$$
 \begin{aligned}
 h_0&=1/2-E-e_f\cdot Z,\quad j_0=\sqrt{1-h_0^2},\quad
 U_E=Z+h_0e_f-j_0Je_f,\\
 D&=Z_b-Z_s,\qquad T_e=(Z_b+Z_s)/2+\sqrt{|D|^{-2}-1/4}\,JD,\\
 N_U&=U_E-Z,\quad N_T=T_e-Z_b,\quad d_L=T_e-U_E,\quad n_L=-Jd_L .
 \end{aligned}
$$

由构造 $|N_U|=|N_T|=|T_e-Z_s|=1$。下弦行是 $h(n_L)\le n_L\cdot T_e$。区间核给出

$$
 \begin{gathered}
 (d_L)_x>.00044,\quad(d_L)_y<-.00992,\quad n_L\cdot T_e>0,\\
 -N_U\cdot d_L>.00036,\quad N_T\cdot d_L>.00453,\quad N_T\cdot Jq>.0165,\\
 (T_e-Z_s)\cdot(U_E-T_e)>.00010,\qquad
 (U_E)_y,(T_e)_y<-s_0 .
 \end{gathered}                                                       \tag{3}
$$

$N_U,n_L,N_T$ 均在第三象限。由 $\det(N_U,n_L)=-N_U\cdot d_L$、$\det(n_L,N_T)=N_T\cdot d_L$ 和 $\det(N_T,-q)=N_T\cdot Jq$，法向依逆时针次序为
$$
                      -u,\quad N_U,\quad n_L,\quad N_T,\quad -q .
$$
等宽一保证直径为一，因此每个体内点的闭单位圆盘都包含 $K$。从 $-u$ 到 $N_U$ 的圆弧切线均可用 $(1/2,d)$ 的单位圆。事实上 $p\cdot Z=1/2$，故 $C^+\le0$ 给 $d\ge-a$，弧法向纵坐标非正。从 $N_T$ 到 $-q$ 的切线均可用 $Z_b+tJq$ 的单位圆，其中此点取自试体内的直线 $q\cdot x=1/2$ 上。其存在性由 $E^+\le0$、等宽和原点在内得出。因 $q\cdot Z_b=v\cdot Z_b=1/2,\ v\cdot Jq=\gamma>0$，有 $t\le0$。该弧各法向与 $Jq$ 点积非负。

## 2　一个与选角无关的判据

在 (1)、(2) 下，若
$$
 \boxed{\qquad d\ge-s_0\quad\text{或}\quad E^-\le.0037
                \quad\text{或}\quad C^-\ge0,\qquad}                 \tag{4}
$$
则满足下弦。特别可用 $d\ge-.109$。这里不要求 $h(-v)\le1/2$。

反证。若试体有点 $X$ 违反下弦行，取 $z=\lambda X$ 落在弦线上。由 (3) 有 $0<\lambda<1$。上一节已经证明两端圆切线成立，所以由 $N_U\cdot d_L<0<N_T\cdot d_L$ 可知 $z\in[U_E,T_e]$。对试体中每个 $P$，由 $0,X$ 同在以 $P$ 为心的单位圆盘中并且相异，有 $|z-P|<1$。

先看投影。$n_E^-\cdot U_E$ 关于 $E$ 的导数为 $-C_\sigma+(h_0/j_0)S_\sigma<-.942$。在最右端 $.0004$，$n_E^-\cdot U_E-1/2>.00370665$，另外 $n_E^-\cdot T_e-1/2>.00801364$。于是 $E^->.0037$。

由 $|T_e-Z_s|=1$ 和 (3)，整条弦在以 $Z_s$ 为心的开单位圆盘外，且低于 $-s_0$。代 $P=(1/2,d)$ 得 $d<-s_0$。

最后，$h(-p)\ge1/2$。取 $-p$ 的真实支撑点
$P=P_f+\alpha f+\nu Jf$，因 $-p=C_\sigma f+S_\sigma Jf$，有 $\alpha C_\sigma+\nu S_\sigma\ge0$。令 $l=P_f-Z_s$，则 $|l|=1$ 且
$$
          l_y>0,\qquad l\cdot f>0,\qquad
          C_\sigma l\cdot Jf-S_\sigma l\cdot f>.123 .
$$
若 $\nu\ge0$，则 $l\cdot(P-P_f)\ge0$，从而
$l\cdot(P-(1/2,d))\ge1+(-s_0-d)l_y>1$，与直径矛盾。故 $\nu<0$，于是 $-n_C^-\cdot P=-p\cdot P-2S_\sigma\nu>-p\cdot P\ge1/2$。再用等宽性得 $C^-<0$。这与 (4) 的每一项都不相容。

## 3　有限核验

在本目录运行

    python -B -I -S -W error -X utf8 -u chord_last.py

[常数程序](chord_last.py) 使用 [整数区间运算](../../../area/ball_interval.py)。本文只用其中的 `geometry(A,E1)`。它把 $a$ 和 (1) 的整个区间一起代入，根号向外取整，动端投影的最小值用导数和最右端控制。代数恒等式由 §1–2 直接展开，程序的区间相交测试只作实现核对。下列下端与 (3)、(4) 所用常数比较，端点是有理数。

| 键 | 下端 |
|---|---:|
| `s0` | $>.109$ |
| `F_slope` | $>.123$ |
| `chord_x` | $>.00044$ |
| `left_cone` | $>.00036$ |
| `right_cone` | $>.00453$ |
| `T_tangent` | $>.0165$ |
| `outside` | $>.00010$ |
| `U_rate` | $>.942$ |
| `U_min` | $>.00370665$ |
| `T_min` | $>.00801364$ |

另取 `chord_y` 的上端 $<-.00992$。整份输出有 19 项和 9 个拒绝测试。本文使用的四个拒绝测试分别改变 $T_e$ 的交点支、$U_E$ 的圆弧支、$E$ 的上限和 $a$。其余关于角位移的数值不用于本判据。
