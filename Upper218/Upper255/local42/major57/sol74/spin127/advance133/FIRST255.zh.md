# 下弦的临界参数、正角与两种反射

## 1　目标与坐标

本篇与同目录的[初姿归约](CHORD-INITIAL.zh.md)合用。对任何等宽一紧凸体，我们从[主证明](../../../../../PROOF.zh.md)给出的第一个平衡角出发。若三类初姿之一可用，余下的上部、右弧等条件由[左支](LEFT255V.zh.md)和[右支](../../../../../uw28/right74/right90/RIGHT255V.zh.md)处理。若角度端点没有所需的严格异号，本篇证明仍可取得上述初姿之一，或选一个直接通过全部约束的反射姿态。

固定
$$
   a=.125310885334202342200325408937543146313652273124842738957858,
   \qquad r=\sqrt3/2,\quad\epsilon=\frac{.0001}{a+r/3},
   \quad\lambda=\frac{\epsilon}{2r}.
$$

本篇 $\epsilon$ 是检验直接姿态时用的较小参数。最终步长是 $e=.000255$，其倾斜参数为 $\epsilon_{255}=e/(a+r/3)$。写 $h_K(m)=\max_{x\in K}m\cdot x$，$R_\theta$ 表示正向旋转，角度用弧度，$J=R_{\pi/2}$，并记
$$
 \begin{gathered}
 u=(1,0),\qquad v=(1/2,r),\qquad w=v-u,\qquad j=Jv,\qquad k=-Jw,\\
 N(b)=-v/2+bj,\qquad L(c)=-w/2+ck,\qquad Z=(1/2,-a),\\
 \psi=2\arctan(2a),\qquad p=R_{-\psi}u,\qquad q=R_{\pi/3}p,\qquad n=2(v\cdot q)v-q=R_\psi v,\\
 e_0=(-r,-1/2),\qquad f=(-r,1/2),\qquad W=2ww^{\mathsf T}-I .
 \end{gathered}
$$
$W$ 是关于 $w$ 轴的反射，$e_0$ 是下弦的辅助单位向量，$n$ 是初姿归约的 $n_A^-$。在此篇中它们都不表示上部法向。定义
$$
      g_K(t)=h_K(R_tu)-h_K(R_tv)+h_K(R_tw)-1/2 .
$$
它与平移无关，由等宽条件有 $g_K(t+\pi/3)=-g_K(t)$，$g_{WK}(t)=g_K(-t)$。零点称平衡角。按该角旋转坐标，再令两轴归中，第三轴也归中。

本篇的 **直接姿态** 指满足下式的一个同余像 $K'$。记 $h'=h_{K'}$，$\beta=.005746$，$d_*$ 是主证明中附加斜面的参数，此处只要求 $0<d_*<.00515$，精确根见[附加斜面](../../../../../poly58/REACH255.zh.md)第 1 节。
$$
 \begin{gathered}
 h'(\pm u)=h'(\pm w)=1/2,\qquad h'(v),h'(p),h'(-q)\le1/2,\\
 h'(-v-\epsilon j)\le1/2+\epsilon r/3,\qquad
 h'(-q-\beta Jq)\le1/2+\beta(a-d_*),\\
                 d'>-.109,\qquad b'<.108,\qquad c'\le a .        \tag{F}
 \end{gathered}
$$
末行使用 $u,-v,-w$ 上的真实接触点 $(1/2,d'),-h'(-v)v+b'j,L(c')$。由等宽性，相反法向的接触点唯一且相差单位法向。这些条件适用于整个支撑表。事实上，用 $-2w=-v-2rj$ 的支撑 $1=1/2+2r^2/3$ 与上式的倾斜面作凸组合，得到 $\epsilon_{255}$ 的倾斜面。因 $.108<a-57e$，真实 $-v$ 接触点的单位圆给出以十片下包络为 $P$ 的整段右弧，$L(c')$ 的单位圆给出上部两组约束。七主面与 $d'>-.109$ 给下部三弧及下弦，详见左支第 1.3 节、右支第 2 节和[下弦判据](../../../../../uw28/right74/right90/LAST255.zh.md)第 2 节。

## 2　确定 $E_*,H_*,t_*,\theta_*$ 和 $\gamma$

本节方程先用实变量 $E,H,t$，所有根号均取非负根。确定临界根后，下弦为 $U_{E_*}T_e$。令

$$
\begin{aligned}
\mathcal X(X,Y)&=(X+Y)/2+J(Y-X)\sqrt{|Y-X|^{-2}-1/4},\\
R_0&=-f/(2p\cdot f),\qquad s_0=\sqrt{1-(1/2-(R_0)_1)^2}-(R_0)_2,\\
T_e&=\mathcal X((1/2,-s_0),-N(a)),\qquad m=1/2-E-e_0\cdot Z,\\
U_E&=Z+m e_0-\sqrt{1-m^2}\,Je_0 .
\end{aligned}
$$
下弦的参数化与初姿归约第 3 节一致。写
$$
\begin{aligned}
\Delta&=\frac{2E}{E+e_0\cdot T_e-1/2}(T_e-U_E),
 &\kappa&=\frac{(Je_0\cdot\Delta)^2}{4E},\\
B_c&=\frac{2(1-E)}{1-2E+\sqrt{1+4\kappa(1-E)}},
 &z(s)&=U_E+s\Delta,\\
f_1(s)&=z_2(s)+\sqrt{1-(1/2-z_1(s))^2},
 &D&=f_1(B_c),\\
R&=N(D),& P&=\mathcal X(U_E,R).
\end{aligned}
$$
$D$ 即初姿归约中的 $D_1$。以 $H$ 为待定的高度，记
$$
\begin{gathered}
 S_0=1/2+H-n\cdot R,\quad V_0=\sqrt{1-S_0^2},
 \quad J_0=S_0/V_0,\quad C_0=J_0(n\cdot j)-Jn\cdot j,\\
 Q=Jn\cdot R-V_0,\qquad Y=(1/2+H)n+QJn,\\
 T_1=1/2+w\cdot Y,\quad V_1=\sqrt{1-T_1^2},\quad
 c_0=k\cdot Y-V_1,\quad m_1=L(c_0)-Y .
\end{gathered}                                                       \tag{1}
$$
此时 $|Y-R|=|m_1|=1$。对任意角 $h$ 写 $B_h=R_h(-e_0),\ A_h=R_h Ju,\ F_h=R_h f$。
第一反射在角 $\gamma$ 对应的量为
$$
\begin{aligned}
\Pi(E,H,\gamma)
 &=1/2-\epsilon r/3+(B_\gamma-\epsilon JB_\gamma)\cdot P
      -(1-\lambda)A_\gamma\cdot Y+(1+\lambda)F_\gamma\cdot Z\\
 &=1/2-\epsilon r/3+M_0\cos\gamma+M_1\sin\gamma .
\end{aligned}
$$
即取角为零的系数向量，由点积给 $M_0$，把每一点积改为按同一顺序取行列式给 $M_1$，因为 $R_\gamma x\cdot y=(x\cdot y)\cos\gamma+\det(x,y)\sin\gamma$。两系数都负。令
$$
   M=\sqrt{M_0^2+M_1^2},\quad
   \Pi_0=1/2-\epsilon r/3-M,\qquad \tan(\gamma/2)=-M_1/(M-M_0).
$$
此角实现 $\Pi=\Pi_0$，因为 $(\cos\gamma,\sin\gamma)=-(M_0,M_1)/M$。

第二反射令 $t=\tan(\theta/2)$，$C=(1-t^2)/(1+t^2)$，$S=2t/(1+t^2)$，$\ell=1-C$。取
$$
 U_q=q_1+q_2/(2r),\quad D_q=q_2/r,\quad Z_q=U_q-D_q,\qquad d_0=-a .
$$
定义
$$
\begin{aligned}
\mathcal E(E,H,t)
  &=HC-(Q+U_q c_0-D_q d_0)S-(1+Z_q)\ell/2,\\
\mathcal T(E,H,t)
  &=\sqrt{1+\epsilon^2}-1-\epsilon(D+r/3)\\
  &\quad+[d_0-D-c_0+\epsilon(1/2+(c_0+d_0)/(2r))]S
         +[1/2+\epsilon(D+1/(2r))]\ell .
\end{aligned}
$$

**临界根。** $\mathcal F=(\Pi_0,\mathcal E,\mathcal T)=0$ 在以
$$
 x_0=\begin{pmatrix}
 .000294675103739018489922982450\\
 .000025929680750478264700855650\\
 .000276338238720363786920200219
 \end{pmatrix}
$$
为中心，各坐标半径均为 $10^{-23}$ 的闭立方体中恰有一根 $(E_*,H_*,t_*)$。取
$$
 B=\begin{pmatrix}
 .0887841&.2712669&.1734351\\
 -.0090789&.9968788&.6373567\\
 -.0164779&.0117658&6.7903844
 \end{pmatrix}.
$$
[根核](exact171.py) 在整个立方体上按四则运算与平方根的微分法则递推值和三个偏导的外包。所有被微分的根号都严格为正。计算给出
$$
 \|B\mathcal F(x_0)\|_\infty<10^{-25},
 \qquad \sup_x\|I-B D\mathcal F(x)\|_\infty<10^{-5}.
$$
矩阵范数取最大绝对行和。于是 $x\mapsto x-B\mathcal F(x)$ 把该闭立方体严格压入自身，是压缩映射。因 $B D\mathcal F(x_0)$ 可逆，$B$ 可逆，不动点即所求根。还得到
$$
  .052865428334900335<\tan(\gamma/2)<.052865428334900338 .
$$
后文均取该根及其对应的 $\gamma=\gamma_*$。本篇的 $H_*$ 是标量高度，$\gamma$ 是角度，左右支中另以 $\gamma$ 表示 $-p_y$。记 $\theta_*=2\arctan t_*$。特别地
$$
 \begin{gathered}
 .0002946751037390184899<E_*<.0002946751037390184900,\\
 .0000259296807504782646<H_*<.0000259296807504782648,\qquad
 .0002763382387203637868<t_*<.0002763382387203637870.
 \end{gathered}
$$
式 (1) 的 $Y,Q,J_0,C_0,c_0$ 都依赖 $H$。后文用 $H=0$ 时写作 $Y_m,q_m,J_m,C_m,c_m$，而无下标 $m$ 时均取 $H=H_*$。本篇的 $c_0$ 仅为下部比较值，与初姿归约中用于上部的临界接触坐标分别记账。

## 3　从双下弦得到的正角引理

### 3.1　可用的接触与角域

令 $K,WK$ 构成[初姿归约](CHORD-INITIAL.zh.md)第 1 节的双下弦。两体均六向归中，满足 $p,-q$ 两面，上述 $n$ 支撑都至少为 $1/2$，并各沿射线从下弦越出。六向归中给 $K$ 和 $WK$ 都含于半径 $1/\sqrt3$ 的同心圆，由等宽性都包含半径 $1-1/\sqrt3$ 的同心圆。故各条越界射线与弦的交点仍在相应体内。写
$$
 x=z(s)\in K,\qquad z(t)\in WK,\qquad
 Z_d=(1/2,d)\in K,\quad N(b),L(c)\in K .
$$
此处 $s,t$ 是两个弦交点参数。取 $g=g_K$。由初姿归约第 3 节，或展开 $|z(s)-Wz(t)|^2\le1$ 后在 $(0,B_c)$ 与 $(B_c,0)$ 取切线，得到
$$
 \begin{aligned}
 d_c&=\frac{1-2\kappa B_c-2E_*(1-B_c)}{1+2\kappa B_c-2E_*(1-B_c)},\\
 0&\le s,t\le B_c,\qquad t\le B_c-d_cs,\quad s\le B_c-d_ct,\\
 -a&\le d\le f_1(s),\qquad -a\le b\le f_1(t)\le f_1(B_c-d_cs)\le D .
 \end{aligned}                                                    \tag{A}
$$
末行用 $W N(b)=(1/2,b)$、两手的 $p$ 主面和两次单位距离。$f_1(0)=-a$，$f_1$ 为凹函数且 $f_1'(B_c)>0$。数值范围为
$$
 .99540<d_c<.99541,\quad -.12021<D<-.12020,\quad
 .06048<q_m<.06049,\quad 5.90<C_m<5.91 .
$$
初姿归约第 2、3 节还给出一个会重复使用的推论。任意平衡角重新归中后，若三个接触坐标中至少两个的绝对值小于 $.115$，必有第三类初姿。因为若其所有六边形对称像都未装入初框，则有双上弦或双下弦。前者要求有两个坐标大于等于 $a$，后者由 (A) 要求两个坐标不超过 $D$。两者都与绝对值条件矛盾，且这些绝对值经六边形对称只作排列。

令
$$
 \xi=\gamma+\psi-\pi/6,\qquad\tau=\pi/6-\gamma .
$$
则
$$
       0<\theta_*<\xi<\delta<\gamma<2\gamma<\tau<\psi<\pi/6 .
$$
$\delta$ 是初姿归约中的顶部临界角，$\tan(\delta/2)\in(.049,.05)$。这里 $2\gamma<\tau$ 也可由 $3\cdot.106<\pi/6$ 得到。上述顺序在[双反射核](switch171b.py)的几何检查和初姿核中用半角量、点积及行列式验证。

### 3.2　如果 $[\xi,\tau]$ 有根

**正角引理。** 若 $g$ 在 $[\xi,\tau]$ 上有零点，就取得第三类初姿。本引理只用双下弦条件，无需某个端点已有给定的符号。

简写 $h=h_K$。写 $u_\theta=R_\theta u,\ v_\theta=R_\theta v,\ w_\theta=R_\theta w$，定义
$$
 D_u(\theta)=h(-u_\theta)+u_\theta\cdot x,\qquad
 D_v(\theta)=h(-v_\theta)+v_\theta\cdot N(b).
$$
因为 $x,N(b)\in K$，两者非负。它们分别是 $x-K,N(b)-K$ 的支撑函数值。令
$$
   r_0=x_1+1/2,\qquad r_1=2E_*,\qquad r_2=(a+b)\sin\psi .
$$
由两条对边归中，$D_u(0)=r_0,\ D_v(0)=0$。又有
$$
               D_u(\pi/6)\le r_1,\qquad D_v(\psi)\le r_2 .         \tag{B}
$$
前一式用 $u_{\pi/6}=-e_0$ 及 $Wz(t)\in K$。事实上 $h(e_0)\le1+e_0\cdot Wz(t)=1-e_0\cdot z(t)$，所以 $D_u(\pi/6)\le 2E_*(1-s-t)$。后一式用 $v_\psi=n,\ h(n)\ge1/2,\ n\cdot N(-a)=-1/2,\ n\cdot j=\sin\psi$。

对 $0<\theta<\psi$，记 $c_\theta=\cos\theta,\ s_\theta=\sin\theta$，由支撑次线性和 (B) 得
$$
 \begin{aligned}
 0\le D_u(\theta)&\le2(r_0\sin(\pi/6-\theta)+r_1s_\theta),\\
 0\le D_v(\theta)&\le r_2s_\theta/\sin\psi .
 \end{aligned}                                                        \tag{C}
$$
令 $f_u=h(u_\theta)-1/2,\ f_v=h(v_\theta)-1/2$，则等宽性给出
$$
 f_u=(1-c_\theta)/2+r_0c_\theta+x_2 s_\theta-D_u(\theta),\qquad
 f_v=(1-c_\theta)/2+b s_\theta-D_v(\theta).                            \tag{D}
$$
特别地，消去 $b$ 后有 $f_u-f_v\le r_0+(x_2+a)s_\theta$。

若 $D(\alpha)$ 是含原点的凸体的可微支撑函数，且 $D(0)\le a_0,\ D(t_0)\le a_1,\ 0<t_0<\pi/2$，则
$$
       -a_0/\sin\theta\le D'(\theta)\le a_1/\sin(t_0-\theta)
             \quad (0<\theta<t_0).
$$
把接触点 $D(\theta)n_\theta+D'(\theta)Jn_\theta$ 投到两个端方向即得。此说法在角度起点任意旋转后仍成立。于是
$$
  -r_0/s_\theta\le D_u'(\theta)\le r_1/\sin(\pi/6-\theta),
   \qquad 0\le D_v'(\theta)\le r_2/\sin(\psi-\theta).                 \tag{E}
$$
在平衡角归中，消去平移前的两项切坐标是 (D) 的导数。归中移去的向量在 $u_\theta,v_\theta$ 上的投影为 $f_u,f_v$，故归中后两项为
$$
 \begin{aligned}
 d_\theta&=-x_1s_\theta+x_2c_\theta-D_u'(\theta)-(2f_v-f_u)/(2r),\\
 b_\theta&=s_\theta/2+bc_\theta-D_v'(\theta)-(f_v-2f_u)/(2r).
 \end{aligned}
$$

这里可微来自单位法向上接触点的唯一性，也可由支撑夹在两端接触点的投影之间直接取极限。把闭区间
$$
  \tan(\theta/2)\in\left[\frac{\sin\xi}{1+\cos\xi},\frac{\sin\tau}{1+\cos\tau}\right]
$$
等分为 36 个闭格，以 $s\in[0,B_c],\ b\in[-a,D]$ 代入 (B) 至 (E)。核中将 $r_2$ 的上界取为 $(a+D)\sin\psi$，并未预设两个交点接近极端位置。各格并起来得
$$
           -.097<d_\theta<.090,\qquad -.102<b_\theta<.090.
$$
因此第 3.1 节的推论可用。以下若已取得该角域的零点就不必继续。

## 4　第一反射的接触坐标

### 4.1　三次单位距离比较

现在 $h$ 表示角偏差，支撑写 $h_K$。固定 $h\in[\gamma-\theta_*,\gamma]$，取 $B=B_h,\ A=A_h,\ F=F_h$。假设
$$
 g_h=g_K(\pi/6+h)=h_K(B)-h_K(A)+h_K(F)-1/2\ge0 .
$$
令 $x=d+a,\ y=D-b$，都非负。第 3 节的下弦交点此后直接写 $z(s)$，以免与标量 $x$ 混淆。用 $z_n,z_A,z_B,z_F$ 表示 $K$ 在相应单位法向的接触点。在第 4 至 6 节中，$p_1,p_2$ 为两条单位向量，与直角坐标 $p_x,p_y$ 不同。实际高度为 $H'=h_K(n)-1/2\ge0$。

由 $|z_n-N(b)|\le1$，
$$
 Jn\cdot z_n\ \ge\ Jn\cdot N(b)
        -\sqrt{1-(1/2+H'-n\cdot N(b))^2}
       \ \ge\ q_m+C_m y+J_m H' .                                      \tag{G}
$$
第二步是关于 $(b,H')$ 的凸函数在 $(D,0)$ 的切平面。设 $p_1=P-U_{E_*},\ p_2=P-R$。这两向量均为单位向量，按行列式分解
$$
 B=\alpha p_1+\mu p_2,\qquad
 \alpha=\det(B,p_2)/\det(p_1,p_2),\qquad
 \mu=\det(p_1,B)/\det(p_1,p_2).
$$
有 $\alpha,\mu,F_2,A\cdot n,A\cdot Jn>0$，$p_1\cdot\Delta,\ p_2\cdot j<0$。于是
$$
 \begin{aligned}
 h_K(A)&\ge A\cdot z_n\ge A\cdot Y_m+C_m(A\cdot Jn)y ,\\
 h_K(B)&\le B\cdot P+\alpha s\,p_1\cdot\Delta-\mu(p_2\cdot j)y ,\\
 h_K(F)&\le 1+F\cdot Z+F_2 x .
 \end{aligned}                                                        \tag{H}
$$
第二行对 $p_1,p_2$ 分别用以 $z(s),N(b)$ 为心的单位圆，第三行用以 $Z_d$ 为心的单位圆。依次记第一行左端减最右端为 $\ell_A$，第二、三行右端减左端为 $\ell_B,\ell_F$。设
$$
 \begin{aligned}
 L&=B\cdot P+F\cdot Z-A\cdot Y_m+1/2,\quad X=\alpha p_1\cdot\Delta<0,\\
 C_A&=C_m(A\cdot Jn)+\mu(p_2\cdot j)>0,\\
 F_0(s)&=L+Xs+F_2(f_1(s)+a)-C_A[D-f_1(B_c-d_cs)].
 \end{aligned}
$$
由 (A) 有
$$
 0\le g_h+\ell_A+\ell_B+\ell_F
    =L+Xs+F_2x-C_Ay\le F_0(s).
$$
$F_0$ 凹且 $F_0'(0)=X+F_2 f_1'(0)-C_A f_1'(B_c)d_c$。在整个 $h$ 区间上，
$$
 0<L<.000168,\qquad -F_0'(0)>.000336,\qquad
                  F_0(.21)<-.0000087 .
$$
核算时令 $\nu=\gamma-h$，用
$$
 L(h)=1/2+(L(\gamma)-1/2)\cos\nu-
   [JB_\gamma\cdot P+JF_\gamma\cdot Z-JA_\gamma\cdot Y_m]\sin\nu .
$$
故每一项 $\ell_A,\ell_B,\ell_F$ 都至多为 $L$，且
$$
 0\le s<s_m=.21,\qquad x\le D_m=f_1(s_m)+a<.00145,\qquad
 y\le B_m=(L+F_2D_m)/C_A<.00096 .                                  \tag{I}
$$

### 4.2　归中后的三个真实接触点

设 $\Phi(x)=(-A\cdot x,JA\cdot x)$。它把 $-A,-B,F$ 分别送至 $u,v,w$。设
$$
 s_A=h_K(A)-1/2,\quad s_F=h_K(F)-1/2,\qquad
    o=(s_A,(s_A/2-s_F)/r),\qquad K_\Phi=\Phi K+o .
$$
由等宽性、$v=u+w$ 及 $g_h$ 的定义，$K_\Phi$ 的支撑 $h'$ 满足
$$
    h'(\pm u)=h'(\pm w)=1/2,\qquad h'(v)=1/2-g_h,\qquad h'(-v)=1/2+g_h .
$$
两条带给出 $|z|\le1$ 对所有 $z\in K_\Phi$ 成立，因为 $|z_1|\le1/2,\ |z_2|\le r$。把 $s_A,s_F$ 换成 $A\cdot Y_m-1/2,F\cdot Z+1/2$ 得参考平移 $o_*$。由 (H)、(I) 及 $g_h\ge0$ 得两者误差的绝对值分别不超过
$$
     R_A=L+F_2D_m-\mu (p_2\cdot j)B_m,\qquad
     R_F=F_2D_m+L .
$$
这里 $p_2\cdot j<0$。因而
$$
    |o-o_*|\le S_o=\sqrt{R_A^2+(R_F+R_A/2)^2/r^2}<.0015 .
$$
记 $P_*(z)=\Phi z+o_*$。$K_\Phi$ 在 $-v,-w,u$ 上的三个真实接触点写成
$$
      -(1/2+g_h)v+b'j,\quad -w/2+c'k,\quad (1/2,d').
$$
将分别证明
$$
                 .05<b'<.108,\qquad -.115<c'<-.05,\qquad d'>-.03,\qquad h'(q)>.51 .         \tag{2}
$$

**沿 $-v$ 的点。** 它是 $\Phi z_B+o$。由 $|z_B-z(s)|\le1$ 和 $|p_1|=1$，有
$$
 \frac12|z_B-P-s\Delta|^2
   \le s\,p_1\cdot\Delta-p_1\cdot(z_B-P).
$$
右边乘 $\alpha$ 后至多为 $\ell_B$，另一项用 $p_2$ 进行的比较同样非负。因此
$$
     |b'-j\cdot P_*(P)|\le\sqrt{2L/\alpha}+s_m|\Delta|+S_o .
$$

**沿 $-w$ 的点。** 它是 $\Phi(z_F-F)+o$。同理由 $|z_F-Z_d|\le1$ 有 $|z_F-F-Z_d|^2\le2\ell_F$。故
$$
      |c'-k\cdot P_*(Z)|\le \sqrt{2L}+D_m+S_o .
$$

**沿 $u$ 的点。** 其纵坐标等于 $\Phi z_A+o$ 的纵坐标。由 $|z_A-A-z_n|\le1$，
$$
 |z_A-z_n|^2\le 2 A\cdot(z_A-z_n)\le2\ell_A .
$$
由 (G)，$z_n-Y_m$ 在 $n,Jn$ 上的投影都非负。由 (H) 第一行扣除 $C_m(A\cdot Jn)y$ 后的余量可知沿 $n$ 的分量至多为 $L/(A\cdot n)$。因 $JA\cdot Jn=A\cdot n>0$，沿 $Jn$ 的非负分量只会提高纵坐标，因此
$$
 d'\ge P_*(Y_m)_2-\sqrt{2L}-S_o-\frac{L}{A\cdot n}.
$$
最后 $\Phi N(b)+o\in K_\Phi$，所以 $h'(q)\ge q\cdot P_*(R)-B_m-S_o$。在上述各界中保留 (I) 的区间量计算，得 (2)。若 $g_h=0$，这是六向归中的摆姿，$b',c'$ 已满足第 3.1 节的绝对值条件，得到第三类初姿。

### 4.3　固定角的斜面与正号

以下只考虑 $h=\gamma$。此处 $r_0=z_1(s)+1/2$，用 $0\le s\le .21$，$r_1=2E_*$ 和 $b\le D$。原摆姿满足 $h_K(p)\le1/2$。取 $z_{-p}$ 为其 $-p$ 接触点，则
$$
     -p\cdot z_{-p}\ge1/2,\qquad
     Jp\cdot z_{-p}\ge a-\sqrt{2(-p_y)D_m}.
$$
第二式用 $|z_{-p}-Z_d+p|\le\sqrt{2(-p_y)D_m}$ 和 $Jp\cdot Z_d=a+p_x(d+a)\ge a$，其中 $Z_d=(1/2,d)$。现在只用它在一个固定方向的投影。写 $w_{\tau}=-c_*p+s_*Jp$，$c_*,s_*>0$。由 (C)、(D) 有
$$
 \begin{aligned}
 g_K(\tau)\ \ge\ &
 r_0c_{\tau}+(z_2(s)-b)s_{\tau}
 -2\big(r_0\sin(\pi/6-\tau)+r_1s_{\tau}\big)\\
 &+(c_*-1)/2+s_*(a-\sqrt{2(-p_y)D_m})>.00150 .
 \end{aligned}
$$
因此若正角引理的区间中没有根，$g$ 在 $[\xi,\tau]$ 上恒正。由 $\Phi^\mathsf{T}p=-w_\xi$ 及 (D) 后的支撑差界，
$$
 h_{K_\Phi}(p)-1/2\le p\cdot o_*+|o-o_*|+r_0+(z_2(s)+a)\sin\xi
                   <-.00113 .
$$
由等宽性，(2) 还给 $h_{K_\Phi}(-q)<.49$，故 $h_{K_\Phi}(-q-\beta Jq)<.49+\beta<.5$，这里利用两条带给出的单位外接圆。$K_\Phi$ 的 $v$ 支撑为 $1/2-g_h$。因此只要倾斜主面通过，便有 (F)。

保留一个关于原体接触参数 $c$ 的后果。由 $L(c)\in K$，
$$
 h_K(w_\xi)-1/2\le(1-\cos\xi)/2-c\sin\xi .
$$
结合 $g(\xi)>0$ 与 (D) 后的支撑差界，得到
$$
       c<z_2(s)+a+\frac{r_0+(1-\cos\xi)/2}{\sin\xi}<.012 .
$$

以下只考虑 $h=\gamma$ 且第一反射违反倾斜面的情况。第 7 节说明在需要第二次反射时，一定还有以下条件
$$
       g(-\vartheta)\le0\quad\text{对某一 } \vartheta\in[\theta_*,\gamma].\tag{3}
$$

## 5　把第一反射的失败转成高度的严格不等式

以下 $Y,Q,C_0,J_0,T_1,V_1,c_0,m_1$ 都取自 (1) 的 $H=H_*$。写实际高度 $H'=h_K(n)-1/2\ge0$，记
$$
                     \Delta_H=H_*-H' .
$$
对实际 $n$ 接触点 $z_n$，用 $|z_n-N(b)|\le1$。将 (G) 中的凸函数改在 $(D,H_*)$ 取切平面，则
$$
      Jn\cdot z_n\ge Q+C_0 y-J_0\Delta_H,\qquad
      n\cdot(z_n-Y)=-\Delta_H .                                     \tag{4}
$$
$A_\gamma$ 在 $n,Jn$ 上的投影都正，所以
$$
  h_K(A_\gamma)\ge A_\gamma\cdot Y+C_0(A_\gamma\cdot Jn)y
                   -(A_\gamma\cdot n+J_0A_\gamma\cdot Jn)\Delta_H .
$$

令 $p_1=P-U_{E_*}$，$p_2=P-R$，并写
$$
\begin{gathered}
 B_\gamma-\epsilon JB_\gamma=\alpha p_1+\nu p_2,\qquad \alpha,\nu>0,\\
 C_\epsilon=(1-\lambda)C_0(A_\gamma\cdot Jn)+\nu p_2\cdot j>.814,\\
 H_\epsilon=(1-\lambda)(A_\gamma\cdot n+J_0 A_\gamma\cdot Jn)>2.98 .
\end{gathered}
$$
如 (H)，$z(s)$ 和 $N(b)$ 的单位圆分别控制 $p_1,p_2$，而 $(1/2,d)$ 控制 $F_\gamma$。
因 $\Phi^\mathsf T(-v-\epsilon j)=B_\gamma-\epsilon JB_\gamma$，$( -v-\epsilon j)\cdot o=-(1-\lambda)s_A+(1+\lambda)s_F$，由倾斜面失败及临界等式 $\Pi=0$，有
$$
\begin{aligned}
 0
 &<h_{K_\Phi}(-v-\epsilon j)-1/2-\epsilon r/3\\
 &\le \Pi+\alpha(p_1\cdot\Delta)s+(1+\lambda)(F_\gamma)_2 x
              -C_\epsilon y+H_\epsilon\Delta_H\\
 &\le -M_\epsilon s+H_\epsilon\Delta_H,\\
 M_\epsilon
 &=-\alpha(p_1\cdot\Delta)-(1+\lambda)(F_\gamma)_2 f_1'(0)
          +C_\epsilon f_1'(B_c)d_c>.000370 .
\end{aligned}
$$
最后一步由 $f_1$ 的凹性给出的两端切线
$$
       0\le x\le f_1'(0)s,\qquad
       y\ge f_1'(B_c)d_c s,\qquad f_1'(0)<2.1 f_1'(B_c)d_c .
$$
故
$$
           0<\Delta_H\le H_*<.000026,\qquad x\le 2.1 y.             \tag{5}
$$

令
$$
       \chi(y)=k\cdot y-\sqrt{1-(1/2+w\cdot y)^2} .
$$
由 $|z_n-L(c)|\le1$，有 $c\ge\chi(z_n)$。该函数凸，在 $Y_m$ 的梯度
$$
 k+\frac{1/2+w\cdot Y_m}{\sqrt{1-(1/2+w\cdot Y_m)^2}}\,w
$$
与 $n,Jn$ 的内积均正。(G) 使 $z_n-Y_m$ 在这两轴上的分量均非负，故
$$
               c\ge\chi(z_n)\ge\chi(Y_m)>-.078865 .
$$
结合第 4.3 节，此后有 $-.079<c<.012$ 及 $Jn\cdot z_n\ge q_m>.06045$。

## 6　第二反射

选择依赖实际高度的角
$$
            t_s=t_*-\Delta_H/2,\qquad \theta_s=2\arctan t_s .
$$
由 (5) 得 $0<\theta_s<\theta_*$。若 $g(-\theta_s)\le0$，取短角 $\theta=\theta_s$。若 $g(-\theta_s)>0$，由 (3) 取根角 $\theta\in(\theta_s,\vartheta]$，使 $g(-\theta)=0$。两种情况都取
$$
 f_i=h_K(R_{-\theta}i)-1/2\quad(i=u,v,w),\qquad
 K_f=R_{-\theta} S_f K+T,\qquad T=(f_w,(f_u+f_w/2)/r) .
$$
这里 $S_f$ 是以 $f$ 为轴的反射。此处 $S=\sin\theta, C=\cos\theta, \ell=1-C$。因 $S_f$ 依次把 $u,v,w$ 送到 $-w,-v,-u$，等宽性给
$$
 h_{K_f}(\pm u)=h_{K_f}(\pm w)=1/2,\qquad
 h_{K_f}(v)=1/2+g(-\theta)\le1/2,\qquad f_w\le f_v-f_u .
$$
根角时最后两项均为等号。在三个轴上，以原来两端的接触点作投影和单位圆心，得
$$
      |f_u+dS|,\quad |f_v+bS|,\quad |f_w-cS|\ \le \ell/2 .
                                                                    \tag{J}
$$
由此
$$
 |T|\le\sqrt{F_w^2+(F_u+F_w/2)^2/r^2}<.02727,\quad
 F_w=.079\sin\gamma+(1-\cos\gamma)/2,\quad
 F_u=a\sin\gamma+(1-\cos\gamma)/2.
$$

记 $U_q=q_1+q_2/(2r)$，$D_q=q_2/r$，$Z_q=U_q-D_q$。直接化简有
$$
 q\cdot T=U_q f_w+D_q f_u,\qquad
 p\cdot T=D_q f_w-Z_q f_u .
$$
三个系数均正。又 $S_fR_\theta(-q)=R_{-\theta} n$。

### 6.1　两个正锥

先核短角。由 (1) 的单位向量分解，
$$
\begin{aligned}
 R_{-\theta} n&=(C-J_0 S)n+(S/V_0)(Y-R),\\
 -R_{-\theta} w&=(C-S T_1/V_1)(-w)+(S/V_1)m_1 .
\end{aligned}                                                       \tag{6}
$$
两行系数均正，因 $Y-R=S_0 n-V_0 Jn$ 且 $m_1=-T_1 w-V_1 k$。第一行用 $h_K(n)=1/2+H'$ 和以 $N(b)$ 为心的单位圆，得到
$$
 h_K(R_{-\theta}n)-1/2
 \le H_* C-QS-\ell/2-(C-J_0 S)\Delta_H-C_0 S y .                    \tag{7}
$$
具体地，$h_K(Y-R)\le 1+(Y-R)\cdot N(b)=(Y-R)\cdot Y-V_0 C_0 y$。

第二行用 $h_K(-w)=1/2$ 和以实际接触点 $z_n$ 为心的单位圆，有
$$
  h_K(m_1)\le 1+m_1\cdot z_n=m_1\cdot L(c_0)+m_1\cdot(z_n-Y).
$$
记
$$
 G=-m_1/V_1=k+(T_1/V_1)w,\quad
 K_H=G\cdot n+J_0 G\cdot Jn,\qquad K_b=C_0 G\cdot Jn.
$$
核给 $G\cdot n,G\cdot Jn>0$，$K_H<16.2,\ K_b>5.27$。用等宽性及 (4) 得
$$
 \begin{aligned}
 f_w&=\tfrac12-h_K(-R_{-\theta}w)\\
 &\ge c_0S+\ell/2+S G\cdot(z_n-Y)
 \ge c_0S+\ell/2+S(K_b y-K_H\Delta_H).                              \tag{8}
 \end{aligned}
$$
这里有正的 $\ell/2$，来自 $-w$ 的精确主面。另有 $f_u\ge-d S-\ell/2$，只需沿 $R_{-\theta}u$ 投影 $(1/2,d)$。

### 6.2　同一短角的两条支撑

由 $q\cdot T=U_q f_w+D_q f_u$ 和 (7)、(8)，
$$
\begin{aligned}
 h_{K_f}(-q)-1/2
 &\le\mathcal E(E_*,H_*,t_s)-[C-S(J_0+U_q K_H)]\Delta_H\\
 &\quad+S[D_q x-(C_0+U_q K_b)y].
\end{aligned}                                                       \tag{9}
$$
倾斜面逆拉的方向为 $(C-\epsilon S)v-(S+\epsilon C)j$。由以 $N(b)$ 为心的单位圆、$(-v-\epsilon j)\cdot T=-(1+\lambda)f_u-(1-\lambda)f_w$ 和 (8)，有
$$
\begin{aligned}
 h_{K_f}(-v-\epsilon j)-1/2-\epsilon r/3
 &\le\mathcal T(E_*,H_*,t_s)+S(1-\lambda)K_H\Delta_H\\
 &\quad +S[(1+\lambda)x+(1+\epsilon C/S-(1-\lambda)K_b)y].
\end{aligned}                                                       \tag{10}
$$
在 $t\in[t_*-H_*/2,t_*]$ 上有 $.000526<S<.000553$。双反射核对整段给出
$$
\begin{aligned}
 |\partial_t\mathcal E|&<.10, &\partial_t\mathcal T&>.14,\\
 C-S(J_0+U_q K_H)&>.98, &S(1-\lambda)K_H&<.009,\\
 C_0+U_q K_b-2.1D_q&>10, &
 (1-\lambda)K_b-1-\epsilon C/S-2.1(1+\lambda)&>1.7 .
\end{aligned}
$$
由 $x\le2.1y$，(9)、(10) 的末行各非正。由两个临界等式及 $t_*-t_s=\Delta_H/2$，(9) 右侧至多 $(.05-.98)\Delta_H$，(10) 右侧至多 $(-.07+.009)\Delta_H$。因 (5)，同一短角已严格通过。

### 6.3　短角的附加斜切

短角的逆拉为
$$
   R_{-\theta}(n-\beta Jn)=(C-\beta S)n-(S+\beta C)Jn.
$$
这里用了反射使 $J$ 的方向反转。在 (6) 第一行将 $C,S$ 分别换为 $C-\beta S,S+\beta C$，两项系数仍非负。事实上 $J_0<14.5$，$C>.99999$，$S<.000553$。重复 (7) 后，在 (9) 右边只多
$$
 \beta[-S(1/2+H')-C(Q+C_0y-J_0\Delta_H)-Jq\cdot T] .
$$
$Q-J_0H_*>0$，且本节初给 $|T|<.03$，所以该项不超过 $.03\beta\le\beta(a-d_*)$。这里对附加法向也用同一正锥，没有把 (7) 当作另一颗单位圆。

### 6.4　两个角共用的比较

$p\cdot T$ 的公式配合 $f_w\le f_v-f_u$，给
$$
 p\cdot T\le D_q f_v-U_q f_u
 \le S\,[D_q a+U_q(-a+.00145)+(U_q+D_q)\tan(\gamma/2)/2]<0.
$$
令 $\sigma=\pi/6-\psi$，则 $S_fR_\theta p=R_{-2\sigma-\theta}p$。
如第 4.3 节，用 $Z_d=(1/2,d)$ 的单位圆和 $h_K(-p)\ge1/2$，真实 $-p$ 接触点 $P$ 满足
$$
         Jp\cdot P\ge a-\sqrt{2(-p_y)\cdot.00145}>.088 .
$$
故置 $\alpha=2\sigma+\theta$，由以 $P$ 为心的单位圆得
$$
       h_{K_f}(p)-1/2\le(1-\cos\alpha)/2-(Jp\cdot P)\sin\alpha+p\cdot T<0 .
$$
最后一步核对 $\tan((2\sigma+\gamma)/2)/2<a-\sqrt{2(-p_y)\cdot.00145}$。

再看 $-w$。设 $P$ 是 $K$ 沿 $u_{-\theta}=R_{-\theta}u$ 的接触点，逆拉后有
$$
 c'=-Ju_{-\theta}\cdot P+k\cdot T,\qquad
 k\cdot T=(2f_w+f_u)/(2r)\le(2f_v-f_u)/(2r).
$$
又 $p=\cos(\psi-\theta)u_{-\theta}-\sin(\psi-\theta)Ju_{-\theta}$。用 $p\cdot P\le1/2$ 和 $f_u\ge-dS-\ell/2$ 得
$$
 \begin{aligned}
 -Ju_{-\theta}\cdot P
   &\le\frac{1/2-(1/2+f_u)\cos(\psi-\theta)}{\sin(\psi-\theta)}\\
   &\le a C-S/2+(d+a)S\cot(\psi-\theta).
 \end{aligned}
$$
这是以 $Z=(1/2,-a)$ 满足 $p\cdot Z=1/2$ 作比较得到的。故
$$
 c'\le a C-S/2+
  S\left[.00145\cot(\psi-\gamma)+
       \frac{a+.00145+3\tan(\gamma/2)/2}{2r}\right]\le a ,
$$
方括号小于 $.123$。

转前的 $S_fK$ 已在正六边形内归中，$u,-v$ 两接触坐标为 $-c,b$。对任一这样的支撑函数 $h$，$1-1/\sqrt3\le h\le1/\sqrt3$。令 $P_\phi$ 为单位方向 $n_\phi$ 上的接触点，两次用对面接触点的单位圆即得
$$
 |P_\alpha-P_\beta|^2\le(P_\alpha-P_\beta)\cdot(n_\alpha-n_\beta).
$$
故接触点为角度的 Lipschitz 函数。由支撑不等式 $n_\phi\cdot(P_{\phi+t}-P_\phi)\le0$，对几乎处处存在的导数有 $P'_\phi=\rho Jn_\phi$。上式给 $\rho^2\le\rho$。于是 $h'=Jn_\phi\cdot P_\phi$ 绝对连续，$h''=\rho-h$ 几乎处处成立，故 $|h''|\le1/\sqrt3$。转后加平移，两项切坐标的变动分别不超过
$$
 \frac{2\tan(\gamma/2)}{2r}+.02727<.089 .
$$
由 $c<.012,\ -a\le b\le D$ 得 $d'>-.109$，$-.22<b'<0$。

### 6.5　根角下的其余约束

根角时六向均归中，由 $N(b')+v$ 的单位圆及 $b'>-.22$，
$$
       h_{K_f}(-v-\epsilon j)\le 1/2+\epsilon^2/2-\epsilon b'
                               <1/2+\epsilon r/3 .
$$
$q\cdot T=U_q f_v-Z_q f_u$，以 $z_n-n$ 为圆心得
$$
\begin{aligned}
 h_{K_f}(-q)-1/2
 &\le H'-.06045 S+\ell/2-q\cdot T\\
 &\le .000026-\frac{2t_{\min}}{1+t_{\min}^2}
 \left[.06045-U_q D-Z_q a-\frac{1+U_q+Z_q}{2}\tan(\gamma/2)\right]\\
 &<-5.39\cdot10^{-6},\qquad t_{\min}=t_*-H_*/2.
\end{aligned}
$$
首项用 $H'\cos\theta\le H'$，括号为正。对额外 $-\beta Jq$，同一圆心的附加代价至多 $\beta[S/2-.06045C+|T|+\beta/2]$，由 $\gamma<.106$ 和 $\beta<.006$，又至多为
$$
 \beta[.106/2-.06045(1-.106^2/2)+.03+.006/2]<.028\beta
$$
当 $\beta>0$ 时成立。故根角也有 $h_{K_f}(-q-\beta Jq)\le1/2+\beta(a-d_*)$。

综上，第二反射选定的同一个姿态通过 (F)。

## 7　两次双下弦怎样衔接

用主证明第 1.2 节取得首角，并归中。若有六边形对称像已在初框 $\Omega_*$ 中，乘积条件在对称下保持，故取得第一类初姿。

按初姿归约第 1、2 节，若第一角的归中姿态以及全部对称像都未装入初姿归约的初框 $\Omega_*$，一定得到双下弦。此时 $g(-\delta)g(\delta)\le0$。先看其两端符号。由于 $g_{WK}(\pi/6+t)=-g_K(\pi/6-t)$，交换两手既保留乘积，也保留下文的严格变号次序。

**第一次。** 若有 $g(\pi/6+\gamma)\ge0$，或 $g(\pi/6-\gamma)\le0$，按需交换 $K,WK$，使第一种不等式成立。交换后仍有 $g(-\delta)g(\delta)\le0$。用第 3、4 节，若得到正角引理中的根或 $K_\Phi$ 通过，便已成功。否则 $g>0$ 在 $[\xi,\tau]$ 上，特别是 $g(\delta)>0$，故可以取 $\vartheta=\delta$ 满足 (3)，按第 5、6 节成功。

剩余情况为
$$
                  g(\tau)>0,\qquad g(\pi/6+\gamma)<0 .              \tag{11}
$$
此时也可以先应用第 3 节的正角引理。若无该区间的根，则由 (11) 有 $g>0$ 在 $[\xi,\tau]$ 上。

**第二次。** 在 (11) 两端之间取平衡角 $\pi/6+h$，按需交换 $K,WK$ 使 $0\le h<\gamma$。交换后 (11) 仍成立，由第 3 节对交换后的体再次判断，仍可假定 $g$ 在 $[\xi,\tau]$ 上恒正。若 $\gamma-h\le\theta_*$，则第 4.2 节在此 $h$ 给第三类初姿。因此只剩
$$
                       \gamma-h>\theta_* .
$$
若这一角的某对称像已在 $\Omega_*$ 中，则按初姿归约第 4 节得到第二类初姿。否则由同节，另一双下弦中的一手必为
$$
 K'=H_x R_{-\pi/6-h}(K-o_1),
$$
其中 $H_x$ 是关于横轴的反射，$o_1$ 是归中位移所对应的中心。$g_{K'}(z)=g(\pi/6+h-z)$，因此
$$
    g_{K'}(\pi/6-\gamma)=g(h+\gamma)>0,
    \qquad g_{K'}(-(\gamma-h))=g(\pi/6+\gamma)<0 .
$$
第一式用 $h+\gamma\in[\gamma,2\gamma]\subset[\xi,\tau]$。据此按余下端点的符号处理。

* 若 $g_{K'}(\pi/6+\gamma)\ge0$，直接对这一手按固定端角 $\gamma$ 作第 4 节的第一反射。若仍需 (3)，已可用 $\vartheta=\gamma-h$，这里右边的 $h$ 仍表示上一步选定的根偏角。
* 若 $g_{K'}(\pi/6+\gamma)<0$，两次均为严格变号，按初姿归约第 5 节用两次严格符号即可取得第三类初姿。

由此，第二次的手性固定无歧义，且 (3) 在需要的地方都成立。

凡得到三类初姿之一，即按主证明中的两手归约进入左支或右支，其余情形直接由 (F) 结束。

## 8　核验与依赖

从证明包根目录执行

    python -B -I -S -W error -X utf8 -u local42/major57/sol74/spin127/advance133/exact171.py
    python -B -I -S -W error -X utf8 -u local42/major57/sol74/spin127/advance133/chord171.py
    python -B -I -S -W error -X utf8 -u local42/major57/sol74/spin127/advance133/switch171b.py

三份程序都只用 Python 标准库及下列包内源码。执行时无需读取任何数值记录。

* [根核](exact171.py) 用 [chord152.py](../../../../../poly58/chord152.py) 与 [ball_interval.py](../../../../../area/ball_interval.py)。[记录](exact171.json)含 17 个区间、残差向量、雅可比矩阵和 8 个预期拒绝。程序中 $M_0,M_1$ 的字段名为 C0、D0。
* [初姿核](chord171.py) 用 [geometry.py](../../../../../prec28/base/source/geometry.py)。[记录](chord171.json)含 126 个严格比较和 8 个预期拒绝。
* [双反射核](switch171b.py) 用根核及其依赖。[记录](switch171b.json)含 36 格的接触界、共 55 个区间和 17 个预期拒绝。第 6.3 节的附加斜面取 $\beta=.005746$，程序按更严的 $.006$ 检验正锥和附加代价。

双反射核中三条等式的区间相交只用于检查公式的一致性。三个方程有同一个精确根，依据是第 2 节的压缩映射。连续选角和分支的拼接由本文与初姿归约证明。
