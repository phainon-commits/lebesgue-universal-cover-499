# 左支的共同摆姿与上部各行

本篇证明步长 $e=.000255$ 的左支，并在附录证明右支两手交接所需的一个一元不等式。所有十进制常数均按有理数理解。文中采用弧度，$h_K(m)=\max_{y\in K}m\cdot y$，单位宽的含义是 $h_K(m)+h_K(-m)=|m|$。行指一条闭半平面约束。

**结论。** 从主证明给出的初姿出发，若上部有一条不满足，则可选一个刚体变换，使同一等宽体满足全部实际支撑。只有低段的一种情形交给[右支](../../../../../uw28/right74/right90/RIGHT255V.zh.md)第 8 节。初姿的上部已经满足时，直接用右支。先处理全体实支撑，再作有理外放与删行。

证明次序如下。

1. 第 1 至 3 节给出静止镜像和一次普通负转。此后该负转的角度固定。
2. 第 4 节构造第三种摆姿。它一旦通过，所有方向同时满足。
3. 若普通负转的长段失败，第 5 节得到一个临界角姿态或第 4 节的姿态。否则第 6 节在 121 个闭格上排除高段失效，除非第 4 节已经成功。格内使用的辅助方向仅用于估计。
4. 第 7 节说明怎样核对有限不等式和多边形表。附录 A 可单独用于右支。

## 1　参数、初姿及上部两段

令 $J$ 为逆时针直角旋转，$R_\theta$ 为逆时针转角 $\theta$，$S$ 为关于 $v$ 轴的反射。取
$$
\begin{aligned}
 r&=\sqrt3/2,\quad u=(1,0),\quad v=(1/2,r),\quad w=(-1/2,r),\quad j=Jv,\quad k=-Jw,\\
 p&=(p_x,-\gamma)=\frac{(1-4a^2,-4a)}{1+4a^2},\qquad q=R_{\pi/3}p,\\
 M(d)&=(-1/2,d),\qquad N(b)=-v/2+bj,\qquad L(c)=-w/2+ck,\\
 D(c)&=(c-r)/2+\sqrt{1-(3/4+rc)^2},\qquad D_a=D(a).
\end{aligned}
$$
这里 $a\in[.125310885334,.125310885335]$ 是主证明固定的真参数。对已在 $u,v,w$ 三轴归中的试体，用 $(d,b,c)$ 表示负三向的接触点 $M(d),N(b),L(c)$。反射 $S$ 把三元组变为 $(c,-b,d)$。记
$$
  g_K(\tau)=h_K(R_\tau u)-h_K(R_\tau v)+h_K(R_\tau w)-1/2 .
$$
这个量与平移无关，$g_{SK}(\tau)=g_K(-\tau)$。对 $|m|=1$，相反的两支撑线间距为一，故两接触必唯一且相差 $m$。任一点都能作包住全体的单位圆心。特别地
$$
  |L(c)-M(d)|^2=3/4+r(c+d)+c^2+d^2-cd\le1
$$
给出 $d\le D(c)$ 和 $c\le D(d)$。在 $[a,D_a]$ 上 $D$ 递减、凹且自反。三轴归中还给出 $|y|\le1/\sqrt3<.58$。

### 1.1　支撑表

令
$$
 e=.000255,\quad T_0=a+r/3,\quad \epsilon=e/T_0,\quad
 D_2=57e=.014535,\quad \eta=a+2.62e,\quad p_*=34.60,\quad\lambda_*=ep_*=.008823 .
$$
七主面 $\pm u,\pm w,v,p,-q$ 的支撑均要求至多 $1/2$。另取
$$
 h(-v-\epsilon j)\le \tfrac12+\epsilon r/3,\qquad
 h(-q-\beta Jq)\le \tfrac12+\beta(a-d_*),\qquad \beta=.005746 .
$$
下部保留主证明的下弦 $U_{E_*}T_e$ 和三弧 $HU_{E_*},GI_c,T_eI_e$。所需参数端点为
$$
 .0002946751037390184899\le E_*\le.0002946751037390184900,\qquad
 .0051057893911894487378681867\le d_*\le.0051057893911894487378681868.
$$

右弧在 $v+xj$ 上要求支撑至多
$\sqrt{1+x^2}+(v+xj)\cdot N(a)-eP(x)$，$0\le x\le .157/\sqrt{1-.157^2}<.16$。
$P(x)$ 为下列十条 $\rho+\alpha x$ 的最小值。

| $\rho$ | $\alpha$ | $\rho$ | $\alpha$ |
|---:|---:|---:|---:|
| 0 | 57 | .414 | 16.87 |
| .194 | 32.76 | .455 | 15.50 |
| .236 | 27.94 | .800 | 7.42 |
| .292 | 23.28 | .99120 | 3.284 |
| .356 | 19.61 | .99720 | 3.184 |

左支只使用以下八个上界。末项由 $x\ge0$ 及 $3.184<3.25$ 得到。
$$
 P(x)\le\min\{57x,\ .194+32.76x,\ .236+27.94x,\ .292+23.28x,\ .356+19.61x,\ .455+15.50x,\ .80+7.42x,\ .99720+3.25x\}.       \tag{157}
$$
上部采用
$$
 \begin{aligned}
 h(m_\ell)&\le1+m_\ell\cdot L(D_a)-\ell R(\ell),
 && m_\ell=\sqrt{1-\ell^2}w+\ell k,\quad 0\le\ell\le.08,\\
 h(m(\lambda))&\le\sqrt{1+\lambda^2}+m(\lambda)\cdot L(\eta),
 &&m(\lambda)=n+\lambda t,\quad -.022\le\lambda\le.008823 .
 \end{aligned}                                                        \tag{158}
$$
称首行为 G 段，第二行为长段。$R$ 是沿 $k$ 的圆心内移，$\ell<.0068$ 时取零，低段 $[.0068,.0195)$ 不超过 $.00053$，再与右支的 $.00050$ 等上限逐档取小。其余称高段，入口上限如下，表中取左端到下一左端，最后到 $.08$。共同端点允许任一档。

| 左端 | .0195 | .037 | .04 | .0425 | .045 | .05 | .055 | .06 | .065 | .07 | .072 | .075 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $R$ | .00107 | .00120 | .00144 | .00170 | .00196 | .00250 | .00310 | .00405 | .00490 | .00560 | .0058 | .0061 |

低段按右支第 8 节，若失效则 $A^-=h(Sq)-.5>.00235$。右支前两节给出的静止判据还包括高段失效时 $A^->.472D_2$、长段失效时 $A^->.017$。这是对满足七主面的试体的必要条件。高段的具体 $R$ 由第 6 节给出。

### 1.2　从初姿归约得到的条件

从任意非空直径至多一的集合，先补成等宽一紧凸体。这里使用主证明的初姿结论，列清其全部输入，以便核对手性和参数。

* 直接反射成功时，七主面、步长 $.0001$ 的倾斜面以及本篇附加斜面已满足，且 $d'>-.109,\ c'\le a,\ b'<.108$。第 1.3 节给出其余约束。
* 其余情形有一个在三轴归中并已放入初框的原手。它满足七主面及下弦，具有原框上部的 $IT$、$TU$、$\Gamma$ 和端点 $I$ 的支撑。另有三条条件中的至少一条成立。
  1. $g_K(-\delta)g_K(\delta)\le0$。
  2. 在任一六边形对称像中，体到线段 $\{U-st:0\le s\le.04445\}$ 的距离大于 $.00642$。
  3. 三接触参数中至少两项的绝对值小于 $.115$。

第二条需要的是所列整段。其横坐标在 $[U_1,0]$、纵坐标不低于 $U_2$。按初姿证明的第二角反向投影，有一个原六边形法向的投影至少为 $U_2\cos\gamma_++U_1\sin\gamma_+-.0204>1/2+.006420$，其中 $\gamma_+$ 是该证明的角偏差上界，$\tan(\gamma_+/2)=.052865428334900338$。在 [chord171.py](chord171.py) 输出的投影区间中，下端大于 $.0064202209$，此处用这个实值。因此投影排除可用于整段。这里及以下只对两手均在上部失败时使用第二条。

以下重述上部几何。用
$$
 \mathcal T(P,Q)=(P+Q)/2+J(Q-P)\sqrt{|P-Q|^{-2}-1/4},\qquad
 \mathcal X(b,c)=\mathcal T(N(b),L(c)).
$$
令 $b_0,c_0$ 是主证明的顶部临界参数，
$d_0=D(c_0),\ R=\mathcal X(b_0,c_0),\ U=\mathcal X(-b_0,d_0)$。
取 $n=T-L(a)$ 为 $TU$ 的外单位法向，$t=Jn$，其中 $T$ 是从 $R$ 向 $L(a)$ 的单位圆引上方切线的切点。明确地，写 $l=R-L(a)$，则 $n=(l-\sqrt{|l|^2-1}Jl)/|l|^2,\ T=L(a)+n$。故 $R=T+h t,\ U=R+g t,\ h,g>0$。临界参数的另一个等式是
$$
 \left|SU-(0,b_0+c_0)\right|=1/2,\qquad
 n_0=2[SU-(0,b_0+c_0)]=R_\delta u .
$$
数值只为辨识所用分支，有 $.03683<b_0<.03684,\ .12569<c_0<.12570,\ .14205<d_0<.14206,\ .0986<\sin\delta<.099$。

定义两个凸接触函数。$\beta$ 带点参数时专指此函数，与斜面系数区别。
$$
 \beta(y)=j\cdot y-\sqrt{1-(.5+v\cdot y)^2},\quad
 \chi(y)=k\cdot y-\sqrt{1-(.5+w\cdot y)^2}.
$$
当 $Y=(d,-B,c), X=SY=(c,B,d)$ 均六向归中时，$y\in Y$ 有 $\beta(y)\le-B,\ \chi(y)\le c$，$y\in X$ 有 $\beta(y)\le B,\ \chi(y)\le d$。记其在 $U$ 的梯度为 $G_b,G_c$，有
$$
   -1.42<G_b\cdot t<-1.41,\quad 0<G_b\cdot n<2.372,\quad
   .970<G_c\cdot t<.971,\quad14.294<G_c\cdot n<14.295 .
$$
这些不等式由 $N(-B),L(c)$ 或 $N(B),L(d)$ 的两个单位圆给出。两个根号取非负值，切平面只在根号严格为正的参考点求取。在 $U$ 有 $\beta(U)=-b_0,\ \chi(U)=d_0$。原框的上弧满足
$$
 \Gamma(\lambda)=\mathcal X(-\beta(R-\lambda h t),D(\chi(R-\lambda h t))),\qquad 0\le\lambda\le1 .
$$
写 $y=U-st-\rho n$。原手由 $TU$ 得 $\rho\ge0$。
在原上弧 $\Gamma$ 起点，写
$$
  \Gamma'(0)/h=-p_0 n+q_0 t,\quad
  A=\nabla\beta(U),\quad B=\nabla\chi(U).
$$
这里 $\beta,\chi$ 专指上述两个接触函数。对 $\beta(\Gamma(\lambda))=-\beta(R-\lambda ht)$ 和 $\chi(\Gamma(\lambda))=D(\chi(R-\lambda ht))$ 求导，以 $c_0=\chi(R)$ 得
$$
 \begin{pmatrix}-A\cdot n&A\cdot t\\-B\cdot n&B\cdot t\end{pmatrix}
 \binom{p_0}{q_0}=\binom{\nabla\beta(R)\cdot t}{-D'(c_0)\nabla\chi(R)\cdot t}.
$$
两值严格为正，$15.57100<q_0/p_0<15.57101$。原框在 $U$ 有外法向 $-J\Gamma'(0)$，故 $-s\le(q_0/p_0)\rho\le15.58\rho$。这里使用真正的 $\Gamma$ 首切线。

在 $I=\mathcal X(a,a)$ 处另有两个外单位法向 $v_I=I-N(a)$ 和 $w_I=I-L(a)$。核验得
$$
  -.022<\lambda_I=(w_I\cdot t)/(w_I\cdot n)<-.019,\qquad
  \det(v_I,n-.022t)>0,\quad\det(v_I,w_I)>0.
$$
因此原手在 $-.022\le\lambda\le\lambda_I$ 时有 $h(m(\lambda))\le m(\lambda)\cdot I$。再用 $m(\lambda)\cdot k>0$ 可得 (158) 的长段。在 $\lambda_I\le\lambda\le0$ 时则直接用初框 $IT$ 弧的圆心 $L(a)$。所以原手长段的失败只能出现在正参数。

### 1.3　候选终姿的共用判据

每个摆姿中以 $M(d'),\ L(c'),\ \bar N=-(.5+V)v+b'j$ 表示 $-u,-w,-v$ 的实际支撑点，其中 $V=.5-h(v)$。$\pm u,\pm w$ 归中。七个主面给三段下弧和 $c'\le D_a$，见右支第 2 节。$d'>-.109$ 时下弦由主证明保证。$d'\ge a$ 时 $M(d')$ 的单位圆还直接给 $p$ 面，因为 $1+p\cdot M(a)=.5$。

* 若 $V\ge0$ 且 $b'\le a-57e$，则 $v+xj$ 方向用 $\bar N$ 的单位圆即给右弧，因十片下包络不超过 $57x$。这里不要求 $V=0$。
* 若 $c'\le\eta$，则 $L(c')$ 的单位圆同时给 (158) 两行，因 $m(\lambda)\cdot k>0$ 且 $D_a-\eta>.0061$。
* 若有步长 $e_0=.0001$ 的倾斜行，则与 $-2w=-v-2rj$ 的行作凸组合即有新倾斜行，因为 $e_0=.0001$ 时有 $\epsilon_0=e_0/T_0<\epsilon<2r$ 且 $.5+2r^2/3=1$。六向归中时从 $\epsilon=0$ 作同样组合。
* 若有新倾斜行和 $h(q)-.5\ge.0000330$，则 $-q$ 面及附加线都满足。确实，令
$$
 k_0=e/(\gamma+\epsilon p_x),\qquad l_0=(p_x-\epsilon\gamma)/(\gamma+\epsilon p_x).
$$
由 $-v-\epsilon j=-(p_x-\epsilon\gamma)q-(\gamma+\epsilon p_x)Jq$ 和 $h(-q)=1-h(q)$，还原附加行只需
$$
 (1-\beta l_0)(h(q)-.5)\ge\beta(d_*+k_0).
$$
代 $.0000330$ 和 $d_*$ 右端，同乘 $\gamma+\epsilon p_x$ 后左减右仍大于 $9.67\cdot10^{-8}$。这里用了 $(1-p_x)/2=\gamma a$ 及 $\gamma/2-a p_x=a$ 对应的代数关系。

这里 $d'$ 和各切向量指实际接触坐标。单位法向 $m_i$ 上的两接触 $P_i$ 有
$|P_1-P_2|^2\le(m_1-m_2)\cdot(P_1-P_2)$，由 $|P_i-P_{3-i}+m_{3-i}|\le1$ 两式平方相加可得。这说明切向随角度连续，并给出转动时接触点的误差界。

## 2　静止镜像、符号与取向

### 2.1　把长段约化到一端

令 $Y=(d,-B,c),\ X=SY=(c,B,d)$。若 $Y$ 为原手且长段失败，则 $c>\eta,\ A^->.017$，若高段失败则 $c>D_a-.0061>.1363,\ d<D(.1363)<.13165$。因 $N(-B)$ 的单位圆给 $h_Y(Sq)\le1+q\cdot N(B)$，两者均由 $A^-\le\gamma(a-B)$ 得 $a-B>D_2$。低端正价失败有 $c>D_a-.00053,\ d<.126$，若 $B>a-D_2$ 即用右支低端路径。

其余情况在镜像 $X$ 上，$d'=c>\eta,\ b'=B\le a-D_2,\ h_X(q)-.5=A^-(Y)>.00235$，故除上部外全部通过。若 $X$ 也发生低端失败，按该手实际的 $B$ 同样判断是否交给右支低端路径。两手都在 G 段失败要求 $d,c>.1363$，与 $d\le D(c)$ 矛盾。留给左配对的两手失败必含一个长段失败。

用 $y=U-st-\rho n,\ F_\lambda=m(\lambda)\cdot(U-L(\eta))-\sqrt{1+\lambda^2},\ C=F_{\lambda_*}/e$。本次
$$
 1.28108<C<1.28110,\quad F'_\lambda>.0430,\quad
          F_{\lambda_*}<.04\lambda_*,\quad
          eC/(1-15.58\lambda_*)<1.486e.
$$
原手由第 1.2 节的 $q_0/p_0<15.57101$ 得 $\rho\ge0,\ -s\le15.58\rho$。第 1.2 节已处理负参数。若原手长段失败，必在正端且 $s<.04$，因此
$$
        \rho<eC-\lambda_*s,\qquad \rho<1.486e,\qquad
        B\le b_0+(15.58\cdot1.42+2.372)(1.486e)< .04616.                  \tag{159}
$$
末式由 $G_b$ 切平面。以后只要 $\rho\ge0,\ -s\le15.58\rho$，加上正端行失败即可用 (159)。

对非原手或运动后试体，取 $s_1=.0430,\ s_2=.0453$。若 $s\ge s_1$ 的点违反长段，先在 $s_1$ 用 $F'_\lambda>s_1$，再用 $\lambda\ge-.022$，故
$$
 \rho<\Pi(s):=eC-s_1\lambda_*+.022(s-s_1).
$$
取 $z_s=U-st-(eC-\lambda_*s)n$。在 $z_{s_1}$ 和 $U-s_2t-\Pi(s_2)n$ 两处取 $\beta$ 的切平面，均有梯度 $G$ 满足 $-G\cdot t>.022G\cdot n>0$。第一处 $\beta>.04,\ \beta-24e|G|>0$，第二处 $\beta>.04616,\ \Pi(s_2)<0$。于是

* $Y$ 在 $B\ge0$、总位移至多 $24e$ 后的长段违规点必有 $s<s_1$，故在正端行失败。此处将原像代入第一处切平面。
* $X$ 在 $B\le.04616$ 时的长段违规点有 $s<s_2$。若 $\rho\ge0$ 或 $B\le.04$ 则必有 $s<s_1$，从而在正端行失败。

$X$ 的任何长段违规都给 $d>\eta>c_0$。对 $B\le.04$，以
$$
         D_s=\frac{\nabla\chi(z_s)\cdot Jm(\lambda_*)}
                       {\nabla\beta(z_s)\cdot Jm(\lambda_*)}
$$
由两切平面正组合得 $D_s<0,\ d>\chi(z_s)+D_s[B-\beta(z_s)]$。确实 $\nabla\chi-D_s\nabla\beta$ 是 $m(\lambda_*)$ 的正倍数，违规点在该法向上的坐标严格高于 $z_s$，且在该点 $\beta\le B,\ \chi\le d$。逐行给出

| $B$ 上界 | $s$ | $d$ 严格下界 |
|---:|---:|---:|
| $.0174$ | .0326 | .126437 |
| $.0185$ | .032835 | .126415 |
| $b_L=b_0-.015$ | .0344 | .12628 |
| $.0315$ | .0389277 | $a+.000673$ |
| $.0325$ | .0393782 | $a+.00063$ |

### 2.2　临界角给出的不等式

记 $\sigma=\sin\delta$，$n_S=S n_0$，$X_0=n_S\cdot n,\ X_1=n_S\cdot t$。取单位向量
$H_0=L(c_0)-M(d_0)$。从 $H_0\cdot k>0$ 得
$$
 \mu=\sigma/(H_0\cdot k),\quad
 \alpha=\cos\delta+\mu H_0\cdot w>0,\quad
 B_c=-\mu(H_0)_y>0,\quad -R_\delta w=-\alpha w+\mu H_0.
$$
对 $X$ 的两次投影，$w\cdot Z\ge-.5$ 且 $H_0\cdot(Z-M(c))\le1$。结合 $N(B)\in X,\ Sy\in X$，由等宽性
$g_X(\delta)=h_X(n_0)+h_X(-R_\delta v)-h_X(-R_\delta w)-.5$
得以下两行。第一行在 $y=U,\ B=b_0,\ c=d_0$ 时的常数项化为零，用的是第 1.2 节的临界等式。
$$
 \begin{aligned}
 g_X(\delta)
 &\ge-X_1s-X_0\rho+\sigma(b_0-B)+B_c(c-d_0)\\
 &\ge F(s,\rho)=-X_1s-X_0\rho+\sigma[b_0+\beta(y)]+B_c[\chi(y)-d_0].
 \end{aligned}                                                      \tag{35}
$$
$F$ 凸且 $F(0,0)=0,\ F_s(0,0)>0,\ F_\rho(0,0)<0$。 若 $d>\eta$，且 $g_X(\delta)\le0$ 或 $B>.04616$ 至少一项成立，就有
$$
  \rho\ge0,\qquad -s\le15.58\rho\qquad(y\in Y).                   \tag{36}
$$
确实， $d>\eta$ 已给 $c\le D(\eta)<d_0$。若 $\rho\le0$，则 $G_c$ 切平面给 $s>0$，与 $g_X(\delta)\le0$ 下 (35) 原点切平面矛盾。若 $B>.04616$，即使没有该符号，由 $G_b$ 给 $B<b_0$ 也矛盾。于是 $\rho>0$，用 $15.58G_c\cdot t>G_c\cdot n>0$ 得 $-s<15.58\rho$。对反手同理。

在 $g_X(\delta)\le0$ 且 (159) 的正端行失败、(36) 成立时，取
$s_0=.01320,\ \rho_0=.0002103,\ y_0=U-s_0t-\rho_0n$。有
$$
 eC-\lambda_*s_0<\rho_0,\qquad
 F(s_0,\rho_0)>0,\quad F_s(s_0,\rho_0)>0,\quad F_\rho(s_0,\rho_0)<0 .
$$
由 (35) 在这里的切平面得 $s<s_0$。再令 $\chi_0=\chi(y_0), G=\nabla\chi(y_0)$，用 $G\cdot n>0,\ g=G\cdot t-\lambda_*G\cdot n>0$ 得
$$
    c>\chi_0+g(s_0-s)>\chi_0>.13055 .
$$
代入 (35) 第一行，利用 $X_1-X_0\lambda_*+B_cg>0,\ X_0>0$，有
$$
 \sigma(b_0-B)<X_1s_0+X_0\rho_0+B_c(d_0-\chi_0)<(b_0-.01743)\sigma,\qquad .01743<B<.04616 .    \tag{160}
$$

### 2.3　重排两手

两手均失败时 $c,d>\eta>.115$，第三类初姿已排除。第二类用第 1.2 节的投影，在 $0\le s\le.04445$ 的距离 $>.00642$。两手均不通过时，两手的第三坐标均不超过 $D(\eta)$。在 (159)、(36) 下，若 $s<0$，$G_c$ 的切平面给出
$$
       .970(-s)\le D(\eta)-d_0+14.295\rho
           <D(\eta)-d_0+14.295(1.486e)<.970\cdot.00531 .
$$
所以违规点离该段不足 $\sqrt{.00531^2+(1.486e)^2}<.00642$。若 $s\ge0$，只需使用 $\rho<1.486e$。若只余第一类，反射给 $g_X(\delta)g_Y(\delta)\le0$，据此定序。

* 两手都在长段失败时，原手直接排除第二类。选 $g_X(\delta)\le0$ 的顺序，两手的第三坐标均不超过 $D(\eta)<d_0$，故 $Y$ 有 (36)。若 $Y$ 并非原手，则由原手 $X$ 上的 (159) 有 $-B<.04616$。把第 2.1 节末的两处切平面互换两手使用，因 $\rho\ge0$，仍是 $Y$ 的端行失败，应用 (160)。
* 先记 $Y$ 在 G 段、$X$ 在长段失败。$B>.04616$ 时已对 $Y$ 有 (36)，不再需要第二类判断。其余取 $X$ 的长段违规点，有 $s<.0453$。若 $\rho\ge0$，它在端行违规且 $-s\le15.58\rho$，因为 $d<.13165<d_0$。于是沿用 (159) 及 $G_c$ 界。若 $\rho<0$，同一切平面给 $s>0$，而 $L(d)$ 的圆给 $-\rho\le(n\cdot k)(d-a)<.00091$。因此距 $0\le s\le.04445$ 的线段至多 $\sqrt{.00085^2+.00091^2}<.00642$。两种都排除第二类。若 $g_X(\delta)\le0$ 则保持当前顺序，用 (36)。否则有 $g_Y(\delta)\le0$，此时把两手互换，使新的 $Y$ 为发生长段失败的一手。它满足 (36)，故在正端行失败，应用 (160)。

若 $B\le.0174$，则 (160) 排除 $Y$ 长段违规，故 $X$ 违反长段，有 $c<D(.126437)<.141346<D_a-.00107$。对首表余下十一档用各档两端 $l,h$、$c_*=D_a-\sup R$ 给出
$$
 g_X(\delta)\ge n_S\cdot(L(c_*)+m_l-U)
       -|n_S\cdot Jm_l|\sqrt{2h(.141346-c_*)}
       +\sigma(b_0-.0174)+B_c(c_*-d_0)>0 .
$$
为看清此估计，取 $Y$ 的失效点 $y$。其在 $m_\ell$ 上相对 $L(c)$ 的投影大于 $1-\ell(c-c_*)$，而 $|y-L(c)|\le1$，故切向绝对值小于 $\sqrt{2\ell(c-c_*)}$。代回 (35) 第一行。把 $c$ 换成 $c_*$ 时，径向余量的系数 $n_S\cdot k-\ell(n_S\cdot m_\ell)>.0986-.08>0$，另有 $B_c>0$。由于 $n_S\cdot k=\sigma>.08,\ n_S\cdot w>.995$，$n_S\cdot m_\ell$ 随 $\ell$ 递增，$|n_S\cdot Jm_\ell|$ 递减。这就给出上式，与 $g_X(\delta)\le0$ 矛盾。

若最终 $X$ 仅在 G 段失败，$Y$ 的长段失败已经给出 (160)，故 $c>.13055$。此时 $X$ 不可能在低端失败，否则 $c<.126$。所以 $X$ 在高端失败，$d>D_a-.0061>.1363$，第 2.1 节接触表的所有 $d$ 界均自动成立。同时 $h_Y(q)-.5=A^-(X)>.472D_2>.00686$。若 $X$ 违反长段，该下界直接由 $.017$ 给出。最后两手仍满足第 2.1 节的静止约束，因而 $Y$ 有 (36) 且
$$
 \begin{gathered}
       .0174<B\le a-D_2<.11078,\quad \eta<d<.13738,\quad .13055<c\le D_a,\\
       h_Y(q)-.5>.00686,\qquad B\le.04616\ \Longrightarrow\ g_X(\delta)\le0 .
 \end{gathered}                                                     \tag{161}
$$
第 2.1 节的接触表仍适用。

## 3　固定普通负转

令 $D_*=B+d-c,\ \xi_B=(r/3-B)/T_0$，用 $.0174<B\le.0185$ 时 $d>.126415$，$.0185<B\le b_L$ 时 $d>.12628$，其余用 $d>a$，均有 $.00244<D_*<.1177,\ \xi_B>.4297$。取
$$
 x=eL,\quad 0\le L\le\min(30,\xi_B/D_*),\quad
 A=(d,(d-2c)/(2r)),\qquad\mathcal R y=R_{-x}y-xA+C_x.
$$
$C_x$ 使两带实际归中，$L$ 是满足新倾斜面的最大值。原接触点给出
$$
 u\cdot C_x=\delta_u-\tfrac12 l_x+d(x-\sin x),\qquad
 w\cdot C_x=\delta_w-\tfrac12 l_x-c(x-\sin x).
$$
若平移向量为 $T=-xA+C_x$，写 $T_m=m\cdot T$，则
$$
 \delta_u=.5+u\cdot\mathcal RM(d),\quad\delta_w=.5+w\cdot\mathcal RL(c),
 \qquad T_u=-l_x/2-d\sin x+\delta_u,\quad T_w=-l_x/2+c\sin x+\delta_w.
$$
这里 $l_x=1-\cos x$，$\delta_u,\delta_w\in[0,l_x]$ 是两个转后接触的支撑亏量。由 $d,c<.143$ 和 $.25+.143x/6<.250185$ 得
$$
 \begin{aligned}
 |i\cdot C_x|&\le.250185 x^2\quad(i=u,w),&
 |\mathcal R y-y+x(A+Jy)|&\le.7905x^2,\qquad |\mathcal R y-y|<24e .
 \end{aligned}
$$
对 $N(-B)+v$ 也用 $B<.143$，故倾斜面的二次余项系数 $3\cdot.250185+2.42\cdot.7905e<.752$，一次交叉系数仍不超过 $.87$。因而有
$$
 2.8<L\le30,\quad x\le.00765,\qquad
 L<30\Longrightarrow 0\le \xi_B-LD_*\le e(.752L^2+.87L+3).             \tag{162}
$$
详细地，$|A|<.2$，$|C_x|\le2\cdot.250185x^2$。将倾斜面的法向用 $N(-B)+v$ 的运动圆检验，实际支撑超额至多
$$
 e(LD_*-\xi_B)-v\cdot C_x+
 e^2[(.250185+2.42\cdot.7905e)L^2+.87L+3].
$$
这里用到了 $.5-(c+d)/(2r)<.355$、$1/T_0<2.42$ 和 $\sqrt{1+\epsilon^2}-1\le\epsilon^2/2$。在 $L=2.8$ 此上界严格为负。支撑随角连续，故最大 $L$ 存在且大于 $2.8$。若 $L<30$ 且 $LD_*<\xi_B$，倾斜面必取等号，于是得 (162) 末式。若 $LD_*=\xi_B$，该式直接成立。

对 $v$ 的支撑用 $v=u+w$ 的恒等式
$$
 V_x:=v\cdot(\mathcal RN(-B)-N(-B))
     =-D_*\sin x-\tfrac12 l_x+\delta_u+\delta_w.
$$
若 $c\le.13755$，用 $D_*>.0174+\eta-.13755$，于是
$V_x\le-D_*(1-x^2/6)x+.75x^2<0$。

在 $c>.13755$ 时改用 $M(d)$。令 $H=L(c)-M(D(c))$。由 $|H|=1$，
$H\cdot k=H_yD'(c)>.48,\ -H_y/(H\cdot k)=-1/D'(c)<1$。这里 $H\cdot k$ 的导数为 $1-D'(c)/2>0$，且 $D'(.13755)<-1$。由于
$$
 -w\cos x+k\sin x
 =\frac{\sin x}{H\cdot k}H-
       \left(\cos x+\frac{(H\cdot w)\sin x}{H\cdot k}\right)w,
$$
括号为正。将 $Y-L(c)$ 在该方向的支撑 $\delta_w$ 分解，用 $M(d)$ 的单位圆给出
$$
 \delta_w\le\frac{\sin x}{H\cdot k}\,[-H_y(D(c)-d)]
       \le \sin x\,[D(c)-d] .
$$
在 $\delta_w$ 中保留同一对 $c,d$。由 $D'(.13755)<-1$ 和 $D$ 的凹性，$c+D(c)$ 在此递减。因此
$$
 D_*-(D(c)-d)=B+2d-c-D(c)>\min\{.0174+2\cdot.126415,.0185+2\eta\}-.13755-D(.13755)>.00231 .
$$
故 $V_x\le-.00231(1-x^2/6)x+.25x^2<0$。

$N(a)$ 与此运动点沿 $j$ 之差大于 $a+.0174-24e>.13659$，其单位圆给 (157) 和 $v$。$\mathcal RM(d)$ 的纵向速度 $K=.5+(2c-d)/(2r)>.56$，其一阶横向速度为零且 $\gamma>.47$，有 $.47\cdot.56x>.7905x^2$，故其圆给 $p$。余下
$$
 h_{\mathcal RY}(q)-.5>.00686-24e>.0000330,\qquad
 d'>\eta-(24+30)e>.1122 .
$$
按第 1.3 节，三弧、下弦与附加线均成立。真实 $L(c')$ 至 $\mathcal RM(d)$ 距离至多一，故
$$
 D_a-c'\ge.9499(d-a+.56x)-1.55x^2>.00053 .
$$
此处取 $H=L(D_a)-M(a)$，由 $H\cdot(L(c')-\mathcal RM(d))\le1$ 和 $-H_y>.9499(H\cdot k)$，再用 $.7905<1.55(H\cdot k)$，代入 $d-a\ge2.62e,\ x\ge2.8e$ 即得。低段全部通过。长段若失败，因 $B>0$，其运动后失败点必在 $\lambda_*$ 失败。

后面两节需要保留支撑的实际误差。写
$$
 A_v=\cos x-\epsilon\sin x,\quad B_v=\sin x+\epsilon\cos x,\qquad
 \delta_v=h_{Y-N(-B)}(-A_vv-B_vj),\qquad s_x=\sin x .
$$
当 $L<30,\ LD_*<\xi_B$ 时，取等的倾斜面给
$$
 \begin{aligned}
 \epsilon r/3&=D_*s_x+\epsilon B\cos x+l_x/2
 -\epsilon[.5+(c+d)/(2r)]s_x\\
 &\quad -(1-\epsilon/(2r))\delta_u-(1+\epsilon/(2r))\delta_w+\delta_v .
 \end{aligned}                                                    \tag{L1}
$$
这是把法向拉回 $Y$ 后在 $N(-B)$ 处展开，代入 $T_v=T_u+T_w,\ T_j=(T_w-T_u)/(2r)$ 所得。若 $LD_*=\xi_B$，左边减去 $\epsilon B+xD_*$ 正好为零。

## 4　转六十度后的第三姿态

固定 (161) 的 $Y$。只在
$$
 .0304\le B\le.11078,\qquad z=D_a-c\in[.00063,.0061]                       \tag{163}
$$
时使用。定义 $D_*=B+d-c$，有
$$
                   .01390<D_*<.107 .
$$
下界用 $B\ge.0304,\ d>\eta$，其中 $z\ge D_a-D(\eta)>.00063$。上界用 $d\le D(c),\ c\ge D_a-.0061>.1363$。

### 4.1　只取第一次达到的角

先令 $Z_0=R_{\pi/3}Y=(c,d,B)$，再正转 $\theta$ 并平移 $T$ 至两带归中，得 $Z$。此节只用 $S$ 表示角的正弦。令
$$
 \begin{gathered}
 S=\sin\theta\in[0,.01780],\quad C=\sqrt{1-S^2},\quad l=1-C\le.5001 S^2,\\
 V(S)=.5-h_Z(v),\qquad
 \bar N=-(.5+V(S))v+b'j,\qquad P=R_\theta(.5,c)+T,\\
 P_*=(.5,D_a),\qquad H=N(a)-P_*,\qquad
 \mathcal W(S)=\frac{H\cdot(P-P_*)}{-H_y}.
 \end{gathered}
$$
此处 $P,\bar N$ 均为实际体内点。$D_u,D_v,D_w$ 表示 $Z_0$ 在 $u,v,w$ 三处原接触点被转动时产生的支撑亏量，各属 $[0,l]$。
取 $p_u=D_u=.5-P_x,\ p_w=l-D_w=.5+w\cdot(R_\theta L(B)+T)$，由实际归中得到
$$
 \begin{aligned}
 T_u&=.5l+cS-p_u,\qquad T_w=-.5l-BS+p_w,\\
 T_v&=(c-B)S+p_w-p_u,\qquad T_j=(-(c+B)S-l+p_u+p_w)/(2r),\\
 P_y&=c+\left(.5+\frac{c-2B}{2r}\right)S-(c+.25/r)l+(-p_u/2+p_w)/r .
 \end{aligned}
$$
故
$$
 \begin{aligned}
 V(S)&=D_*S-l/2+D_u+D_w-D_v,\qquad |V(S)-D_*S|\le.75015S^2,\\
 \mathcal W(S)&=z-\left(.5+\frac{c-2B}{2r}\right)S
       +(c+.25/r)l+\left(H_x/H_y+.5/r\right)D_u-(l-D_w)/r,\\
 \mathcal W(S)&\le z-\left(.5+\frac{c-2B}{2r}\right)S+1.347S^2 .
 \end{aligned}                                                      \tag{164}
$$
取
$$
 \rho_*=.99720,\qquad \alpha_*=3.25,\qquad W=.000355,\qquad
 f(S)=\min\{\rho_*,(r/3+b')/T_0-.00075\}.
$$
设 $Q=R_\theta N(d)+T$，则 $Q$ 是 $-Cv-Sj$ 的支撑点，$\bar N$ 是 $-v$ 的支撑点。相减知 $b'\ge j\cdot Q$，所以
$$
 b'\ge d-\left(.5+\frac{D_a+B}{2r}\right)S-(d+1/(2r))l,
$$
故 $f>.970$。等宽保证支撑点唯一，因此 $f,V$ 连续。仅由 $z$ 选择区间右端。$z\le.00265$ 取 $S_*=.01395$，$z\ge.00265$ 取 $S_*=.01780$，等号处任选其一。沿 $0\le S\le S_*$ 从 $V(0)=0$ 开始，若 $V(S)=ef(S)$ 有解，取第一解。否则取 $S=S_*$。写 $\rho=V(S)/e$，两类均有 $0<\rho\le f(S)$，无根时的正性也见第 4.3 节。

**结论。** 若无根，或有根且 $\mathcal W(S)\le-W$，当前第三姿态直接满足全部约束。否则仍有
$$
          .00063<S\le.01780,\qquad\mathcal W(S)>-W,\qquad
                         V(S)=ef(S).
$$
角的下界由 $.970e\le.107 S+.75015S^2$ 得到。

### 4.2　有根时的右弧

由 $H\cdot(\bar N-P)\le1=H\cdot(N(a)-P_*)$，
$$
       (b'-a)H\cdot j\le(-H_y)\mathcal W(S)+\rho e H\cdot v .         \tag{165}
$$
$H\cdot j>0,\ H\cdot v<0$。若有根、$\mathcal W(S)\le-W$，用
$$
                      W>e\frac{\alpha_* H\cdot j+\rho_* H\cdot v}{-H_y}.
$$
当 $\rho=\rho_*$ 时得 $b'\le a-\alpha_*e$，所以 $\bar N$ 单位圆在 $v+xj$ 收取的 $e\rho+(a-b')x$ 足以达到 (157)。当 $\rho<\rho_*$ 时用另一条等式
$$
         a-b'=T_0(.00205+\rho_*-\rho)>\alpha_*e+T_0(\rho_*-\rho).
$$
故 $x\ge e/T_0$ 时仍通过，$x<e/T_0$ 时用 $57x<.970<\rho$。

余下若 $W_0\ge\mathcal W(S)+W>0$，在两种取值下均有
$$
       b'\le a-\alpha_*e+1.06W_0-.413(\rho_*-\rho).                  \tag{166}
$$
前者由 (165) 及 $-H_y<1.06H\cdot j$，后者由 $T_0>.413$。此式用于未能直接结束的情形。

### 4.3　无根时合并同一批投影

取 $S=S_*$。写 $b=.0304,\ y_H=-H_y,\ j_H=H\cdot j,\ v_H=H\cdot v$，
$$
 \begin{aligned}
 R(z)&=(b+\eta-c)S-.75015S^2,\\
 U(z)&=\left(.5+\frac{c-2b}{2r}\right)S-z+.36S^2,\qquad c=D_a-z,\\
 P_B&=(B-b)S,\quad P_D=D_u+D_w.
 \end{aligned}
$$
式 (164) 的两个投影给
$$
  V(S)\ge R(z)+P_B+P_D,\qquad
  \mathcal W(S)\le-U(z)+P_B/r+2.26P_D .
$$
第二式用了 $l\ge S^2/2$ 及 $(1/r-D_a-.25/r)/2>.36$。由 (165)，右弧实际收取
$$
 e\rho+(a-b')x\ge
 \frac{(j_H-xv_H)V(S)-xy_H\mathcal W(S)}{j_H}
 \ge R(z)+\frac{y_H U(z)-v_H R(z)}{j_H}x.
$$
确实，$P_B$ 和 $P_D$ 均非负，前者系数的分子为 $j_H+x(-v_H-y_H/r)>0$，后者分子至少 $j_H-.16\,y_H\,2.26>0$。这里用到了 $0\le x\le.16$。

右端对每个固定 $S$ 都是 $z$ 的仿射函数。只在以下四个端点检查
$$
          R(z)>e\rho_0,\qquad y_H U(z)>e(\alpha_0j_H+\rho_0v_H).
$$
因 $v_H<0$，这已给出 $e(\rho_0+\alpha_0 x)$ 的下界。

| $S$ | $z$ | $\rho_0$ | $\alpha_0$ | (157) 取第几项 |
|---:|---:|---:|---:|---:|
| .01395 | .00063 | .225 | 29.24 | 2、3 |
| .01395 | .00265 | .336 | 20.80 | 4、5 |
| .01780 | .00265 | .227 | 29.05 | 2、3 |
| .01780 | .0061 | .468 | 15.24 | 6、7 |

每行把末列所示两条直线按截距 $\rho_0$ 凸组合，斜率小于 $\alpha_0$。故 $R(z)>0$ 及右弧比较对两段全部成立。最后回到 (164)，用 $B\le.11078$ 直接在同四端点验证
$$
 \mathcal W(S)\le z-\left(.5+\frac{D_a-z-2\cdot.11078}{2r}\right)S+1.347S^2<-W .
$$
此式同样对整段成立。

### 4.4　同一摆姿的其余支撑

两种成功情形均有 $\mathcal W(S)\le-W$ 和 $0<\rho\le f(S)$。因此 $v$ 已过，$-v-\epsilon j$ 用 $\bar N+v$ 的单位圆，
$$
       h_Z(-v-\epsilon j)\le\tfrac12+\rho e-\epsilon b'+\epsilon^2/2
                   \le\tfrac12+\epsilon r/3,
$$
其中 $e/(2T_0^2)<.00075$。

令 $\mu=-q\cdot j/(H\cdot j)>0,\ \nu=q\cdot v+\mu H\cdot v>0$，则 $-q=\mu H-\nu v$。用 $h_Z(H)\le1+H\cdot P$ 及 $q\cdot N(a)=-.5$ 得
$$
                  h_Z(q)-.5\ge\mu(-H_y)W-\nu e>.0000330 .
$$
因 $P_x\le.5,\ H_x,H_y<0$，有 $P_y\ge D_a-\mathcal W(S)$，且 $.5+(c-2B)/(2r)>.45$。当 $B\ge.07$，从 $S=.0054$ 到 $.01780$ 有 $(.07+a-D_a)S-.75015S^2>e$，所以选定的 $S<.0054$。当 $B\le.07$ 用 $S\le.01780$。由实际接触点判断，$P_x\ge.5-l$ 和 $|P-M(d')|\le1$ 给 $d'\ge P_y-S$。同理 $R_\theta L(B)+T$ 及其对面点把 $c'$ 限在转后切向坐标的 $S$ 邻域内。具体地，$Q_w=R_\theta L(B)+T$ 满足 $0\le.5+w\cdot Q_w\le l$。以 $L(c')+w$ 为圆心，$|c'-k\cdot Q_w|\le\sqrt{1-(1-l)^2}=S$，且 $k\cdot Q_w=BC+S/2+(T_u+T_w/2)/r$。于是
$$
 \begin{aligned}
 d'&\ge D_a-\mathcal W(S)-S\ge D_a-.0061-.55 S-1.347S^2>a,\\
 c'&\le B+\left(1.5+\frac{2D_a-.0304}{2r}\right)S
                       +(.75/r)\,.5001 S^2<.123 .
 \end{aligned}
$$
按第 1.3 节，主面、下弧、下弦、附加线及上部都成立。

为使两种转角之间的限制可复用，记有根时 $\nu=\rho_*-\rho\ge0$。将 $\bar N$ 逆移到 $Z_0$，那里 $-v$ 的支撑等于 $.5$，故
$$
 \begin{aligned}
 \rho e C&\le l/2+b'S-C T_v-ST_j\\
 &=l/2+b'S+S(B-c)C+S((B+c)S+l)/(2r)\\
 &\qquad +(C-S/(2r))p_u-(C+S/(2r))p_w .
 \end{aligned}                                                     \tag{L2}
$$
实际的 $p_u$ 还可写成 $h_{Y-L(c)}(-Cw-Sk)$。这是 $R_{\pi/3}L(c)=(.5,c)$ 和逆转法向的结果。下两节中 $p_u$ 均指这一项。

## 5　长段失效时的临界姿态

本节假设普通角有一条长段不满足。由第 3 节，可取正端 $\lambda_*$ 处的失效点。此节中 $p=p_*=34.60$，$q$ 为标量，斜面法向记 $p_E,q_E$。另记 $D=30e=.00765$。$D$ 带参数时仍是接触函数。

### 5.1　把原像限制在小矩形

取一个端行失败点 $\mathcal R y$，写
$$
 \begin{gathered}
   y=U-st-eqn,\quad m=n+ep\,t=A_m u+B_m w,\qquad
   z=D_a-c,\quad D'=d-a,\quad h_t=t\cdot(A+Jy),\\
   A=(d,(d-2c)/(2r)),\quad n=a_n u+b_n w,\quad
   h(d,c)=n\cdot(A+JU)=h_0+a_nD'+b_n z,\quad h_0=h(a,D_a)>.009.
 \end{gathered}
$$
$A_m,B_m,a_n,b_n$ 都正。用第 3 节的实际亏量 $\delta_u,\delta_w\in[0,l_x]$，其中 $l_x=1-\cos x,\ s_x=\sin x,\ x=eL$。由重新归中，若 $\mathcal R=R_{-x}+T$，则
$$
 T_u=-l_x/2-ds_x+\delta_u,\qquad T_w=-l_x/2+cs_x+\delta_w .
$$
于是
$$
 \begin{aligned}
 q+ps+\frac{m\cdot(y-\mathcal Ry)}e&<C,\\
 m\cdot(y-\mathcal Ry)&=s_x(h+s+ep h_t)
     +l_x[m\cdot y+(A_m+B_m)/2]-A_m\delta_u-B_m\delta_w .          \tag{40}
 \end{aligned}
$$

两对归中带先给 $|\mathcal R y|\le1$。代入倾斜面得 $h(-v)<.501$，故六向投影绝对值均小于 $.501$，从而 $|\mathcal R y|<.58$。有 $|t\cdot U|<.17$，所以 $|t\cdot(U-\mathcal R y)|<.75$。$24e$ 位移给 $q<C+24+.75p<52$，进而 $h_t>.4$，$m\cdot y-(A_m+B_m)/2>-.12$。由 $\sin x>.999990x,\ .4ep\sin x>.12(1-\cos x)$ 和 $h_0>.009$，
$$
                   q+ps+(\sin x/e)(.009+s)<C.
$$
又有 $s\ge-15.58eq$，且 $1-15.58(ep+D)>0$。若 $q\ge1.486$，上式左侧大于等于
$1.486(1-15.58ep)+(\sin x/e)(.009-15.58\cdot1.486e)>C$，矛盾。故 $.009+s>0$，于是 $q+ps<C$，由 (159) 至 (161) 取得
$$
    -.00531<s<.01320,\qquad 0\le q<1.486,\qquad B<.04616,\qquad g_X(\delta)\le0 .
                                                                         \tag{167}
$$
左端界直接来自第 2.3 节的 $G_c$，其中 $c\le D(\eta)$ 及 $\rho=eq$。现在统一处理正负两类 $s$。

### 5.2　临界角处的接触点

取 $\delta_+=\delta+2\arctan(.0022)$，令 $\delta\le\tau\le\delta_+$，本节 $n_i=R_{\tau+i\pi/3}u,\ i=0,1,2$。
写 $t_c=\cos\tau,\ t_s=\sin\tau,\ Z=Sy,\ \bar B=-\beta(y),\ \chi=\chi(y)$。令
$$
 H_*=L(D(.14))-M(.14),\quad
 \widehat D(x)=D(.14)+D'(.14)(x-.14),\quad
 \hat d=\widehat D(\chi),\quad
 f=n_0\cdot Z-t_s(\bar B+\hat d)-1/2.
$$
此处 $D'(.14)$ 指函数导数，$D'$ 不带参数时仍指 $d-a$。在 $X=SY$ 的实支撑点 $P_0,P_1,P_2$ 上，法向依次为 $n_0,-n_1,-n_2$，写
$$
 E_0=n_0\cdot(P_0-Z),\quad E_1=-n_1\cdot(P_1-N(\bar B)),\quad
 E_2=n_2\cdot(P_2-L(\hat d)).
$$
它们非负且
$$
 g_X(\tau)-f=E_0+E_1+E_2 .
$$

由 $Z\in X$ 知 $E_0\ge0$，由 $N(B)\in X$ 知 $E_1\ge t_s(\bar B-B)\ge0$。对 $E_2$ 写
$$
 \mu=t_s/(H_*\cdot k)>0,\qquad \alpha=t_c+\mu H_*\cdot w>.79,\qquad
 -n_2=-\alpha w+\mu H_* .
$$
因 $D'(.14)=(H_*)_y/(H_*\cdot k)$，有 $H_*\cdot(L(\hat d)-M(\chi))=1$。所以
$$
 E_2=\alpha(w\cdot P_2+.5)+\mu[1-H_*\cdot(P_2-M(c))]
         -\mu(H_*)_y(c-\chi)\ge0.
$$
这里无需假设 $N(\bar B)$ 或 $L(\hat d)$ 属于 $X$。三项之和用等宽性化简即得上式。

$f$ 中 $\beta,\chi$ 的系数为正，故对 $(s,q)$ 凸。在两个角端点分别以 $(0,1.486)$ 的切平面证明 (167) 上 $f>-\sigma$，本节 $\sigma=.00125$。两端 $f+.5$ 的下界为正，又 $f+.5$ 是正弦、余弦的线性组合，按正弦插值系数非负、和至少为一，该界对中间角成立。以下一律取 $g_X(\tau)\le0$，于是 $E_0+E_1+E_2<\sigma$。

对 $g_X(\tau)\le0$ 的实际角，将 $X$ 旋转 $-\tau$，平移使 $u,v$ 归中，再关于纵轴反射。记平移在 $u,v$ 上投影为 $U_0-E_0,V_0+E_1$，其中
$$
 U_0=.5-n_0\cdot Z,\qquad V_0=-.5+.5t_c-t_s\bar B .
$$
终姿满足 $u,w$ 两对归中、$h(v)=.5+g_X(\tau)$，真实接触为 $M(d'),L(c'),\bar N=-(.5-g_X(\tau))v+b'j$。令
$$
 d_R=Jn_0\cdot Z+(V_0-U_0/2)/r,\quad
 c_R=t_c\bar B+t_s/2+(V_0-2U_0)/(2r),\quad
 b_R=t_c\hat d-t_s/2+(U_0+V_0)/(2r).
$$
由 $E_0+E_1+E_2<\sigma$，有
$$
 \begin{aligned}
 d'&\ge d_R-\sqrt{2\sigma}>0,\qquad
 c'\le c_R+\sigma/r<a,\\
 b'&\ge b_R-(t_c/t_s+1/(2r))\sigma>0,\qquad
 b'\le b_R+(1/(\alpha t_s)+1/(2r))\sigma<a-D_2 .
 \end{aligned}                                                     \tag{42}
$$
$Z$ 的两坐标由矩形四角夹住。$\bar B$ 的下界和 $\chi$ 的上界也用四角，另两侧分别用左上角、右上角的切平面。
由 $P_0-n_0\in X$ 得 $|P_0-Z|\le\sqrt{2E_0}$。对 $P_1-N(B)$，其 $v$ 投影非负，$n_1$ 投影非正，故 $Jn_1$ 投影非正。对 $D_2^{\rm pt}=P_2-L(\hat d)$，
$$
 0\le w\cdot D_2^{\rm pt}\le E_2/\alpha,\qquad
 -Jn_2\cdot D_2^{\rm pt}=(w\cdot D_2^{\rm pt}-t_c E_2)/t_s .
$$
这给出 (42) 的四个接触偏差界。计算中将 $s$ 在 $.0035$ 处分成两个闭区间。
这里无需真实 $d'$ 达到 $a$。在 $X=SY$ 上取 $Z=Sy$，按 (42) 前的两带归中和纵轴反射，其像点为
$$
       Q_Z=(-.5+E_0,\ d_R+(E_1+E_0/2)/r).
$$
在两个闭盒中均有 $\gamma(d_R-a)>p_x\sigma$。由 $Q_Z$ 的单位圆和 $p_E=(p_x,-\gamma)$ 得
$$
 h(p_E)\le1+p_E\cdot Q_Z
        \le1-p_x/2+p_x\sigma-\gamma d_R
        <1-p_x/2-\gamma a=1/2.
$$
令 $Q$ 为 $M(c)$ 的像。由于两坐标分别为
$$
 \begin{aligned}
 Q_x&=t_c/2-t_s c-U_0+E_0,\\
 Q_y&=t_s/2+t_c c+(V_0-U_0/2+E_1+E_0/2)/r ,
 \end{aligned}
$$
且 $q_E$ 两坐标正，丢掉三个非负项仍有
$q_E\cdot Q>.5+.0000330$。故 $X$ 转 $-\tau$、归中 $u,v$ 后作纵轴反射，便满足七主面、下弦、三段弧、右弧及上部。若 $g_X$ 在此角区间有根，取根时 $b'>0,\ \epsilon r/3>\epsilon^2/2$ 给倾斜面。否则取 $\delta_+$，只在实际倾斜面通过时结束。在这两种成功情形，附加斜面由 $Q$ 及新倾斜面给出。余下 $g_X(\delta_+)<0$ 且该角实际倾斜面失败。

### 5.3　两个姿态使用同一点的投影

此处固定 $\tau=\delta_+$。倾斜面拉回 $X$ 得到
$$
 \begin{gathered}
 m'=-n_2+\epsilon Jn_2=-\alpha'w+\mu'H_*,\quad
 \mu'=(t_s-\epsilon t_c)/(H_*\cdot k)>0,\\
 \alpha'=t_c+\epsilon t_s+\mu'H_*\cdot w>0,\quad
 B_c'= -\mu'(H_*)_y>0,\qquad \Psi=f+\epsilon(r/3+b_R).
 \end{gathered}
$$
令 $P'_2$ 为 $X$ 在 $m'$ 的实际支撑点。利用
$H_*\cdot(L(\hat d)-M(\chi))=1$、$N(B)\in X$，有
$$
 \begin{aligned}
 E'_2&=m'\cdot(L(\hat d)-P'_2)\\
 &=\alpha'(w\cdot P'_2+.5)+E'_{2H}+B_c'(c-\chi),\\
 E'_{2H}&=\mu'[1-H_*\cdot(P'_2-M(c))]\ge0,\qquad
 E_1\ge t_s(\bar B-B).
 \end{aligned}
$$
由于 $U_0-E_0,V_0+E_1$ 是反射前的两个平移投影，倾斜面的实际超额为 $-\Psi-(1-\epsilon/(2r))E_0-(1+\epsilon/(2r))E_1-E'_2>0$。因此
$$
         E'_{2H}+B_c'(c-\chi)+(1+\epsilon/(2r))t_s(\bar B-B)<-\Psi. \tag{43}
$$
$\Psi$ 中 $\beta,\chi$ 的系数就是最后两个正权重，故它联合凸。把实际点 $P'_2$ 用回普通角，将 $-R_xw$ 反射到 $X$，再将其像
$-u\cos x+Ju\sin x$ 写成 $-u,-H_*$ 的正组合，得到
$$
                    \delta_w\le s_x E'_{2H}/B_c'.
$$
具体地，$-H_*$ 的系数是 $s_x/(-(H_*)_y)$，且以 $P'_2$ 作单位圆心给 $h_{X-M(c)}(-H_*)\le E'_{2H}/\mu'$。两项权重的正性只需 $-(H_*)_y>.48$ 和 $1-x^2/2>x/.48$。

在矩形 $l\le s\le h',\ Q_-\le q\le Q$ 内，取 $\Psi$ 在 $(l,q_r)$ 的切平面，$q_r=.46$。令
$$
 H=-\partial_q\Psi(l,q_r)/e\in(0,3),\qquad
 q_0=q_r+\frac{\Psi(l,q_r)+\min(0,\partial_s\Psi(l,q_r)(h'-l))}{eH}.
$$
得 $0<-\Psi\le eH(q-q_0)$。以 $3B_mD/B_c'<.24$，可得
$$
       q-B_m\delta_w/e\ge q_0+.76\max(0,Q_--q_0).                 \tag{44}
$$
另用 $J_0=eH\max(0,Q-q_0)$，写 $\bar z=D_a-\chi$。由 (43)
$$
 \begin{aligned}
  B_-:=\min_{\rm corners}\bar B-J_0/[(1+\epsilon/(2r))t_s]
       &\le B\le\bar B\le b:=\bar B(l,Q),\\
  Z_-:=\max(D_a-D(\eta),\min_{\rm corners}\bar z-J_0/B_c')
       &\le z\le\bar z\le Z_+:=\bar z(h',Q).
 \end{aligned}                                                     \tag{45}
$$
这里用两凹函数在四角的下界与上边两个端点的切平面，程序每格核验相应偏导符号。$Z_-$ 允许再向下舍入。

### 5.4　第三姿态何时必定成功

若 $B\in[.0304,b],\ b\le.04616,\  .00063< D_a-D(\eta)\le z\le D_a-\chi(y)\le Z_+\le.0061$，取第 4 节的候选，取其中的 $\rho_*=.99720,\ \alpha_*=3.25,\ W=.000355$。若无根或 $\mathcal W(S)\le-W$，直接成功。否则 $.00063<S\le.01780$，故 $.413S>e$。此处
$$
 w_0=z-\left(.5+\frac{c-2B}{2r}\right)S+(c+.25/r)l_S+W+2.26 p_u
          \ge\mathcal W(S)+W>0 .
$$
由 (166) 得 $b'\le a-\alpha_*e+1.06w_0-.413(\rho_*-\rho)$。对 $m_*=y-L(\chi(y))$，由
$$
 0<.5+w\cdot y\le.5+w\cdot U+.00531\,w\cdot t
$$
仍有 $m_*\cdot k>.055$，因 $-C_Sw-Sk$ 是 $-w,-m_*$ 的正组合，后者系数为 $S/(m_*\cdot k)$，且 $h_{Y-L(c)}(-m_*)\le m_*\cdot k\,(c-\chi(y))$（取 $y$ 作圆心），故 $p_u\le S(c-\chi(y))$。用 $C_S=\sqrt{1-S^2},\ l_S=1-C_S,\ c_-=D_a-Z_+$，由 $2.26S<1$ 仍得 $w_0\le W_1(S)$。 具体地，用 $B\le b,\ 2.26S<1,\ -S/(2r)+l_S\le0$ 放缩 $w_0$。再将 (166) 代入 (L2)，由 $.413S>e$ 消去 $\rho_*-\rho$。利用 $p_u\le S(c-c_-)$，含 $c-c_-$ 的项恰好抵消。因而若第 4 节未成功，有
$$
 \begin{aligned}
 0&<W_1(S):=Z_+-K S+(c_-+.25/r)l_S+W,\quad K=.5+(c_--2b)/(2r),\\
 0&\le R(S):=l_S/2+S(a-\alpha_*e+1.06 W_1(S))
       +S(b-c_-)C_S+S((b+c_-)S+l_S)/(2r)-\rho_*e C_S .
 \end{aligned}
$$
比较 $R$ 时保留 $l'_S/2=S/(2C_S)\ge S/2$。两式的单调性由以下界保证
$$
 \begin{aligned}
  .55>K&\ge .5-.04616/r>.5\cdot.01780/.999,\\
 R'&\ge a-\alpha_*e-(2\cdot1.06\cdot.55-.5)\cdot.01780+.0304-D_a>0 .
 \end{aligned}
$$
这里 $K\le.5+(D_a-2\cdot.0304)/(2r)<.55$，$S$ 指第三姿态的旋转角正弦。
因此一旦某个 $0<S_0\le.01780$ 满足
$$
       W_1(S_0)<0,\qquad R(S_0)-1.06 S_0 W_1(S_0)<0,              \tag{46}
$$
两式不可能同时成立，第三姿态成功。核验程序只取至多五步的不动点候选，最后直接检查 (46)。上述推论不依赖候选的选法。的确，$W_1(S)>0>W_1(S_0)$ 强迫 $S<S_0$，于是 $R(S)<R(S_0)<0$，矛盾。

### 5.5　余下的普通角均不可能失效

对 (167) 全部闭格，若 $Z_+<D_a-D(\eta)$，或 (45) 中的 $Z_->Z_+$，由 $c\le D(\eta)$ 排除。由 (167) 算得 $(y-N(-\bar B))\cdot j>.28$ 仍成立。$s_x+\epsilon\cos x<.0083$，在 $-v,-(y-N(-\bar B))$ 两向上分解，第一项系数为正，因
$$
            1-D^2/2-D\epsilon-.0083/.28>0 .
$$
又有 $1-\epsilon/(2r)>.999,\ \sin x\left(.5+(d+c)/(2r)\right)>.648x$，最后一式用 $d>\eta$。

令 $v_u=\delta_u/x\in[0,x/2],\ D_b=b-D_a+a+z+D',\ \xi_b=(r/3-b)/T_0$。若 $L<30$，
$$
 L D_b\ge\xi_b
       \qquad\text{或}\qquad
 L[D_b+x/4-.648\epsilon-.999 v_u]\ge\xi_b .                        \tag{47}
$$
若 $LD_*=\xi_B$，直接得第一项。否则实际倾斜面取等。此时用 $n_*=y-N(-\bar B)$，$|n_*|=1$ 且 $n_*\cdot j>.28$。因 $s_x+\epsilon\cos x<.0083$，在 $-v,-n_*$ 上的分解仍为正，故原像上相对 $N(-B)$ 的超量至多 $(x+\epsilon)(\bar B-B)$。此处用 $y$ 为圆心，即 $h_{Y-N(-\bar B)}(-n_*)\le0$。用 (L1)、$1-\epsilon/(2r)>.999$ 和
$s_x(.5+(d+c)/(2r))>.648x$，消去 $B$ 即为第二项。

用第 5.2 节在 $.14$ 的切线上界 $\widehat D$，取
$$
 \begin{aligned}
 d_+&=\widehat D(c_-),\qquad D_0=b+d_+-c_--.648\epsilon,\\
 x_-&=\min\left\{.00765,\frac{e\xi_b}{b+d_+-c_-},
                 \frac{2e\xi_b}{D_0+\sqrt{D_0^2+e\xi_b}}\right\}.
 \end{aligned}
$$
因 $D$ 凹，(47) 推出 $x\ge x_-$。取以下下界
$$
 \begin{aligned}
 \underline h_t&=n\cdot U-eQ+(t_x+t_y/(2r))d_+-t_yc_-/r>.40,\\
 \Theta&=.49999[n\cdot U-eQ+ep(t\cdot U-h')+(A_m+B_m)/2]>A_m/2,\\
 N&=.999990(h_0+l+ep\,\underline h_t+a_n D'+b_n z)+\Theta x-A_m v_u .
 \end{aligned}
$$
由 (40)、(44) 有
$$
             q_0+.76\max(0,Q_--q_0)+pl+L N-C<0 .                   \tag{48}
$$
这里 $\sin x/x>1-D^2/6>.999990$ 且 $l_x/x^2\ge .5-D^2/24>.49999$。给 $LN$ 求共同下界。

1. $L=30$ 时取 $z=Z_-,\ D'=2.62e,\ x=.00765,\ v_u=x/2$。
2. (47) 第一项时，取 $x=x_-,\ v_u=x/2$，用 $\xi_b N/D_b$。
3. (47) 第二项时，用 $v_u=0,\ x\in\{x_-,.00765\}$ 的 $\xi_b N/(D_b+x/4-.648\epsilon)$ 及第 2 项下界的较小者。因为 $v_u=x/2$ 使分母更小，第 2 项仍适用，中间值按正分母仿射比或交叉相乘后的仿射插值处理。

第 2 和第 3 项只需取 $z\in\{Z_-,Z_+\},\ D'\in\{2.62e,\widehat D(D_a-z)-a\}$。这是包住实际 $(z,D')$ 的梯形四角。$\widehat D$ 是 $D$ 的仿射上界，且 $Z_-\ge D_a-D(\eta)$ 保证每个上端不低于 $2.62e$。若有向舍入放宽 $Z_-$，同样可用四点凸包。

每个剩余盒在 (48) 左边都有严格正的下界，与端行失败矛盾。

## 6　高段的 121 个闭格

假设普通角已经通过长段，第 4 节的第三姿态尚未直接成功。本节取 $p=\epsilon=e/(a+r/3)$。记 $D=30e=.00765,\ z=D_a-c,\ \Delta=D_a-a,\ \chi=2.054$。$x$ 是普通负转角的大小，$s$ 是第三姿态转角的正弦，$m=m_\ell$。

### 6.1　每格的插值方式

对 $i=39,\ldots,159$，读取 [arc218.json](arc218.json) 的 prices 第 $i-39$ 行（从零起算）$[i,A_i,B_i,C_i,S_i,U_i,V_i]$。以
$$
 l=i/2000,\qquad h=(i+1)/2000,\qquad l\le\ell\le h,\qquad t=2000\ell-i
$$
定义
$$
                      R(\ell)=10^{-8}[(1-t)A_i+tB_i].                  \tag{168}
$$
$C_i$ 为第 1.1 节和右支的共同上限，$S_i$ 是小 $B$ 的常数下界，$U_i,V_i$ 为一般式的两端下界，单位均为 $10^{-8}$。逐端取三者的最小值作为 $A_i,B_i$。$i\ge80$ 时只用 $.0061$，$70\le i<80$ 时入口本身不超过 $.00120<.00360$，其余保留 [joint255](../../../../../uw28/right74/right90/joint255.py) 的各档。共端可取两者中较大者，亦可另行下调或仅用部分方向。

### 6.2　普通角的投影

对 $y\in Y$，设
$$
 m'=R_x m,\quad p_0=1-m'\cdot(y-L(c)),\quad
 F=\frac{1+m\cdot L(D_a)-m\cdot\mathcal R y}{\ell}.
$$
$p_0\ge0$ 来自 $L(c)$ 的单位圆。记 $s_x=\sin x,\ l_x=1-\cos x$。用第 3 节的 $\delta_u,\delta_w\in[0,l_x]$ 和 $P=\mathcal R L(c)$，得到
$$
 \begin{aligned}
  w\cdot P&=-.5+\delta_w,\\
  k\cdot P&=c-\left(.5+\frac{2d-c}{2r}\right)s_x
          -(c+.75/r)l_x+(\delta_u+.5\delta_w)/r.
 \end{aligned}
$$
因 $d>\eta,\ c\le D(\eta)$，正弦系数在 $(.563,1)$。用 $c>.13055$，有
$(.75/r-.13055)/2+D/6<.370$。因此
$$
 F\ge z+.563x-.370x^2-\delta_w/l+p_0/\ell
 \ge z+.563x-T_lx^2+p_0/h,\qquad T_l=.370+.5/l .                  \tag{50}
$$
右边关于 $x$ 的显式部分递增。由 (162)，若 $x<D$ 则 $.4297e\le.1177x+.752x^2+.87ex+3e^2$，故 $x>.00085$。当 $z\ge.00565$，代入给 $F>.0061$。只需考虑 $z\le.00565$。
由 $D(D_a)=a$、凹性和 $-D'(D_a)<1.054$ 有 $d-a\le1.054 z$，其中 $D(\cdot)$ 表示接触函数，$D$ 不带参数时仍代表角上限。

### 6.3　小 $B$ 的逆向比较

若 $B\le b=.0304$，由第 2.1 节的 $d>a+.000673$ 得 $z>z_0=.000635$。令
$$
 E_b=p(r/3-b)-3e^2,\quad
 x_b(z)=\min\left(D,\frac{E_b}{b-\Delta+\chi z+.87e+.752D}\right).
$$
由 (162) 有 $x\ge x_b(z)$，$x_b(z_0)=D$，且在未截段
$x_b'\ge-\chi D^2/E_b$。故以 $\kappa=.57<1-.563\chi D^2/E_b$ 有
$$
      F\ge f_0+\kappa(z-z_0)+p_0/h,\qquad
      f_0=z_0+.563D-T_lD^2 .
$$
令 $m_*$ 为 $k$ 坐标 $l-D$、$w$ 坐标为正的单位向量。写
$$
 \sigma=\sin\delta=n_S\cdot k,\quad K_*= \sigma+B_c,\quad
 T_*=|n_S\cdot Jm_*|,\quad
 G_*=n_S\cdot(L(D_a-z_0)+m_*-U)+\sigma(b_0-b)+B_c(D_a-z_0-d_0).
$$
$m'$ 的 $k$ 投影在 $[l-D,.08]$。因 $\sigma>.08$，有
$n_S\cdot m'\ge n_S\cdot m_*,\ |n_S\cdot Jm'|\le T_*$。
将 $y-L(c)$ 沿 $m',Jm'$ 分解，切向分量的模至多 $\sqrt{2p_0}$。由 (35) 和 (161) 得
$$
    0\ge g_X(\delta)\ge G_*-K_*(z-z_0)-p_0-T_*\sqrt{2p_0}.
$$
代入 $F$ 下界，以 $K_*/(\kappa h)>1$ 配方，得到对整个闭格有效的常数
$$
       F\ge f_0+\frac{\kappa}{K_*}
           \left[G_*-\frac{T_*^2}{2(K_*/(\kappa h)-1)}\right]_+ .       \tag{51}
$$
取正部是因为另有 $F\ge f_0$。这里不要求 $Y$ 在初姿已于该法向违规。

### 6.4　两个转角的限制

以下 $B\ge.0304$，可用第 4 节。若其姿态未直接成功，则 $.00063<s\le.01780$ 且 $\mathcal W(s)>-W$，其中 $s$ 是第三姿态转角的正弦，$W=.000355$。当 $B\ge.051$ 时，在 $s=.0122,.01780$ 两端均有 $(.051+a-D_a)s-.75015s^2>e$，故凹性及 (164) 给出 $s<.0122$。当 $B<.051$ 时由 $c>D_a-.00565$ 及式 (164) 有
$$
          0<\mathcal W(s)+W\le.00565-.520s+1.347s^2+W .
$$
右边在 $[0,.01780]$ 递减，在 $.0122$ 已经为负。因此以下只需 $.00063<s<.0122$。

记 $b=1/(2r),\ K=.5+bD_a,\ V=B+z\le.11078+.00565<.1165,\ \eta_u=p_u/s$。由 (164) 及 $.5001(D_a+.25/r)<.216,\ H_x/H_y+.5/r<2.26$，有
$$
       W_0=(1-bs)z-(K-V/r)s+W+.216s^2+2.26s\eta_u\ge \mathcal W(s)+W>0 .     \tag{52}
$$
又有 $\eta_u\le.5001s$。
若 $x=D$，则按普通角上限 $D_*\le p(r/3-.0304)/D<.021$，从而 $B<.039$。若 $z>.00333$，代 (50) 即 $F>.0061$。其余由 $.970e\le.021s+.75015s^2$ 得 $s>.0075$。但 (52) 的 $W_0$ 满足
$$
 0<W_0\le .00333-\left(.5+\frac{D_a-.00333-.078}{2r}\right)s
                 +W+1.347s^2<0 ,
$$
矛盾。故以下只须处理 $x<D$。

令 $\rho_*=.99720,\ \alpha_*=3.25,\ \delta_s=\rho_*e,\ \Delta_s=\Delta+\alpha_*e$。

**第三角的第一项约束。** 写真实接触 $-(.5+\rho e)v+b'j$，$C_s=\sqrt{1-s^2},\ l_s=1-C_s$。由 (166)
$$
 b'\le a-\alpha_*e+1.06 W_0-.413(\rho_*-\rho).
$$
因 $.413s>e$，由 (L2) 的精确式可得
$$
 \delta_s\le
       (B-c+a-\alpha_*e+1.06W_0)s+p_u+(.337+bV)s^2 .
$$
具体地，上式二次部分的系数至多
$.5001(.5+\delta_s+(D_a-.0304+b).0122)+b(D_a+B)<.337+bV$。
因此
$$
              (1+bs)V\ge\Delta_s+\delta_s/s-.337s-\eta_u-1.06 W_0 .       \tag{53}
$$

**普通角的约束。** 设 $\delta_v$ 是 $Y$ 相对 $N(-B)$ 在
$-(\cos x-p\sin x)v-(\sin x+p\cos x)j$ 上的支撑值。按 (L1)，当 $xD_*<p(r/3-B)$ 时实际倾斜面取等。丢掉有利项后，再包括 $xD_*=p(r/3-B)$ 的情形，就有
$$
 p(r/3-B)-xD_*\le(x^2/4-\delta_w)_++\delta_v .                       \tag{54}
$$
这里 $1-p/(2r)>0$，故可删去 $-(1-p/(2r))\delta_u$。

$H=L(c)-M(D(c))$ 是单位向量。拉回 $-w$，有
$$
           -R_x w=-(\cos x+s_x(H\cdot w)/(H\cdot k))w+
                             s_x H/(H\cdot k).
$$
$H\cdot k>.48$，所以这是 $-w,H$ 的非负组合。真实点 $M(d)$ 的直径约束给
$$
       h_{Y-L(c)}(H)\le -H_y(D(c)-d),\qquad
       \delta_w\le 1.054 x(D(c)-d),
$$
由 $|L(c)-M(D(c))|^2=1$ 求导，有 $H\cdot k=H_y D'(c)$，故
$$
 -H_y/(H\cdot k)=-1/D'(c)<1<1.054 .
$$
这里 $-D'(c)\ge-D'(D_a-.00565)>1$。因此
$D_*\le B-\Delta+\chi z-\delta_w/(1.054x)$。取
$$
        Q=p(r/3-\Delta),\qquad \chi_*=\chi D/(D+p).
$$
由 (54) 换元得
$$
 B\ge\Delta+\frac Q{x+p}-\chi_*z+
        \frac{\delta_w/1.054-(x^2/4-\delta_w)_+-\delta_v}{x+p}.        \tag{55}
$$

### 6.5　同时保留两个圆的亏量

为支付 (56) 内的横向项，若 $l<.024$，由入口 $R\le.00107$。当 $z>.00107$ 时，(50) 已给 $F>R$。否则 $.5+(c-2B)/(2r)>.45$，代 (164) 得
$$
     0<\mathcal W(s)+W\le.00107-.45s+1.347s^2+W .
$$
此上界在 $[0,.01780]$ 严格递减，在 $.004$ 已经为负。因此只对横向项使用 $s_*=.004$（$l<.024$）和 $s_*=.0122$（$l\ge.024$），后续各项仍统一使用 $.0122$。

在每一法向格上固定正数 $\beta,\omega,d_q$，$\omega<.25$。令
$$
 \begin{gathered}
 \alpha=\sqrt{1-\beta^2},\qquad n_2=\alpha w+\beta k,\qquad
 L=n_2\cdot j=r\alpha-\beta/2>.25,\\
 D_1=|m'-\omega\ell n_2|,\qquad n_1=(m'-\omega\ell n_2)/D_1,\\
 q_1=1-n_1\cdot(y-L(c)),\qquad q_2=1-n_2\cdot(y-N(-B)).
 \end{gathered}
$$
此处 $L$ 不指角速率。两个 $q_i$ 均非负。由 $m'\cdot k\ge\ell-D$，若 $G_1=1-D/l-\omega\beta$，则
$$
 D_1(n_1\cdot k)/\ell\ge G_1,\qquad G_1 l>s_*(1+\omega h),
$$
后一式逐格核验。由 $D_1\le 1+\omega h$ 得 $n_1\cdot k>s_*\ge s$。由等宽性及 $y\in Y$，
$$
 h_{Y-L(c)}(-n_1)\le q_1,\qquad h_{Y-N(-B)}(-n_2)\le q_2 .
$$
$p_u$ 是在 $-C_s w-sk$ 方向相对 $L(c)$ 的支撑值。将法向拆成 $-w,-n_1$，后一项系数为 $s/(n_1\cdot k)$，前一项非负。对 $\delta_v$ 把法向拆成 $-v,-n_2$，后一项系数不超过 $(x+p)/L$，前一项由 $\cos x-p\sin x>4(x+p)$ 可知为正。因此
$$
         D_1 q_1/\ell\ge G_1\eta_u,\qquad q_2\ge L\delta_v/(x+p).          \tag{56}
$$

用 $N(-B)-L(c)=(.25-rB)w-(r/2+D_a-B/2-z)k$ 精确拆开 $p_0$，
$$
 \frac{p_0}\ell
   =\frac{1-D_1}\ell+\omega(-1-\alpha/4+\beta(r/2+D_a))
            +\omega(LB-\beta z)+D_1q_1/\ell+\omega q_2 .
$$
令
$$
 \begin{aligned}
 f(y)&=\alpha\sqrt{1-y^2}+\beta y,\qquad
 g(y)=\beta\sqrt{1-y^2}-\alpha y,\qquad \tau=.83\omega,\\
 G(y)&=\omega(-1-\alpha/4+\beta(r/2+D_a))+
         \frac{\omega f(y)-(\omega^2+\tau^2)y/2}{1-\tau y},\\
 M&=.563-\omega g(l)/(1-\tau h),\qquad
 T=.370+\omega f(h)/(2(1-\tau h)).
 \end{aligned}
$$
因 $g(h)>0$，有 $n_2\cdot m'=f(\ell)\cos x-g(\ell)\sin x\ge f(\ell)-g(l)x-f(h)x^2/2$。在 $1-\tau\ell$ 用平方差上界
$2(1-\tau\ell)D_1\le (1-\tau\ell)^2+D_1^2$。
由 (50)、(56) 得
$$
 F\ge G(\ell)+Mx-Tx^2-\delta_w/l
          +(1-\omega\beta)z+\omega L[B+\delta_v/(x+p)]+G_1\eta_u .       \tag{57}
$$
$G$ 在本格凹。对分式部分求两阶导数，因 $f^{\prime\prime}(y)\le-\alpha,\ f^\prime(y)\le\beta,\ f(y)\le1$，只需逐格验证
$$
           \alpha(1-\tau h)>2\tau(\beta+\tau/(1-\tau h)).
$$

### 6.6　分开普通角和第三角

设
$$
 \lambda=\omega L-d_q>0,\qquad
 \gamma=1-\omega\beta-\chi_*d_q-\lambda>1.06\lambda .
$$
把 (57) 的 $\omega L[B+\delta_v/(x+p)]$ 分成 $\lambda B$、$d_q$ 所乘的同一括号及非负余量。对中间项用 (55)，再写 $B=V-z$。得到
$$
 F\ge G(\ell)+\mathcal X+\mathcal S,\qquad
           \mathcal S=\lambda V+\gamma z+G_1\eta_u ,
$$
$$
 \mathcal X=M x-T x^2-\delta_w/l+
       d_q\left(\Delta+\frac{Q+\delta_w/1.054-(x^2/4-\delta_w)_+}{x+p}\right).
$$

**普通角 $\mathcal X$。** 对 $\delta_w\in[0,x^2/2]$ 是凹函数，可取两端较小者。令 $u=1/(2\cdot1.054)$，两端均为 $J(x)=M'x-T'x^2+d_q(K'+Q'/(x+p))$，参数为

| 端点 | $M'$ | $T'$ | $K'$ | $Q'$ |
|---|---:|---:|---:|---:|
| $0$ | $M-d_q/4$ | $T$ | $\Delta+p/4$ | $Q-p^2/4$ |
| $x^2/2$ | $M+d_qu$ | $T+.5/l$ | $\Delta-pu$ | $Q+p^2u$ |

任取参考点 $x_0>0$，核验
$$
       C=\frac{d_q Q'}{(D+p)(x_0+p)^2}-T'>0.
$$
展开倒数得 $J(x)\ge J(x_0)+J'(x_0)(x-x_0)+C(x-x_0)^2$，故下界为
$J(x_0)-J'(x_0)^2/(4C)$。两组的较小下界记为 $X_*$。

**第三角 $\mathcal S$。** 将 (52) 对 $z$ 解出，记 $t=b\lambda+\gamma/r$，
$$
 \mathcal S=\frac{(\lambda-ts)V+\gamma(Ks-W-.216s^2+W_0)}{1-bs}
           +\left(G_1-\frac{2.26s\gamma}{1-bs}\right)\eta_u .
$$
逐格有 $G_1>\lambda+2.26(.0122)\gamma/(1-.0122b)$。当 $\lambda-ts\ge0$ 时，代入 (53)。由于
$\gamma>1.06\lambda$，$\eta_u$ 和 $W_0$ 的合并系数都非负。得到
$$
 \mathcal S\ge
 \frac{\gamma s(1+bs)(Ks-W-.216s^2)
       +(\lambda-ts)(\Delta_s s+\delta_s-.337s^2)}{s(1-b^2s^2)} .       \tag{58}
$$
右边分子至少为
$\lambda\delta_s+C_1 s+C_2 s^2+C_3 s^3$，其中
$$
 \begin{aligned}
 C_1&=\lambda\Delta_s-t\delta_s-\gamma W,\\
 C_2&=\gamma(K-bW)-\lambda(.337)-t\Delta_s>0,\\
 C_3&=\gamma(bK-.216-.216b\cdot.0122)+t(.337)>0.
 \end{aligned}
$$
以下 $s_*$ 改指独立的代数参考数。对任何 $s_*>0$，$s^3\ge2s_*s^2-s_*^2s$。再用算术几何平均得分子至少为 $s S_*$，其中逐格核验
$$
          S_* = C_1-C_3s_*^2+
                        2\sqrt{\lambda\delta_s(C_2+2 C_3s_*)}>0 .
$$
故 $\mathcal S\ge S_*$。若 $\lambda-ts<0$，直接代入 $V\le.1165$，得到
$$
 \mathcal S\ge.1165\lambda+
    \frac{\gamma[(K-.1165/r)s-W-.216s^2]}{1-bs}.
$$
右边随 $s$ 递增，因为 $.5-.1165/r-bW-2(.216)(.0122)>0$。在 $s=\lambda/t$ 处它与 (58) 的右边相等。前一分支是对一切 $0<s\le\min(.0122,\lambda/t)$ 的代数下界，并不要求在接点真有姿态。故这一分支仍有同一个 $S_*$。

综上，在每格内 $\mathcal X,\mathcal S$ 各自的实际角可以不同，仍有
$$
                     F\ge G(\ell)+X_*+S_* .                            \tag{59}
$$
右侧凹，故下界可以在两端向下舍入再插值。它和 (51)、公共入口以及右侧限额共同给出 (168)。

14 组参考值只用于选择 $(\beta,\omega,d_q)$，在每个闭格中点作有理线性插值，再令 $\alpha=\sqrt{1-\beta^2}$。
普通角从零开始重复四次 $x_0\gets\min(D,\sqrt{d_qQ'/(M'-2T'x_0)}-p)$。第三角先取 $s_*=\sqrt{\lambda\delta_s/C_2}$，再更新一次 $s_*\gets\sqrt{\lambda\delta_s/(C_2+2C_3s_*)}$。这些数都仅为估计中的参考值，证明不使用迭代收敛或最优性。每个条件都在最终常量上以向外舍入区间复核。

## 7　共同结论与核验

在第 2 节的任意一次直接成功情形，固定所选的手性。若两手都在上部失败并进入 (161)，第 3 节固定一个普通角。此角已有七主面、倾斜面、附加斜面、三段下弧、下弦、右弧和整个低段。长段若失败，第 5 节的临界姿态或第 4 节的成功姿态均能一次给出整表。否则，在第 6 节的推导中，若存在一个第 4 节的成功姿态，就选择它，它的 $c'<.123$ 保证全部上部。若不存在这样的姿态，(51) 和 (59) 逐点应用于第 3 节的同一普通角，保证该角在所有高段闭格中同时成立。由此完成第 1 节的结论。

### 7.1　区间与有限比较

在本文件所在目录，逐个执行下列命令。Python 仅使用标准库和包内模块。输出是 JSON，须检查程序正常结束及 `status` 为 `PASS`。命令只把结果写入标准输出。表中的拒绝测试是人为破坏常量或边界的独立对照，不计入证明分支数。

    python -B -I -S -W error -X utf8 -u entry215.py
    python -B -I -S -W error -X utf8 -u carry216.py
    python -B -I -S -W error -X utf8 -u ceiling217b.py
    python -B -I -S -W error -X utf8 -u arc218.py
    python -B -I -S -W error -X utf8 -u transfer223.py
    python -B -I -S -W error -X utf8 -u left255v.py

| 核验程序 | 核验内容 | 拒绝测试 |
|---|---|---:|
| [entry215.py](entry215.py) | 第 1 至 3 节，104 个入口比较，32 个位移比较 | 11 |
| [carry216.py](carry216.py) | 第 4 节，67 个比较和四个端点 | 9 |
| [ceiling217b.py](ceiling217b.py) | 第 5 节，90 个常量比较，744 个闭盒 | 9 |
| [arc218.py](arc218.py) | 第 6 节，57 个常量比较，121 个闭格 | 11 |
| [transfer223.py](transfer223.py) | 附录 A，12 个常量比较和本步长的七个二次式 | 7 |
| [left255v.py](left255v.py) | $\Gamma$ 切线、左右共用参数、121 格的两端和多边形行的参数范围 | 11 |

第 5 节在 $s\in[-.00531,.01320]$ 按长度 $.0004$ 从左到右取格，最后一格长 $.00011$，共 47 格。$q$ 的分点为 $0,.36,.46,.50,1.486$。从 $47\cdot4=188$ 个初始盒出发，分裂 278 次，每次保留两个闭子盒的公共边。故共检查 $188+2\cdot278=744$ 个盒，叶盒为 $188+278=466$ 个。其中 72 个由 $q_0>Q$ 排除，28 个由高度区间排除，212 个由 (46) 保证第三姿态成功，154 个的 (48) 左侧下界均大于 $.00003160$。所有取界采用闭盒，临界角的实际根由连续性保证。

### 7.2　与 499 行表格的对照

[arc218.json](arc218.json) 的每行必须与第 6 节的计算一致，分母是 $10^8$。例如 $i=159$ 的两端为 $.00594623,.00600809$，后者是全表的最大值。程序 [left255v.py](left255v.py) 检查该文件与 [joint186.py](../../../../../poly58/joint186.py) 中约定的 SHA-256 一致，逐格核对 $i=39,\ldots,159$ 的顺序、两端取小关系、第 1.1 节与右支的上限，以及低段十三个区间和十条右弧直线的精确值。末两条斜率分别为 $3.284,3.184$。附录 A 对应的九条上界也一并核对。

[compact186.json](../../../../../poly58/compact186.json) 中与本步长直接相关的 418 行含倾斜面 1 行、高低合并的 G 段 94 行、长段 39 行、右弧 275 行和右弧折点 9 行。右弧通常记录的是 $\ell=x/\sqrt{1+x^2}\le .157$，折点记录的则是相邻直线交点的 $x$。它们逐项按对应参数检验范围。其余 81 行由固定主面、附加斜面、三段下弧及下弦给出。本节只核对定理条件与实支撑的参数。由实支撑作有理外放、求交及核算面积另见主证明。

## 附录 A　正负转交接的七个二次式

本附录取 $e=.000255$。在[右支](../../../../../uw28/right74/right90/RIGHT255V.zh.md)第 6 节中，先按其推导令 $C=B$。下式中 $\Delta$ 对应该节的 $\widehat\Delta$，$O=-S_{oB}$，$Z=Z(B)$。取 $0\le x\le .157/\sqrt{1-.157^2}$。只需 $P$ 不超过第 1.1 节右弧表的前八条直线与 $.995+3.35x$ 的下包络。这由 $.99120+3.284x\le.995+3.35x$ 保证。这里的较宽条件只用于证明交接。

### A.1　单变量目标

在 $2e\le B\le D_2$ 令
$$
\begin{aligned}
 T&=\sqrt{2\gamma B}-p_xB,\quad Q=N(a)+q,\quad
 g=Q_y+q_x T-\sqrt{1-(Q_x+1/2-q_y T)^2},\\
 S_1&=q_x+q_y/(2r),\quad G=q_y/r,\quad S_0=q_y(Q_x-a/r)-q_xQ_y,\\
 Z&=S_0+(S_1-G)g+G(2a-B)-T,\quad
 O=-S_0-S_1g-GB+T,\\
 h&=(r/3-a+B)/(r/3+a)-13e,\quad
 \Delta=2a-2B-g,\quad \Delta_-=2a-2B-.056,\\
 M&=(.5+(g+a-B)/(2r))/\Delta,\qquad \lambda=B/e.
\end{aligned}
$$
这里 $a\in[.125310885334,.125310885335]$，$p=(p_x,-\gamma)$，$q=R_{\pi/3}p$，$r=\sqrt3/2$。令
$$
 W=\max_x(P(x)-\lambda x),\quad
 V=\min(1,W+.751e/\Delta_-^2),\quad
 \delta=.751eV^2/\Delta_-^2,\quad
 f=\max_x\frac{P(x)-\lambda x+\delta}{1+Mx}.
$$
$P(0)=0$，故 $f\ge0$，增大 $P$ 只会使 $f$ 不减。以下直接令 $P$ 等于上面的九线包络。要证
$$
 \mathcal F=hZ-f[O]_+
        -e\frac{\Delta}{\Delta_-^2}\left(.541h^2+.696 f^2\right)>0 .       \tag{181}
$$
这是右支 (19) 乘正数 $\Delta$ 的结果。

### A.2　两个一次界

任选下表一行，$m=(1-u^2)/(2u)$。各行都满足 $m>q_x/q_y$。使用 $\sqrt{1-z^2}\le u+m-mz$，这是 $1+m^2=(u+m)^2$ 与柯西不等式的直接结果。以 $z=Q_x+.5-q_yT$ 代入，再以算术几何平均不等式上估 $T$，得
$$
 \begin{aligned}
 T&\le t=k/2+(.471621/k-.881801)B,\\
 g&\ge d=.157495-u-.009187m+(.849336-.527853m)t .
 \end{aligned}
$$
于是
$$
 \begin{aligned}
 Z&\ge Z_i=.048932+.544581d+.609511(.250621-B)-t,\\
 [O]_+&\le O_i=t-.048932-1.154092d-.609511B.                    \tag{182}
 \end{aligned}
$$
下标 $i$ 指所选行，$d$ 是仿射下界。证明 (182) 时先代 $g\ge d$ 再对系数舍入，每行的 $d<0$ 和 $O_i>0$ 只需核 $B=0,.0153$。所有系数均由 $a$ 的上述区间及 $.866025403784<r<.866025403785$ 导出。两行辅助数据记作 $\mathrm{G},\mathrm{T}$。

| $i$ | $k$ | $u$ |
|---:|---:|---:|
| G | .1107 | .178 |
| T | .04354 | .126 |
| 1 | .0882 | .163 |
| 2 | .086 | .162 |
| 3 | .0783 | .156 |
| 4 | .0707 | .15 |
| 5 | .0669 | .147 |
| 6 | .0614 | .142 |
| 7 | .0562 | .138 |

取 $\mathrm{G}$ 行，在 $0\le B\le.0153$ 检查两端得
$$
 T<.108,\quad g>-.109,\quad \Delta<.33,\quad Z>.026,\quad [O]_+<.174.
$$
又有 $g\le g(0)<.023$，故 $\Delta>0$。由于 $a-.0153>.109$，
$$
 M>1.5,\qquad
 \Delta_->.1634,\qquad
 \frac{\Delta}{\Delta_-^2}<12.5,\qquad
 .391<h_-:=.394612+2.415540B-13e<h<.432.                    \tag{183}
$$

这里 $g$ 的单调性沿用右支第 6 节的导数证明。对 $\Delta$ 的上界，可把 $\mathrm G$ 给出的 $g$ 的一次下界代回 $\Delta$，再核区间的两端。

### A.3　把角量换成仿射函数

设 $L=28.2e$，则 $.751e/\Delta_-^2<L<.0077$。由 (183)、$\lambda\ge2$ 以及 $P(x)\le .995+3.35x$，有 $f<1.003$。由于 $0\le V\le1$、$W\le f(1+.16M)$，
$$
 \delta\le L V^2\le L(W+L)\le L^2+Lf(1+.16M).                    \tag{184}
$$
正分母的一次分式在每片单调或常数，故 $f$ 取自端点或交点。把九条线依次记作 $0,\ldots,8$，相邻交点横坐标记作 $x_1,\ldots,x_8$，纵坐标记作 $y_i=P(x_i)$。直接相除得 $x_1>.16L$，交点严格递增，且 $x_8>.031$。

* 若在 $x=0$ 取到最大值，则 $f=\delta<.0077$，用 (183) 和 $\mathrm{G}$ 行的 $Z,[O]_+$ 即有 (181)。
* 若在 $x_i$ 取到最大值且 $1\le i\le7$，代入 (184) 后，左边为 $f[1-L+(x_i-.16L)M]$，因此
$$
              f\le F_i(B):=\frac{y_i+L^2-(B/e)x_i}{1+1.5x_i-1.24L}.
$$
由 (182)、(183)，使用 $Z>0$、$0<h_-\le h$，得
$$
 \mathcal F\ge h_-Z_i-F_iO_i-
                12.5 e\big(.541\cdot.432^2+.696 F_i^2\big)
              =A_i B^2+D_iB+C_i.                                \tag{185}
$$

对每一项只需核 $A_i>0$ 及 $C_i-D_i^2/(4A_i)>10^{-4}$。乘 $10^{12}$ 向下取整的七个下界依次是
$$
          488724995,\ 384174822,\ 432432446,\ 351829997,\ 512057658,\ 983480817,\ 313065507 .
$$

* 余下可设 $x\ge x_8$。若 $\lambda\ge7.42$，则 $P(x)-\lambda x+\delta$ 在 $x\ge x_7$ 不增，分母递增，最大值非负，已由前面的情形覆盖。否则 $B<7.42e< b_*=.00201$。因 $x>.031$，从 $\lambda\ge2$ 得
$$
 f\le\frac{.995+.0077+(3.35-\lambda)x}{1+1.5x}
   \le F_*(B):=\frac{.995+.0077+(3.35-B/.000270)\cdot.031}{1+1.5\cdot.031}.
$$
第二步先在原 $\lambda$ 下由单调性取 $.031$，再以 $.000270$ 替换分母中的 $e$。使用 (182) 的 $\mathrm{T}$ 行，在 $[0,b_*]$ 有 $Z_{\mathrm T}$ 递减且为正，$F_*O_{\mathrm T}$ 是凹二次式，在 $b_*$ 的导数为正。于是
$$
 \mathcal F\ge .391Z_{\mathrm T}(b_*)-F_*(b_*)O_{\mathrm T}(b_*)
  -12.5\cdot.000270(.541\cdot.432^2+.696\cdot1.003^2)>.0014 .
$$

[transfer223.py](transfer223.py) 依靠标准库以整数分数核验 (182) 至 (185)，在 $B=0,1,-1$ 读取多项式系数。后两点只用来恢复二次式。使用输出中 `lower["255"]` 的七项、12 个常量检查及 7 个拒绝测试。
