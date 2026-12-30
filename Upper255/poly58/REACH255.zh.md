# 附加斜面、平衡根与额外转角

本文给出[右支](../uw28/right74/right90/RIGHT255V.zh.md)需要的四个几何结论。§1 控制静止时附加斜面失败的接触点，§2 直接处理短角，§3 在短角端点同时保证倾斜面。§§4–5 处理两种手性都在附加斜面失败且 $\Delta<.0008$ 的情形。每次得到的支撑均属于同一终姿。

为避免混淆，文中的倾斜面先用辅助步长 $e_0=.0001$。若此面成立，与 $-2w=-v-2rj$ 上的支撑 $1$ 作凸组合，就有目标步长 $e=.000255$ 的倾斜面，因为 $1/2+2r^2/3=1$。这一推论只在 $\pm w$ 已归中时使用。附加斜面在全篇固定。

## 1　参数与静止失败

取 $J(x,y)=(-y,x)$，$R_x$ 表示逆时针转 $x$ 弧度，$S$ 表示关于 $v$ 轴的反射，$S_y$ 表示纵轴反射。设
$$
\begin{gathered}
 r=\sqrt3/2,\quad u=(1,0),\quad v=(1/2,r),\quad w=v-u,\qquad j=Jv,\quad k=-Jw,\\
 p=(p_x,-\gamma)=\frac{(1-4a^2,-4a)}{1+4a^2},\qquad q=R_{\pi/3}p,\\
 M(d)=(-1/2,d),\qquad N(b)=-v/2+bj,\qquad L(c)=-w/2+ck,\\
 \epsilon_0=e_0/(a+r/3),\quad \alpha=\epsilon_0/(2r),\quad
 \beta=.005746 .
\end{gathered}
$$
$K$ 为等宽一紧凸体，$h_K$ 为齐次支撑函数。以 $A^-,C^+,C^-,E^+,E^-$ 依次表示在 $Sq,p,-S_y q,-q,S_y p$ 五个单位法向的支撑减 $1/2$。七主面、辅助倾斜面及附加斜面分别为
$$
\begin{gathered}
 h_K(\pm u)=h_K(\pm w)=1/2,\qquad h_K(v)\le1/2,\qquad C^+,E^+\le0,\\
 h_K(-v-\epsilon_0 j)\le1/2+\epsilon_0 r/3,\qquad
 h_K(-q-\beta Jq)\le1/2+\beta(a-\delta).
\end{gathered}                                                       \tag{1}
$$
六向归中指 $h_K(\pm u)=h_K(\pm v)=h_K(\pm w)=1/2$。此时简写 $K=(d,b,c)$，分别表示在 $-u,-v,-w$ 的实际接触为 $M(d),N(b),L(c)$。因相反支撑间宽为一，两接触的法向差已为一，直径限制迫使切向差为零，故每个方向的接触唯一。体内任一点的闭单位圆盘包含全体。

### 参数的精确定义

本篇用的 $a$ 为下列精确有理数，与主证明相同。
$$
 a=.125310885334202342200325408937543146313652273124842738957858 .
$$
把 $t\in[.0051,.00511]$ 代入下式，
$$
\begin{aligned}
 Z_*(t)&=N(a)+tJq,\qquad m_x(t)=1/2-Z_*(t)_x,\quad m_y(t)=\sqrt{1-m_x(t)^2},\\
 D_s(t)&=Z_*(t)_y+m_y(t),\quad \cos\lambda(t)=1-\gamma t,\quad 0<\lambda(t)<\pi/2,\\
 b_*(t)&=a+p_x t-\sin\lambda(t),\\
 A(t)&=1/2+\epsilon_0 D_s(t)-(1+\alpha)\gamma t,\\
 G(t)&=(1+\alpha)(a+p_x t)+(1-\alpha)b_*(t)-D_s(t)-\epsilon_0/2,\qquad
 R=1/2-\epsilon_0 r/3 .
\end{aligned}
$$
定义 $\delta=d_*$ 为 $A(t)^2+G(t)^2=R^2$ 在该区间中的根。由
$$
 D_s'=q_x-q_y m_x/m_y,\qquad b_*'=p_x-\gamma\cot\lambda
$$
算得 $2(AA'+GG')<-.94$。左减右在下列左、右端分别严格为正、负，因此根存在且唯一。
$$
 .0051057893911894487378681867<\delta<.0051057893911894487378681868 .
$$
下文省略自变量时均取 $t=\delta$。这里 $A,G,R$ 都正，取
$$
 \cos x_* = A/R,\qquad \sin x_* = G/R,\qquad
           \lambda<x_*<X_0=.0964 .
$$
上界由 $\sin x_*<X_0(1-X_0^2/6)$ 确认。§5 会用到根的精确等式，不能代入根区间的中点。

### 两支撑的比较

以 $N(a)+\sigma q+tJq$ 表示点。由 $q\cdot N(a)=-1/2,\ Jq\cdot N(a)=-a$，该点满足 $-q$ 面、辅助倾斜面、附加斜面依次等价于
$$
 \sigma\ge0,\qquad t\ge-k_0-l_0\sigma,\qquad
 \sigma+\beta t\ge\beta\delta,\qquad
 k_0=\frac{e_0}{\gamma+\epsilon_0p_x},\quad
 l_0=\frac{p_x-\epsilon_0\gamma}{\gamma+\epsilon_0p_x}.
$$
因等宽一，所有点的 $\sigma$ 的最小值为 $h_K(q)-1/2$。故辅助倾斜面成立时，$h_K(q)-1/2\ge.000031$ 足以保证附加斜面，所需比较为
$$
                  \frac{\beta(\delta+k_0)}{1-\beta l_0}<.000031 .
$$

### 失败时的接触界

设 $X=(d,b,c)$ 六向归中，满足 $E^+\le0$。取 $q$ 的真实接触 $Q=P_q+\sigma_0 q+t_0Jq$，其中 $P_q=N(a)+q$。若 $Z=N(a)+\sigma q+tJq$ 是对 $-a_1 q-a_2Jq$ 的真实接触且 $a_1,a_2>0$，则
$$
 0\le\sigma_0\le\sigma,\qquad 0\le t_0-t\le\sqrt{2\sigma},
 \qquad p_x\sigma+\gamma t\ge0 .
$$
第二式用 $Q-q$ 的支撑比较与 $|Q-Z|\le1$，末式用 $v=p_xq+\gamma Jq$ 及 $v\cdot Z\ge-1/2$。由 $|M(d)-Q|\le1$，当 $t_0\le.108$ 时
$$
 d\ge f(t_0),\qquad f(t)=P_{q,y}+q_xt-\sqrt{1-(P_{q,x}+1/2-q_yt)^2}.
$$
确实，水平差 $P_{q,x}+1/2-q_y t_0+q_x\sigma_0$ 为正，用 $\sigma_0=0$ 只放弱下界。根号内的横差 $P_{q,x}+1/2-q_y t$ 在所需范围大于 $q_x$，故 $f$ 在其可行域上递减且凸。

若附加斜面在静止时失败，取 $a_1=1,a_2=\beta$，则 $\sigma+\beta t<\beta\delta$。于是
$$
 \sigma<\bar\sigma=\frac{\beta\delta}{1-\beta p_x/\gamma}<.000030,
 \qquad t_0<t_*=\delta+\beta/2<.00798,\qquad d>f(t_*)>.001 .
$$
这里用了 $t+\sqrt{2\beta(\delta-t)}\le\delta+\beta/2$。再取
$$
 m_x^0=3/4+ra,\quad m_y^0=\sqrt{1-(m_x^0)^2},\quad
 D_a=(-r+a)/2+m_y^0,\quad D=.14252 .
$$
单位向量 $m^0=(m_x^0,m_y^0)$ 正是 $(1/2,D_a)-N(a)$。写 $d_x^0=m^0\cdot q>0,\ d_y^0=m^0\cdot Jq<0$。由于 $(1/2,d)$ 至 $Z$ 的距离至多一，沿 $m^0$ 投影得
$$
             d\le D_a+(d_x^0-d_y^0p_x/\gamma)\bar\sigma/m_y^0<D .
$$

对任意法向 $i$ 简写 $i_{-x}=R_{-x}i$，并记 $s=\sin x,\ C=\cos x,\ L_x=1-C$。对 $0\le x\le X_0$ 有
$$
 v_{-x}\cdot(Z-Z_*)\le
  -[(\gamma-\beta p_x)C-(p_x+\beta\gamma)s]\,(\delta-t)\le0 .
$$
因为 $v_{-x}\cdot q=p_x C+\gamma s>0$，$v_{-x}\cdot Jq=\gamma C-p_x s$，且方括号为正。取 $x=\lambda$，用 $N(b_*)+v-Z_*=v_{-\lambda}$ 和 $|N(b)+v-Z|\le1$ 得
$$
 b\ge b_*+R_v(\delta-t)>b_m=.06045,\qquad
 R_v=\frac{(\gamma-\beta p_x)\cos\lambda-(p_x+\beta\gamma)\sin\lambda}
             {\sin\lambda}>0 .
$$
对 $x\le\lambda$，把 $v_{-x}$ 表示成 $v,v_{-\lambda}$ 的非负组合，后者的支撑至多为 $v_{-\lambda}\cdot(N(b_*)+v)$。对 $x\ge\lambda$ 取 $Z$ 的单位圆。合并得
$$
 h_X(v_{-x})\le C/2-b_m s+\mathcal E(x),\qquad
 \mathcal E(x)=1-\cos\!\big(\max(0,x-\lambda)\big).
$$

### 两手同时失败

若 $S_yX=(d,c,b)$ 也在附加斜面静止失败并满足 $E^+\le0$，用上标 $*$ 表示另一手的接触参数，如 $\sigma^*,t^*$。取
$$
 m=(-m_x,m_y)=M(D_s)-S_yZ_*,\qquad
 d_x=m_xq_x+m_yq_y>0,\qquad d_y=m_yq_x-m_xq_y<0 .
$$
以 $S_yZ^*\in X$ 为单位圆心，沿 $m$ 投影得
$$
 \begin{aligned}
 h_X(m)&\le m\cdot M(D_s)+d_x\sigma^*+d_y(t^*-\delta)
          \le m\cdot M(D'),\\
 D'&=D_s+R_d(\delta-t^*),\qquad R_d=(d_x\beta-d_y)/m_y .
 \end{aligned}
$$
这里 $D'$ 是一个数。由 $t^*\ge-p_x\bar\sigma/\gamma$ 和常数核，
$$
 \begin{gathered}
 D_s\le D'<D,\qquad d\le D',\qquad 0<R_d<R_v-5,\\
 c\ge b_*+R_v(\delta-t^*),\qquad c-D'\ge b_m-D_s .
 \end{gathered}                                                       \tag{2}
$$
最后一行保留了同一个 $t^*$。此外 $m_y>X_0$，故 $-u_{-x}$ 是 $-u,m$ 的非负组合。这两条支撑上界直线的交点为 $M(D')$，于是 $h_X(-u_{-x})\le C/2+D's$。

## 2　短角时直接拉回附加斜面的法向

设 $X=(d,b,c)$ 满足 $E^+\le0,\ b,c\le a,\ -.109\le d\le.159,\ t_0\le.108$。本节不要求附加斜面在静止时失败。定义
$$
 H=.99863 e_0,\qquad x_0(d)=
 \begin{cases}
 H/(2a-d),&d<.024,\\
 .000426,&d\ge.024.
 \end{cases}
$$
两档均有 $0<x_0<.000442$。将 $X$ 正转 $x$，以平移 $T$ 使 $Y_x=R_xX+T$ 在 $\pm u,\pm w$ 归中。记 $T_i=i\cdot T$，本节和下节简写 $L=L_x$。对 $i=u,w$ 分别用其原接触点及对径点的单位圆，得
$$
 |T_u-ds|\le L/2,\qquad |T_w+cs|\le L/2 .                             \tag{3}
$$
例如归中给 $T_u=1/2-h_X(u_{-x})$。用正向接触 $(1/2,d)$ 得 $h_X(u_{-x})\ge C/2-ds$，用负向接触 $M(d)$ 的圆得 $h_X(u_{-x})\le1-C/2-ds$。另一轴同理。

**结论。** $x_0(d)\le x\le.0011$ 时，$Y_x$ 满足附加斜面。

取 $X$ 在 $R_{-x}(-q-\beta Jq)$ 上的实际支撑点 $Z=N(a)+\sigma q+tJq$。这里的 $Z$ 可随转角改变。因拉回方向为
$$
                  -(C+\beta s)q-(\beta C-s)Jq
$$
且两括号都正，与体内点 $Q-q$ 比较仍得到 $0\le t_0-t\le\sqrt{2\sigma}$ 及 $p_x\sigma+\gamma t\ge0$。令
$$
 S'=q_x+q_y/(2r)-\beta(q_y-q_x/(2r)),\qquad
 G'=(q_y+\beta q_x)/r,\qquad
 A'=a(1-G')-\beta/2 .
$$
$S',G'$ 都正，$(-q-\beta Jq)\cdot T=-S'T_u-G'T_w$。由 (3) 和 $c\le a$ 得附加斜面的超额上界
$$
 \beta\delta-(A'+S'd)s+
 \big((S'+G'-1)/2-\beta a\big)L
 -(C+\beta s)\sigma-(\beta C-s)t .
$$
记 $t_+=\max(0,t),\ y=\sqrt{2\sigma},\ \zeta=1-\beta p_x/\gamma,\ \tau=.192$。因为
$$
 C+\beta s-(\beta C-s)p_x/\gamma=\zeta C+(\beta+p_x/\gamma)s\ge\zeta,
$$
用 $s\ge x-x^3/6$ 和 $L\le x^2/2$ 后，上式至多
$$
 \beta\delta-x(A'+S'd)+\tau x^2-[\beta(1-x^2/2)-x]t_+-\zeta y^2/2 .  \tag{4}
$$
确实，二次项所需系数不超过
$((S'+G'-1)/2-\beta a)/2+(A'+.159S')\cdot.0011/6<.192$，当 $A'+S'd<0$ 时用 $s\le x$ 即可。

对给定 $x$ 取得的 $t_+,y$ 保持固定。表达式 (4) 关于角参数是凸二次式。下述两端估计对满足 $t_0\le t_++y$ 的这组数同时成立，所以即使实际接触点随角度变动，端点比较仍然足够。

取 $s_0=.001755,\ d_s=f(s_0),\ L_s=-f'(s_0)$，得 $d\ge d_s+L_s(s_0-t_+-y)$。这里先对可行点 $t_0$ 用 $f$ 的切线，再用 $t_0\le t_++y$。定义
$$
 P(t)=\frac{H(A'+2aS')}{2a-t}-S'H-\frac{\tau H^2}{(2a-t)^2},\qquad
                 \mu=L_sP'(d_s).
$$
低档上 $P(d)=x_0(d)(A'+S'd)-\tau x_0(d)^2$，它递增且凸，因为 $(A'+2aS')(2a-.024)>3\tau H$。又 $0<\mu<\beta(1-.000442^2/2)-.000442$。下端用切线再配方，(4) 至多
$$
       \beta\delta-P(d_s)-\mu s_0+\mu^2/(2\zeta)<-1.5\cdot10^{-9}.
$$
高档下端直接用 $d\ge.024$，即 $.000426(A'+.024S')-\tau\cdot.000426^2>\beta\delta$。两档上端取 $0<\mu=.0011S'L_s<\beta(1-.0011^2/2)-.0011$，用相同的切线和配方，其中 $P(d_s)$ 换成 $.0011(A'+S'd_s)-\tau\cdot.0011^2$。结果仍为负。

## 3　短角端点的倾斜面

沿用 §2 的条件，另设 $d>.00030$。这是静止附加线失败直接给出的下界，也可由右支在补角前给出的 $t_0<.00832$ 和 $d\ge f(.00832)>.00030$ 得到。此时 $x_0>\epsilon_0$。在 $x\in[\epsilon_0,x_0]$，辅助倾斜面的法向拉回为
$$
            -(C+\epsilon_0s)v+(s-\epsilon_0 C)j .
$$
因 $\tan x\ge x$，第二个系数非负。取 $N(b)+v$ 的单位圆，沿此法向得 $|v+\epsilon_0 j|-(C+\epsilon_0s)/2+(s-\epsilon_0 C)b$。再加平移投影 $-(1-\alpha)T_u-(1+\alpha)T_w$。由 (3) 和 $b,c\le a$，辅助倾斜面超额不大于
$$
 -e_0+\epsilon_0^2/2+(1.5+\epsilon_0a)L+
               [2a-d+\alpha(a+d)-\epsilon_0/2]s .                  \tag{5}
$$
方括号为正，因此代入 $x_0$ 即可。记
$$
 K=\epsilon_0^2/2+(.75+\epsilon_0a/2)\cdot.000442^2 .
$$
低档利用 $(2a-d)x_0=H,\ x_0\ge H/(2a)$ 及 $\alpha(a+.024)-\epsilon_0/2<0$，得上界
$$
  -e_0+H+K+[\alpha(a+.024)-\epsilon_0/2]\frac{H}{2a}
     (1-.000442^2/6)<-1.1\cdot10^{-9}.
$$
高档用 $\alpha(a+.159)-\epsilon_0/2<0$ 得上界 $-e_0+K+(2a-.024)\cdot.000426<0$。故选 $x=x_0$ 时，附加斜面和辅助倾斜面同时成立。

§2 的附加斜面结论亦单独用于右支低段的正转。这里没有把微动公式延伸到大角。下一节由真实支撑重新求界。

## 4　两手都失败且 $\Delta<.0008$

设六向归中的 $X=(d,b,c)$ 和 $S_yX=(d,c,b)$ 均满足七主面、$A^->0$，均在附加斜面失败，且 $\Delta=b+c-d<.0008$。以下两个小节证明存在姿态满足 (1) 和下弦，终姿负 $v$ 接触的 $j$ 坐标小于 $a-.0156$，负 $w$ 接触的 $k$ 坐标小于 $a$。这两项足以接回右支。由 §1，
$$
  d_m=2b_m-.0008=.12010<d\le D,\qquad
  b_m<b,c\le c_M=D+.0008-b_m=.08287 .
$$
这时 $x_0=.000426$。对每一手分别考虑从 $x_0$ 至 $x_*$ 的全部角度，仍以 $Y_x=R_xX+T$ 使 $\pm u,\pm w$ 归中。这里 $X$ 暂指所考察的手性。令
$$
 F(x)=h_X(u_{-x})-h_X(v_{-x})+h_X(w_{-x})-1/2 .
$$
由 $v=u+w$，有 $h_{Y_x}(v)=1/2-F(x)$。用 §1 对 $-u_{-x},v_{-x}$ 的估计，及 $L(c)+w$ 对 $w_{-x}$ 的投影，得到
$$
 \begin{aligned}
 F(x)&\ge (b_m+c-D')s+L_x/2-\mathcal E(x)\\
     &\ge (2b_m-D_s)s+L_x/2-\mathcal E(x).
 \end{aligned}                                                       \tag{6}
$$
由 (3) 和 $h_X(u_{-x})\ge1-C/2-D's$，
$$
 ds-L_x/2\le T_u\le D's-L_x/2,\qquad
          -cs-L_x/2\le T_w\le -cs+L_x/2 .                            \tag{7}
$$
若任一手 $F(x_0)\ge0$，可选该手的 $x_0$。否则如任一手在 $[x_0,x_*]$ 有根，取该手一个根。先证两种选择都能结束。两手均无根的情形在 §5 处理。

### 切向接触坐标

记 $Y_x$ 在 $-u,-v,-w$ 的接触点为 $M(d'),N(b')-F(x)v,L(c')$。对单位法向 $i=u,v,w$，若原正向接触的 $Ji$ 坐标为 $z_i$，转后同一法向接触的 $Ji$ 坐标在
$$
       [\,z_i C-s/2+Ji\cdot T,\ z_i C+s/2+Ji\cdot T\,]
$$
内。事实上，转后正向接触减去原正向接触的运动像，在 $i$ 上的投影非负，在 $R_xi$ 上非正，故 $Ji$ 投影非正。负向接触的投影符号相反，且正负两接触切向坐标相同。对 $k=-Jw$ 则取反。

置
$$
 \begin{gathered}
 s_0=1-X_0^2/6,\qquad
 J_1=\frac{X_0}{2s_0},\qquad
 J_0=\frac{(X_0-\sqrt{2\gamma\delta})^2}{2X_0s_0}.
 \end{gathered}
$$
这里 $s_0$ 只表示正弦比例下界。$x/2\le L_x/s\le J_1$，且 $\mathcal E(x)/s\le J_0$，因为 $\lambda\ge\sqrt{2\gamma\delta}$，$(x-y)^2/x$ 在 $x\ge y>0$ 时递增。由
$$
 T_j=(T_w-T_u)/(2r),\qquad T_k=(2T_u+T_w)/(2r),\qquad
 T_y=(T_u+2T_w)/(2r)
$$
及 (7) 有 $T_j\le0,\ T_k\ge0$。确实 $d_m+b_m>J_1,\ 2d_m-c_M>1.5 J_1$。故在整个角区间上，
$$
 \begin{aligned}
 d'&\ge d_m(1-X_0^2/2)-X_0/2-(2c_MX_0+3X_0^2/4)/(2r)>0,\\
 c'&\ge b_m(1-X_0^2/2)-X_0/2>0,\\
 b'&\ge b_m(1-X_0^2/2)-\left(1/2+(D+c_M)/(2r)\right)X_0>-.006,\\
 b'&\le b+x/2,\qquad
 c'\le c+\left(1/2+(2D-b_m)/(2r)\right)x .
 \end{aligned}                                                       \tag{8}
$$
在 $x=x_0$ 时，最后两式直接给 $b'<a-.0156,\ c'<a$。

若 $F(x)=0$，则 $h_X(v_{-x})=1/2-T_u-T_w$。令 $P$ 为该方向原接触点，$v\cdot P=C h_X(v_{-x})+s\,Jv_{-x}\cdot P\le1/2$。因此
$$
 b'\le\frac{1/2-C h_X(v_{-x})}{s}+T_j
     \le J_1/2+D-b_m<a-.0156.
$$
由 (6) 第一行又得 $c\le D-b_m-x/4+J_0$，于是
$$
             c'\le D-b_m+\big(1/4+(2D-b_m)/(2r)\big)X_0+J_0<a .
$$

### 三条投影与换手

在整个角区间，记 $P_q=(X_q,Y_q)$，
$$
 S_1=q_x+q_y/(2r),\quad G_1=q_y/r,\quad
 c_0=p_xq_y-\gamma q_x,\qquad c_1=p_xq_x+\gamma q_y.
$$
下文与角相关的 $s$ 始终至少为 $s_0 x_0$。投影原手实际点 $Q$ 的运动像，利用 $q\cdot Q=1/2+\sigma_0,\ Jq\cdot Q=t_0-a$ 和 (7)，得
$$
 -E^+(Y_x)=h_{Y_x}(q)-1/2
   \ge [a-t_*+S_1d_m-G_1c_M-(1+S_1+G_1)J_1/2]s>.000031 .
$$
用另一手的真实 $q$ 接触 $Q^*$。以 $S_y(Q^*-q)\in X$ 的运动像为单位圆心。由 $R_x S_y=S_y R_{-x}$，圆心在 $S_yq$ 上的投影为
$C(-1/2+\sigma_0^*)+s(t_0^*-a)+S_yq\cdot T$。因此
$$
 -C^-(Y_x)=h_{Y_x}(S_yq)-1/2
 \le\bar\sigma-
 [a-t_*+(q_x-q_y/(2r))d_m+G_1b_m-(1+S_1)J_1/2]s<0 .
$$

最后以 $R_xQ+T$ 为圆心，沿 $S_yp$ 估计。转动部分的余弦系数为 $-p_xX_q-\gamma Y_q-c_1\sigma_0+c_0t_0$，正弦系数为 $p_xY_q-\gamma X_q+c_0\sigma_0+c_1t_0$。平移项为 $-(p_x+\gamma/(2r))T_u-(\gamma/r)T_w$。代入 (7) 得
$$
 \begin{aligned}
 E^-(Y_x)&\le -R_0^*C-R_1^*s<-.000031,\\
 R_0^*&=p_xX_q+\gamma Y_q-1/2-c_0t_*,\\
 R_1^*&=\gamma X_q-p_xY_q-c_0\bar\sigma-c_1t_*
     +(p_x+\gamma/(2r))d_m-\gamma c_M/r
     -(1+p_x+3\gamma/(2r))J_1/2>0 .
 \end{aligned}
$$
这里核验 $R_0^*(1-X_0^2/2)>.000031$。

**取 $x_0$ 且 $F(x_0)\ge0$。** §2–3 已给附加斜面和辅助倾斜面。为独立验证 $C^+$，使用另一手的 $Q^*$。以 $S_yQ^*$ 的运动像为圆心，在 $p$ 上计算，有
$$
 \begin{aligned}
 C^+(Y_{x_0})&\le
    -[p_xX_q+\gamma Y_q-1/2-c_0 T_*]+x_0 V_*+.791x_0^2<-.00003,\\
 T_*&=\sqrt{2\gamma\cdot.0156}-p_x\cdot.0156>t_*,\\
 V_*&=\gamma X_q-p_xY_q-c_1 T_*+(p_x-\gamma/(2r))\cdot.159+\gamma a/r>0 .
 \end{aligned}
$$
事实上，取 $V=(d,(d-2c)/(2r))$，由 (3) 得 $|T-x_0 V|\le.5003x_0^2$，因为 $|T_i-x_0 V_i|\le L_{x_0}/2+.159 x_0^3/6$ 对 $i=u,w$ 成立。六向归中体的点模长至多 $1/\sqrt3$，旋转一阶余项不超过 $x_0^2/(2\sqrt3)$。线性项中 $\sigma_0^*,t_0^*$ 的系数分别为 $-c_1-x_0 c_0<0,\ c_0-x_0 c_1>0$，故可取 $0,T_*$。$p\cdot V=(p_x-\gamma/(2r))d+\gamma c/r$，余下正是上式。核验时以 $.000442$ 代 $x_0$。故 $Y_{x_0}$ 满足 (1)，且 $d'>0$ 保证[下弦](../uw28/right74/right90/LAST255.zh.md)。

**取 $F(x)=0$。** 这时 $Y_x$ 已六向归中，所以辅助倾斜面由 $-v,-2w$ 凸组合给出。若 $C^+(Y_x)\le0$，就取 $Y_x$，其附加斜面由 $-E^+(Y_x)>.000031$ 和 §1 给出，下弦仍由 $d'>0$ 给出。

若 $C^+(Y_x)>0$，有 $h_{Y_x}(-p)<1/2$，于是 $(-p)\cdot M(d')<1/2$，即 $0<d'<a$。只在这里重新选择手性。

* $A^-(Y_x)>0$ 时用 $SY_x=(c',-b',d')$。新 $C^+,E^+$ 分别是 $-C^-(Y_x),-A^-(Y_x)$，均为负。第一坐标 $c'>0$ 保证下弦。
* $A^-(Y_x)\le0$ 时用 $R_{-\pi/3}SY_x=(-b',-d',c')$。新 $C^+,E^+$ 分别为 $A^-(Y_x),E^-(Y_x)$，新 $E^-$ 等于 $E^+(Y_x)<0$，保证下弦。

两种新姿态均六向归中，故有辅助倾斜面。第二坐标均小于 $.006<b_m$，由 §1 的静止失败条件排除附加斜面失败。第三坐标均小于 $a$。至此 §4 中选出的每一个有根或短角姿态都满足本节所述全部条件。

## 5　两手均无根时的额外转角

若 §4 没有给出姿态，则由连续性，两手在 $x=x_*$ 都有 $F(x)<0$。本节固定该角，写 $Y=Y_{x_*},\ F=F(x_*),\ L=L_{x_*}$，$s,C$ 均取 $x_*$ 的正弦和余弦。将 (6) 右端按精确定义计算，
$$
             0>F\ge(2b_m-D_s)s+L/2-\mathcal E(x_*)>-\rho,
             \qquad \rho=.000096 .                                  \tag{9}
$$
记 $A_+=R_{\pi/3}q=(-\sin\omega,\cos\omega)$，$\omega=\pi/6-2\arctan(2a)$，有
$$
 \sin\omega=p_x/2-r\gamma>0,\quad \cos\omega=rp_x+\gamma/2>0,\quad
             \frac{s\cos\omega}{1+C}>\sin\omega .
$$
即 $x_*>2\omega$。由于 $Sq=(\sin\omega,\cos\omega)$ 在 $R_{-x_*}A_+$ 与其纵轴像之间，它是两者的非负组合，系数和为 $\cos\omega/\cos(x_*-\omega)$。由 $A^->0$，可在两手中选定一手 $X$ 使
$$
             h_X(R_{-x_*}A_+)\ge\frac{\cos(x_*-\omega)}{2\cos\omega}.
$$
以下 $F,Y,T$ 及所有接触量都对应此手。

取
$$
                         B=R_{\pi/3}Y+(0,F/r) .
$$
$u,w,v$ 的拉回依次为 $-w,v,u$，故 $h_B(\pm u)=h_B(\pm w)=1/2$ 且 $h_B(v)=1/2+F<1/2$。这一步使原本超出 $v$ 面的姿态转入该面以内。

### 两个斜面

令
$$
 U=Ds-L/2,\quad V=L/2+b_m s-\mathcal E(x_*),\quad
   y_-=\frac{2V-U}{2r},\quad y_+=\frac{U-2b_ms+L}{2r}.
$$
由 $h_Y(v)>1/2$ 和 §1 的 $v_{-x_*}$ 投影，$T_u+T_w>V$。与 (7) 合用即得 $y_-\le T_y\le y_+$。因 $R_{-\pi/3}p=-A_+$，用等宽性和选手时的支撑下界得
$$
 h_B(p)-1/2\le 1/2-\frac{\cos(x_*-\omega)}{2\cos\omega}
                  +U\sin\omega-y_-\cos\omega+\gamma\rho/r<-.001 .
$$
又 $R_{-\pi/3}q=p$。取另一手失败时的 $S_y Z^*\in X$，其运动像给出
$$
 h_B(q)-1/2\ge p\cdot R_{x_*}S_y Z^*+
        p_x(d_m s-L/2)-\gamma y_+-1/2-q_y\rho/r>.001 .
$$
这一项用整个矩形 $0\le\sigma^*\le\bar\sigma,\ -p_x\bar\sigma/\gamma\le t^*\le\delta$ 估计。

### 真实接触坐标

设 $z$ 是 $X$ 在 $-u_{-x_*}$ 上的接触点，$\tau=Ju_{-x_*}\cdot z$。在 (6) 的推导中三项损失均非负。由 (9) 及 $F<0$，
$$
          0\le a_0=C/2+D's-h_X(-u_{-x_*})<\rho .
$$
写 $z=M(D')+a_0u_{-x_*}+\xi Ju_{-x_*}$。由 $-u,m$ 两个方向的支撑上界，
$$
               -Ca_0/s\le \xi\le
                   \frac{m_x C+m_y s}{m_y C-m_xs}a_0 .
$$
分母为正。因此
$$
 D_s C-s/2-C\rho/s\le\tau\le DC-s/2+
                          \frac{m_x C+m_y s}{m_y C-m_xs}\rho .
$$
从 $d'=\tau+T_y$ 和 $B$ 的表示式，$B$ 在负三向的真实接触依次为 $M(d_B),N(b_B)+Fv,L(c_B)$，其中
$$
 \begin{aligned}
   d_B&=c'+F/r>0,\\
   b_B&=d'+F/(2r),\qquad .094<b_B<a-.0156,\\
   c_B&=-b'+F/(2r)<a .
 \end{aligned}
$$
第二行代入上述 $\tau$ 和 $y_\pm$ 的界，其余两行用 (8)。于是下弦由 $d_B>0$ 保证。

### 辅助倾斜面的精确比较

从 $X$ 直接转 $\pi/3+x_*$ 得到 $B$，合并两次平移。写 $h_1=h_X(v_{-x_*}),\ h_2=h_X(w_{-x_*})$。因 $-w_{-x_*},v_{-x_*}$ 分别对应 $u,w$，总平移在这两轴的投影为 $h_2-1/2,\ 1/2-h_1$。又 $-v-\epsilon_0j=-(1-\alpha)u-(1+\alpha)w$，故
$$
\begin{aligned}
 h_B(-v-\epsilon_0 j)-1/2-\epsilon_0r/3
  &=h_X(-u_{-x_*}-\epsilon_0 Ju_{-x_*})\\
  &\quad +(1+\alpha)h_1-(1-\alpha)h_2-\alpha-1/2-\epsilon_0r/3 .
\end{aligned}                                                       \tag{10}
$$
将 $-u_{-x_*}-\epsilon_0 Ju_{-x_*}=(-C-\epsilon_0 s,s-\epsilon_0 C)$ 写成 $-u,m$ 的非负组合。两系数为正，因为
$$
           s-\epsilon_0 C>0,\qquad
           m_y(C+\epsilon_0s)-m_x(s-\epsilon_0 C)>0 .
$$
由 (2) 第一项支撑至多为 $(C+\epsilon_0 s)/2+D'(s-\epsilon_0 C)$。用 §1 的 $v_{-x_*}\cdot(Z-Z_*)\le0$ 和实际点 $L(c)+w$，又有
$$
   h_1\le1+(\gamma\delta-1/2)C-(a+p_x\delta)s,\qquad h_2\ge C/2+cs .
$$
按 (2) 对 $D',c$ 同时计入另一手的同一个 $\delta-t^*$。相对同时取 $D_s,b_*$，变化量至多为
$$
            [R_d(s-\epsilon_0 C)-(1-\alpha)R_v s]\,(\delta-t^*)\le0 .
$$
原因是 $\delta-t^*>0$，而方括号严格为负。合并 (10) 中常数、余弦、正弦各项，得到上界
$$
                 R-AC-Gs=R-(A^2+G^2)/R=0 .
$$
这一步直接用实根等式。于是辅助倾斜面成立，再由 $h_B(q)-1/2>.001$ 得附加斜面。

两手无根时的 $B$ 和 §4 各终姿均有 (1)、下弦，且 $h(v)\le1/2$，$b'<a-.0156,\ c'<a$。这些数值中 $b',c'$ 指实际采用的终姿。负 $v$ 接触的单位圆给右弧所需的内退至少 $.0156x$，大于或等于 $e\cdot57x$。负 $w$ 接触的单位圆给上部两段。三条下弧只用七主面。辅助倾斜面按文首所说放宽到目标步长。这样各条约束同时作用于一个姿态。

## 6　常数与复算

在本目录执行

    python -B -I -S -W error -X utf8 -u cone158.py
    python -B -I -S -W error -X utf8 -u turn159.py

两份输出均应正常结束且 `status` 为 `PASS`。复算仅需 Python 标准库和包内模块。[基础几何](chord152.py) 的 `A` 是 §1 给出的精确有理数，[区间运算](../area/ball_interval.py) 以整数下、上端包围实值，开方也向外舍入。保留 [坐标函数](rotate155.py) 供第一份程序导入 `middle,N,sq`。

* [第一份程序](cone158.py) 的 `geometry` 给 §1 的根方程、导数及 $A,G,R$。`audit` 中本篇只需 `initial order`、`final order`、`bracket order`、`left sign`、`right sign`、`speed`、`positive R`、`positive cos`、`positive sin`。特别是 `left sign` 的下端大于 $1.66\cdot10^{-31}$，`right sign` 的下端大于 $9.44\cdot10^{-29}$，`speed` 是导数的相反数，其下端大于 $.945$。另外两项故意改动根区间的测试分别在左右端异号检查被拒绝。
* [第二份程序](turn159.py) 用 `verify(middle(iv(A)))` 和第一份的 `ROOT`。其 `all_checks` 共含 147 项标量比较、23 个拒绝测试。§1 用 `static`、`reflection`、`terminal` 及 `simultaneous` 等比较。§2–3 用法向系数、两端切线与倾斜面比较。§4 用 `root` 及 `C short` 等比较，§5 用 `terminal` 组。各条数值直接按公式运算。以下列出其中较接近临界的下端，$F$ 项指 (9) 的下界加 $\rho$。

| 检查键 | 下端 |
|---|---:|
| `low endpoint` | $>1.51\cdot10^{-9}$ |
| `low tilt` | $>1.12\cdot10^{-9}$ |
| `C short` | $>.00003213$ |
| `terminal F` | $>.00000159$ |
| `terminal b lower` | $>.09494$ |
| `terminal tilt combined` | $>.55327$ |

`terminal tilt combined` 是 (10) 后合并系数的相反数。上述比较只供应严格余量。最后的零上界通过 §1 的根方程代数消去。程序中其他参数的附加检验不作为本篇前提。
