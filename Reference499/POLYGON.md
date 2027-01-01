# 一个 499 边的有理万有覆盖

[顶点表](polygon.json) 给出了另一个可以直接使用的凸万有覆盖 $P$。设 $M=10^{12}$，每一行整数 $[X,Y]$ 表示点 $(X/M,Y/M)$，按逆时针顺序排列，最后一点与第一点相连。它包含[主证明](PROOF.md)的曲边覆盖体 $\Omega$。因此

$$
\Lambda\le |\Omega|\le |P|=
\frac{1688161979569082894672789}{2\cdot 10^{24}}
=0.8440809897845414473363945<0.84408099.
$$

这个有理多边形给出一个稍弱的上界。优点是最后的面积完全用整数得到，省去圆弓形的反正切级数和代数曲线的面积积分。覆盖性仍需主证明第 1 至 8 节，曲线的几何形状仍需检查到二阶导数。本方法没有完成 Lean 形式化。

## 复算

在本目录执行

```powershell
python -I -S -B -W error polygon.py --self-test
```

[验证器](polygon.py) 默认读取现成的顶点表，不信任文件中的面积。使用 `--emit` 可从头生成、审核并输出顶点表。[验算记录](polygon-check.json) 给出点数、整数面积和负例结果。

## 外包证明

### 一段弧用一个三角形覆盖

设一段光滑、严格凸的逆时针曲线从 $p$ 走到 $q$，切向从 $u$ 逆时针转到 $v$，总转角严格小于 $\pi$。两端切线的交点为

$$
C=p+\frac{\det(q-p,v)}{\det(u,v)}u
 =q-\frac{\det(u,q-p)}{\det(u,v)}v .
$$

两个分式均为正。整段曲线包含在三角形 $pCq$ 内。理由是两条切线均是支撑线，曲线位于它们确定的内侧。对于弦 $pq$，曲线在从 $p$ 到 $q$ 的右侧。事实上沿弧考察 $\det(q-p,z-p)$，其导数的符号从负到正只变一次，且起点和终点取值均为零。这三条半平面的交正是三角形 $pCq$。

把一段曲线分成若干段时，只需要保留原曲线的两个端点和各段的切线交点。每个内部分点都在前后两交点之间，因为它们沿该点的同一条切线分处两侧。检查每段两个分式的正号即能验证这个次序。

### 覆盖所有边界片段

1. 保留主证明第 2.2 节的 18 个接合点。线段由两个端点的凸组合覆盖。
2. 六条单位圆弧按边界顺序分别分为 $14,28,30,265,33,90$ 段。圆心为 $c$，起终半径为 $a,b$，段数为 $n$ 时，第 $i$ 个半径取 $((n-i)a+ib)/\|(n-i)a+ib\|$。它们沿短弧严格依次排列，因为相邻未归一化向量的行列式为 $n\det(a,b)>0$，且都在同一个锐角扇形内。切向即半径逆时针转 $90^\circ$。
3. 将 $\Gamma$ 按 $\lambda$ 等分成 24 段，切向取 $\Gamma'$。用主证明第 9.2 节的方法，在覆盖 $[0,1]$ 的 256 个闭区间上重新检查两个取支投影、两坐标导数的负号和 $\det(\Gamma',\Gamma'')>0$，只计算至二阶。切向始终在第三象限，严格逆时针转动，所以每段都适用上述三角形论证。
4. 这给出 18 个原接合点和 484 个切线交点。按主程序的区间算术外包各点坐标，乘 $M$ 后分别向下、向上取整，得到 502 个整数矩形，允许退化。至此只需验证多边形包含全部矩形。由于它是凸集，就会包含整条边界及其凸包 $\Omega$。

### 精确整数检查

将给定顶点乘 $M$ 得到整数点 $p_i$。检查所有点互异，并对每条有向边 $p_i p_{i+1}$ 检查所有其他顶点 $z$ 满足

$$
\det(p_{i+1}-p_i,z-p_i)>0 .
$$

由此每条边都是这组点的凸包边，次序和方向正确。对每个矩形也要检查同一行列式的最小值非负。若边向量为 $(a,b)$，被检验点的变动项是 $-bx+ay$，所以分别根据 $-b,a$ 的符号选取矩形的一个角即可。这包含 248003 次顶点检验和 250498 次矩形检验。坐标取整与整数行列式检验之间没有浮点转换。

最后用鞋带公式精确计算 $\sum_i\det(p_i,p_{i+1})/(2M^2)$。只在生成顶点表时使用单调链凸包算法，验证阶段逐边独立检查。三个反例分别删除一个顶点、颠倒顶点顺序和把严格上界改成精确面积本身，均应被拒。

## English replay note

The integer pairs in [polygon.json](polygon.json) are counterclockwise vertices scaled by $10^{12}$. Run `python -I -S -B -W error polygon.py --self-test` to check the proposed polygon. This certificate reuses the three-angle covering argument and the boundary formulas. It uses no area integrals or inverse trigonometric functions.

Each convex subarc lies in the triangle of its endpoints and the intersection of their tangent lines. Indeed, the two supporting lines give two half-planes. The determinant relative to the directed chord first decreases and then increases to zero as the tangent turns, giving the third half-plane. Each internal knot lies on the segment between the two adjacent tangent intersections by the signs of the two ratios above. Thus 18 original junctions and 484 intersection points suffice. Outward integer boxes enclose these points. The verifier checks that every directed edge of the proposed polygon supports all remaining vertices strictly on its left and that all boxes are in its closed left half-plane. The exact area follows from the integer shoelace sum.
