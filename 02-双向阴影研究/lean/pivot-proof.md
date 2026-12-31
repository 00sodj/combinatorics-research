# 指定块族的混合邻域比较及最优系数

对应英文稿 `prescribed-block.tex` 的正向结论。以下 \(d,e\ge0,\ m\ge1,\ n=d+2m+e,\ R=d+m,\ t=d+1\)。第 \(i\) 个块族为
\[
 \mathcal H_i=\{A\in\tbinom{[n]}R:|A\cap[d+2i-1]|\ge d+i\}.
\]
固定 \(1\le j\le m\)，取任意 \(t\)-相交族 \(\mathcal G\subseteq\binom{[n]}R\)，要求
\[
 \left(\bigcap_{1\le i\le j}\mathcal H_i\right)
 \cup \left(\bigcap_{j\le i\le m}\mathcal H_i\right)\subseteq\mathcal G.
\]
令 \(X_{kl}=|\Gamma_{k,l}(\mathcal H_j)|,\ Y_{kl}=|\Gamma_{k,l}(\mathcal G)|\)，其中 \(\Gamma_{k,l}\) 在大小 \(R-k+l\) 的层中选出满足某个 \(A\in\mathcal G\) 有 \(|A\setminus B|\le k\) 的集合 \(B\)。合法深度为 \(0\le k\le R,\ 0\le l\le n-R\)。

## 已形式化的命题

公开入口在 [PivotMain.lean](PivotMain.lean) 的 `Mixed.Pivot` 命名空间。底集标号从 0 起，公开定理的块下标从 1 起。符号路径内部的下标从 0 起，第 44–82 行完成换算。定理不要求输入族已移位。

| 公开定理 | 行号 | 结论 |
|---|---:|---|
| pivot_relative | 84–97 | \(Y_{00}\le X_{00}\)，且指定深度满足 \(Y_{00}X_{kl}\le Y_{kl}X_{00}\) |
| pivot_affine | 99–110 | 内部下标及指定深度的仿射上界 |
| pivot_witness | 114–130 | 同一族在所有合法深度实现下述等式，且基层亏损严格为正 |
| pivot_optimal | 133–148 | 内部下标及指定深度的最小可行系数 |

这里“指定深度”是
\[
 (k=0\text{ 或 }k\ge d-1)\quad\text{且}\quad
 (l=0\text{ 或 }l\ge e-1).
\]
大小比较只需使用 \(k=l=0\)。公开比例式采用精确的自然数交叉乘积。两项分母 \(X_{00},X_{kl}\) 均正，可取前 \(R\) 个及前 \(R-k+l\) 个标签组成的集合。

内部下标指 \(1<j<m\)。定义
\[
 V_i^d(k)=\frac{\binom{d+2i-1}{i+k}}{\binom{d+2i-1}{i}},\qquad
 C=V_{j-1}^d(k)V_{m-j}^e(l).
\]
此时对所有符合条件的 \(\mathcal G\)，
\[
 X_{kl}-Y_{kl}\le c(X_{00}-Y_{00})
\]
成立，当且仅当 \(c\ge C\)。用于证明最优性的单一见证为 \(\mathcal H_j\cap(\mathcal H_{j-1}\cup\mathcal H_{j+1})\)。

## 证明路线

本形式化采用独立的路径交换与条件平均。英文稿正向论证采用集合之间的双重计数。两条路线的共同部分是按最近的异号位置分组。

1. **端点比较。** [PivotEndpoint.lean](PivotEndpoint.lean) 第 123–209、267–336 行。给定整条路径及一条自由前缀，两者在指定时刻等高。交换第一次相遇前的步段。此为对合，且起点有序、同奇偶保证交换前的初段有序。逆转时间处理另一端。在边界高度为 \(-1\) 的递减事件上得到上界，在 \(+1\) 的递增事件上得到下界。全程可用乘积比较，允许某些高层为空。
2. **分组。** [PivotPatterns.lean](PivotPatterns.lean) 第 13–92、128–292 行。对含有前后两段的单调相交规则 \(f\)，将 \(x_j=1,f=0\) 计入缺损 \(D\)，将 \(x_j=0,f=1\) 计入盈余 \(B\)。两个方向上必各有一个与中心相反的符号。取最近的一对 \(i<j<s\)，两步可达性及奇偶性迫使边界高度分别为 \(-1,-1\) 或 \(+1,+1\)。
3. **汇总。** [PivotGroup.lean](PivotGroup.lean) 第 13–88 行。对每组，取负将 \(B_{00}\) 单射进 \(D_{d,e}\)。由端点比较及 \(V_i^d(d)\le1\) 得 \(B_{00}\le D_{00}\)。再用 [PivotArith.lean](PivotArith.lean) 第 60–133 行的二项式比值比较，逐组得到 \(D_{kl}-B_{kl}\le C(D_{00}-B_{00})\)。[PivotCenter.lean](PivotCenter.lean) 第 25–102 行按中心正高度分层，得到 \(CX_{00}\le X_{kl}\)。
4. **任意集合族。** [PivotFamily.lean](PivotFamily.lean) 第 17–193 行。移位保留指定的必含子族。利用此前的有限联合采样，每个样本规则都接受整个前段和整个后段。按同一有限分布平均仿射界，再利用原族邻域不小于移位后的邻域。这里不需要假设原族由符号规则直接给出。
5. **最优性。** [PivotWitness.lean](PivotWitness.lean) 第 13–136 行。只保留相邻两边均为负号的中心正号亏损。两段外任意变化均不影响这组的判据，故可双向比较，得到等式。只有中心为正号的低径证明基层亏损非零。

## 复核与范围

[verify_pivot.py](verify_pivot.py) 依次验证原 `DeepShadows.lean`、五份 `Mixed*.lean` 与八份 `Pivot*.lean`。将这些文件和脚本放在已配置 Lean 4.36.0、匹配 Mathlib 的工程副本中，运行 `lake env python verify_pivot.py`。原始依赖也可通过 `--source` 指定单个文件及 `--mixed-dir` 指定五份混合模块的目录。脚本检查源文件指纹，在新的临时目录逐个编译、核对公理、重放。见 [完整日志](pivot-run.txt)。

本核验覆盖指定深度的正向比例式、仿射界与最优性，以及所有深度的见证等式。英文稿中超出上述深度时用最大比值表示的界、对称差稳定性、渐近反例和反例的混合分布均未纳入本组形式化。
