# 双侧相交迹的精确缺口与唯一取等族

六个 Lean 模块核验《Intersecting traces on opposite sides》第 6–8 节中的定理 2、式 (7)、式 (8) 及相应推论。主命题为 `TraceDeficit.lean` 第 112 行的 `TwoTraces.exact_deficit`，阈值与等号条件见第 205 行的 `TwoTraces.sharp_threshold`。定理 1 的邻域估计和无分拆条件的一般问题均在这套形式证明的范围之外。

## 命题

沿用论文符号，将底集分为大小分别为 $2s-1,2r-1$ 的两侧 $L,R$，令 $m=s+r-1$。对 $m$ 元集 $A$ 记 $X(A)=A\cap L$、$Y(A)=R\setminus A$。族 $\mathcal G$ 中任意两个成员的 $X$ 迹相交，$Y$ 迹也相交。两成员可以相同。族无需满足移位或闭包条件。

多数族 $\mathcal H$ 由 $|X(A)|\ge s$ 的所有 $m$ 元集组成。其大小为 $N=\binom{2m}{m}/2$，缺口记作 $D=N-|\mathcal G|$。若指定例外成员 $W\in\mathcal G\setminus\mathcal H$，则 $|X(W)|=s-d$、$|Y(W)|=r-d$，其中 $1\le d<\min(s,r)$。记
\[
 A_i=\binom{2s-1}{s-i},\qquad B_i=\binom{2r-1}{r-i},\qquad
 P_i=\binom{s+d-1}{d-i},\qquad Q_i=\binom{r+d-1}{d-i}.
\]
式 (7) 给出固定该成员时的精确最小缺口
\[
 D_d=\sum_{i=1}^{d}\big(P_iB_i+Q_iA_i-2P_iQ_i\big).
\]
固定 $W$ 后，只有一个族取得这个值。它保留所有两迹分别包含 $X(W),Y(W)$ 的低层成员，以及所有两迹分别与 $X(W),Y(W)$ 相交的高层成员。`best_plus_loss` 证明该族的大小加上 $D_d$ 恰为 $N$，从而排除了自然数截断减法可能造成的歧义。

每个允许的深度都能取到对应的最小值。`loss_step` 还证明 $D_{d+1}>D_d$，故有 $D_d\ge D_1+d-1$。当 $s,r\ge2$ 时，
\[
 D_1=\binom{2s-1}{s}+\binom{2r-1}{r}-2.
\]
只要 $D<D_1$，整个族就包含于 $\mathcal H$。若 $D=D_1$ 且确有例外，则例外只有一个，深度恰为一，整个族由它唯一确定。若 $s=1$ 或 $r=1$，自交条件已排除所有例外。在所有参数下，$|\mathcal G|\le N$，且等号当且仅当 $\mathcal G=\mathcal H$。

## 参数与核验入口

Lean 使用有限类型 `α`、`β` 代表两侧，`α ⊕ β` 代表不交并。为直接处理最小参数，源码中的 `s,r` 分别等于论文的 $s-1,r-1$，故 `Frame` 写作两侧大小为 `2*s+1,2*r+1`，`Middle` 要求每个成员大小为 `s+r+1`。`Meets` 正是纸稿的式 (1)。`loss` 的深度 `d` 保持原值，求和指标从零开始，源码 `i` 对应论文的 $i+1$。`TraceCount.lean` 中的 `TwoTraces.depth` 用于补集分层，从零编号，应与 `loss` 的深度参数区分。

| 文件与行号 | 核验内容 |
| --- | --- |
| `TraceBounds.lean` 36–129 | 计算指定迹的全部扩张数，证明投影上界与计数差值恒等式。 |
| `TraceLayer.lean` 34–136 | 定义双侧相交条件，给出每对互补层的容量和取等条件。 |
| `TraceCount.lean` 10–128 | 证明两迹大小关系以及互补层对全族的无重无漏计数。 |
| `TraceConstruction.lean` 11–113 | 写出最优族，验证双侧相交、包含指定成员和各层计数。 |
| `TraceOpt.lean` 14–82 | 求固定例外时的最大族大小，证明取等族唯一。 |
| `TraceDeficit.lean` 16–130 | 证明总层数恰为偶数，推出式 (7) 的精确最小缺口及唯一取等族。 |
| `TraceDeficit.lean` 131–270 | 推出式 (8)、严格递增、低于阈值时的包含关系与每个深度的取等构造。 |
| `TraceDeficit.lean` 271–359 | 处理单点侧，证明多数族是唯一最大族，并验证阈值处例外唯一及论文数值例。 |

## 取等条件的范围

`majority_unique` 无需指定例外，给出整个双侧相交类中的唯一最大族。`exact_deficit` 和 `optimal_unique` 则固定同一个例外成员。两个不同的例外可以对应不同的最优族。`unique_exception` 的前提包括确有例外，单凭 $D=D_1$ 无法推出例外存在。例如从多数族中删去恰好 $D_1$ 个成员也能达到该缺口。

## 与纸稿不同的计数步骤

纸稿借助嵌套对和连通性证明投影密度严格小于一半。Lean 直接比较投影数与指定迹的扩张数。设一侧有 $n$ 个点，指定迹 $U$ 的大小为 $u$，满足 $0<u<n/2$，取 $k<n/2$。令 $x$ 表示这一层的实际投影上闭包大小，$p$ 表示包含 $U$ 的 $k$ 元集数，$a=\binom nk$。由于每个投影都与 $U$ 相交，
\[
 x\le a-\binom{n-u}{k},\qquad
 p=\binom{n-u}{k-u}<\binom{n-u}{k}.
\]
若 $k<u$，取 $p=0$。否则由 $k-u<k$ 和 $(k-u)+k<n-u$ 得严格不等式。于是 $x+p<a$，另一侧同理有 $y+q<b$。令 $S(x,y)=xy+(a-x)(b-y)$，则
\[
 S(p,q)-S(x,y)=(x-p)(b-y-q)+(y-q)(a-x-p).
\]
因 $x\ge p,y\ge q$，两项均非负，且总和为零迫使 $x=p,y=q$。再结合两个乘积都须填满，便得到每对层上的唯一性。此推导只依赖指定例外和两侧相交条件。

## 重放

在已配置 Lean 4.36.0 和 Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的项目中运行以下命令。发行目录的 `lakefile.toml` 和 `lake-manifest.json` 固定了这组依赖。

```text
lake env python -B verify_trace.py
```

脚本可使用绝对路径调用，只依赖 Python 标准库。它按 LF 规范化换行后核对六个源文件的 SHA-256，在新的临时目录中按依赖顺序逐个编译，启用单线程和警告即错误。每个模块均由 `leanchecker -v` 重放。脚本还核对 25 条公理报告的名称和内容，允许的依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。原始记录见 `trace-run.txt`。

`TwoTraces.numerical_example` 由 Lean 直接验证论文第 8 节的 $s=3,r=4$ 例子。此时 $N=462$，深度一、二的最小缺口分别为 $43$ 和 $174$。由这三个数相减得到相应的最大族大小 $419$ 和 $288$。
