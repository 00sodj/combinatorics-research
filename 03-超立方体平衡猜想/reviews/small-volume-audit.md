# 混合区靠近端点时的成本及正向截断倾斜

独立核查所用的 `finite-activity.tex` 的 SHA256 为

`51DC4E50BC8646326D5B7B9E30963D81360CD6E830086AA18520AA8CD5F7079B`

本文第 1–5 节中的括号编号沿用该稿。第 6 节另说明如何调整 `endpoint.tex` 的局部引理。所有常数允许依赖固定的 $c>e$。除最后的截断部分外，参考测度均为未倾斜的硬核测度 $\mu$。

## 1. 结论和量词

写 $n=2^d$，$d\lambda\to c$，$p=\lambda/(1+\lambda)$，$L=\log(1+\lambda)$，$f_d(t)=e^{-dLt}$，$G_d(t)=t(1-\log t)+f_d(t)$ 并在零点连续延拓。用 $\ell_d,u_d$ 表示参数 **$dL$** 处的两个端点，$\ell,u$ 表示极限端点，$\chi_d=u_d-\ell_d$，$\chi=u-\ell$。

**结论。** 存在 $K_0>0$，使得对每个固定 $0<\alpha\le1/32$，当 $d$ 足够大时，

$$
\mu\left(\ell+\tfrac12\alpha\chi
       \le \frac{2N_E}{pn}\le\ell+5\alpha\chi\right)
\le \exp\left[-K_0\alpha\log(1/\alpha)\frac n{d^2}\right]. \tag{A}
$$

$K_0$ 可与 $\alpha$ 无关。若将区间改为 $\ell_d+[\alpha/2,5\alpha]\chi_d$，则对 $C_0\sqrt{\log d/d}\le\alpha\le1/32$ 一致成立，其中 $C_0$ 为足够大的常数。交换两侧也成立。靠近上端点时，在第 5 节选择另一奇偶类即可。

两个关键点是把条件乘积的线性响应保留下来，以及在短时噪声积分中分别处理同标签边和中间点。前者使 (15) 的右端仍为 $o(n/\sqrt d)$，后者给出完整的 $\log(1/\alpha)$ 因子。

## 2. 逐项核对 (5)–(14) 的误差

先取一个如原稿第 4 页的记录，设其条件律为 $\nu$，$D=D(\nu\Vert\mu)\le n/d^2$。实际应用中会有更小的上界。保留原稿的 $P,A,h,a,t$，特别是 $t_x=\nu(X_x=1)/p$，$h=PA$。记

$$
R=dD+\frac{n\log d}{d^{3/2}}.
$$

以下各项的常数对 $\alpha$ 一致，所用固定容差只由 $c$ 和选取的坏边半径决定。

* (5) 的范数界不变，$\sum_v\mathbb E_\nu |h_v-(Pa)_v|^2=O(n\log d/d)$。(6) 给 $\sum |t_v-a_v|=O(\sqrt{nD/p}+D/p)=O(n/\sqrt d)$。对固定 $\delta>0$，二元熵下界还给 $\#\{|t_v-a_v|>\delta\}=O_\delta(D/p)$，因为 $a_v\le1$ 且 $\max(t_v,a_v)\le1+|t_v-a_v|$。
* (7) 右端为 $dD$。(9) 的重抽样差异为 $O(n/d^{3/2})$。第 6 页分解中的第二个平方范数界为 $O(n\log^2d/d^2)$，第三个为 $O(n\log d/d^{3/2})$。低秩项为 $O(nd^{-18})$，末项的空中心替换代价为 $O(n/d^{3/2})$。故 (8) 右端可取 $O_\delta(n\log d/d^{3/2})$。
* (10) 的例外点数为 $O_\delta(R)$。从 (10) 到区间包围只迭代固定次。每次按固定阈值丢掉异常邻居比例过大的点，正则性使损失至多为原来的常数倍。(11) 中先比较 $s_x/p$ 与 $b_x$ 的加权代价为 $O_\delta(D/p)$，再用 (7)、(8)、(10)，总计 $O_\delta(R)$。此处的 $s_x$ 只看同侧历史，与下节的条件概率不同。
* (12) 给 $\sum G_y\le 2D/L=O(dD)$。裁剪产生 $O_\delta(pR)$ 个期望改动位，故改变的增益事件期望总数为 $O_\delta(dpR)=O_\delta(R)$。一对相反类型产生增益的概率至少为常数乘 $d^{-2}$，于是 (13) 右端为 $O_\delta(d^2R)$。第 9 页的两次近端点邻域选择只使用固定容差，例外集为 $O(R)$。除去接触例外集的边并按原稿每条边收取至少常数乘 $d$ 个相反类型对，即得

$$
e(H)+e(B)\le C\,dR
       =C\left(d^2D+\frac{n\log d}{\sqrt d}\right). \tag{B}
$$

这里 $H,B$ 分别是 $a$ 距 $u,\ell$ 不超过固定小半径 $\gamma$ 的点集。直接在原稿第 10 页使用 (6) 和 (7) 的一阶绝对值估计会留下 $O(n/\sqrt d)$，其常数不足以统一处理小体积分数。下一节消去这项。

## 3. 条件乘积的线性响应

取一侧 $U$，对侧记为 $W$。先给定 $X_W$，再按任意预定顺序揭示 $U$。条件参考律 $\mathsf P_W$ 是参数 $q_x=p A_x$ 的乘积。写

$$
b_x=\nu(X_x=1\mid X_W,X_{U,<x}),\quad
\delta_x=b_x-q_x,\quad J_x=D(\operatorname{Ber}(b_x)\Vert\operatorname{Ber}(q_x)).
$$

有 $\sum_{x\in U}\mathbb E J_x\le D$。若 $q_x=0$，则 $b_x=0$，该项按零计。对 $y\in W$，乘积逐项相减给

$$
A_y-f_d(h_y)
=-\sum_{x\sim y}(X_x-q_x)
\prod_{\substack{z\sim y\\z<x}}(1-X_z)
\prod_{\substack{z\sim y\\z>x}}(1-q_z).
$$

记两段乘积之积为 $C_{xy}$，$C_x=d^{-1}\sum_{y\sim x}C_{xy}$。$C_x$ 在揭示 $X_x$ 前可知。因此

$$
\sum_{y\in W}a_y=\sum_{y\in W}\mathbb E f_d(h_y)
            -d\sum_{x\in U}\mathbb E[\delta_x C_x]. \tag{C}
$$

**先用条件参考律中心化。** 在 $\mathsf P_W$ 下

$$
\overline C_x=\mathbb E_{\mathsf P_W} C_x
 =\frac{(P f_d(h))_x}{1-q_x}.
$$

此处 $h_y$ 对 $y\in W$ 只依赖 $X_W$。给定 $X_W$ 后，$C_{xy}\in[0,1]$，每个随机输入 $X_z$，$z\ne x$，至多出现在两项中。逐输入作 Cauchy–Schwarz 并用区间长度为 1 的中心化对数矩母函数上界 $t^2/8$，得

$$
\mathsf P_W(|C_x-\overline C_x|>u)\le2e^{-du^2},\qquad
\mathbb E_{\mathsf P_W}e^{d(C_x-\overline C_x)^2/2}\le3 .
$$

第二式由第一式积分而得。给定 $X_W$，随机部分只读 $T_x=\{z:\operatorname{dist}(x,z)=2\}$。令 $D_x(W)$ 为条件律限制到 $T_x$ 后相对于条件乘积的散度。每个输入只属于 $\binom d2$ 个 $T_x$，由原稿第 5 页的限制熵链式估计，

$$
\sum_x\mathbb E D_x(W)\le \binom d2 D.
$$

将指数矩界代入熵变分不等式，得到

$$
\sum_x\mathbb E_\nu |C_x-\overline C_x|^2
\le\frac2d\left(\binom d2D+\frac n2\log3\right)
=O(n/d).
$$

**改成确定性权重。** 令 $R_x^*=(P f_d(Pa))_x$。因 $(1-q_x)^{-1}=1+O(p)$，$P$ 在平方范数下为压缩，且 $f_d$ 的 Lipschitz 常数有界，(5) 给

$$
\sum_x\mathbb E |C_x-R_x^*|^2=O(n\log d/d).
$$

又有 $|C_x-R_x^*|\le1$，$|\delta_x|\le\sqrt{2pJ_x}+2J_x$。这里必须保留 $p$ 因子，直接用普通 Pinsker 不够。故

$$
d\sum_x\mathbb E |\delta_x|\,|C_x-R_x^*|
\le d\sqrt{2pD\,O(n\log d/d)}+2dD
=O(n\sqrt{\log d}/d). \tag{D}
$$

这一步不要求误差和实际条件概率相互独立。

**吸收线性项。** $\mathbb E\delta_x=p(t_x-a_x)$。在 (C) 第一项用二阶 Taylor，$\mathbb E h=Pa$ 使线性项消失。由 (5) 和 (D)，

$$
\sum_{y\in W}a_y
\le\sum_{y\in W}\left(f_d((Pa)_y)-dp\,f_d((Pa)_y)(P(t-a))_y\right)
+O(n\log d/d).
$$

将 $dp$ 换成 $dL$ 的总代价至多 $d|p-L|\sum|t-a|=O(n/d^{3/2})$。于是括号内为 $f_d$ 在 $(Pa)_y$ 处的切线取值，凸性及再一次 Jensen 给

$$
\sum_{y\in W}a_y\le\sum_{y\in W} f_d((Pt)_y)+O(n\log d/d)
\le\sum_{x\in U} f_d(t_x)+O(n\log d/d). \tag{E}
$$

这里 $(Pt)_y$ 可以大于 1，$f_d$ 在整个非负半轴仍然凸。

## 4. 中间点数与体积分数

将 (E) 代入原稿第 10 页的单侧自由能上界。$D/p=O(n/d)$，$\sum t_v=O(n)$，$L/p=1+O(1/d)$。和同页独立试探分布的下界比较，两侧分别给

$$
0\le\sum_{x\in U}\big(G_d(u_d)-G_d(t_x)\big)
\le C n\log d/d. \tag{F}
$$

对任意固定小邻域，$G_d$ 在两端点邻域外的损失一致为正。再用第 2 节固定偏差的异常点数 $O_\gamma(D/p)$，得

$$
M=V\setminus(H\cup B),\qquad |M|\le C n\log d/d=o(n/\sqrt d).
$$

结合 (B) 及原稿 (17) 的计数恒等式，

$$
\big||H|-n/2\big|\le |M|+(e(H)+e(B))/d\le C n\log d/d. \tag{G}
$$

为使体积分数的量词更清楚，还可定量化 (18)。设 $m_d(t)=\operatorname{dist}(t,\{\ell_d,u_d\})$，则对所有 $t\ge0$ 有

$$
G_d(u_d)-G_d(t)\ge c_1\min\{m_d(t)^2,m_d(t)\}
$$

且 $c_1>0$ 与 $d$ 无关。因为端点处 $G_d''(z)=((dL)^2\ell_d u_d-1)/z$ 严格小于零且一致离零，紧区间上远离两个最大值时有固定损失，$t$ 充分大时损失至少线性增长。对 (F) 先在 $m_d(t)\le1$ 上用 Cauchy，再估计其余项，得 $\sum_v m_d(t_v)\le Cn\sqrt{\log d/d}$。(6) 使相同上界对 $a_v$ 也成立。取 $\gamma<\chi/8$，则 $H$ 中的 $a_v$ 的最近端点为 $u_d$，$B$ 中为 $\ell_d$。其余点用 $|M|$ 控制。记 $Q_E=2|E\cap H|/n$，$Q_O=2|O\cap H|/n$，固定计数给

$$
\frac{2N_E}{pn}=\ell_d+\chi_d Q_E+O(\sqrt{\log d/d}),\qquad
Q_E+Q_O=1+O(\log d/d). \tag{H}
$$

故对 (A) 中的固定 $\alpha$，或以 $\ell_d,\chi_d$ 为准且 $\alpha\ge C_0\sqrt{\log d/d}$ 的区间，可取 $Q=Q_E\in[\alpha/3,6\alpha]$。若研究靠近上端点的对称区间，改取 $Q=Q_O$ 即可。下文用 $U$ 表示选定的奇偶类，另一侧为 $U^c$。

## 5. 短时噪声积分给出完整对数因子

先在任意 $m$ 维符号立方体上取密度 $0<Q<e^{-1}$ 的集合 $A$，令 $f=\mathbf1_A$，$\Lambda=\log(1/Q)$，$\rho=(\Lambda-1)/(\Lambda+1)$。噪声算子 $T_t f(x)=\mathbb E[f(Y)\mid x]$ 的条件坐标独立且 $\mathbb E[Y_i\mid x]=t x_i$。$D_i=(I-\mathrm{flip}_i)/2$。所有内积以均匀概率归一化。

**噪声稳定度。** 有

$$
\langle f,T_\rho f\rangle=\|T_{\sqrt\rho}f\|_2^2
\le \|f\|_{1+\rho}^2
= Q^{2/(1+\rho)}=Q/e.
$$

为避免引入额外输入，给出所用超收缩不等式的短证。设 $h=1+\rho\in(1,2)$，$A_h(x)=((1+x)^h+(1-x)^h)/2$，$0\le x<1$。有 $A_h\ge1$，由凸性 $A_h''\ge h(h-1)$，故 $(A_h^{2/h})''\ge2(h-1)$。在零点积分两次并用连续性延至 1，得到 $A_h(x)^{2/h}\ge1+(h-1)x^2$。对两个非负函数值提取其平均即为一维 $\|T_{\sqrt\rho}g\|_2\le\|g\|_h$。分离最后一维 $z$，其余为 $x$，用 Minkowski
$\|\|g\|_{h,z}\|_{2,x}\le\|\|g\|_{2,x}\|_{h,z}$，逐维归纳即可。

**把积分折到外侧。** 按符号字符展开可得

$$
(1-e^{-1})Q\le Q-\langle f,T_\rho f\rangle
=\int_\rho^1\sum_i\langle D_i f,D_iT_t f\rangle\,\frac{dt}{t}.
$$

在一条过界边上，外侧的 $D_i f=-1/2$，两端的 $D_iT_t f$ 互为相反数。把内侧的贡献并到外侧，得到被积和的上界

$$
\mathbb E_x\left[\mathbf 1_{\{x\notin A\}}
      \sum_{i:x^{(i)}\in A}|D_iT_t f(x)|\right] .
$$

固定 $x$，按 $Y_i=x_i$ 或 $Y_i=-x_i$ 分别取 $f(Y)$ 的条件均值 $g_i^+,g_i^-$，则 $D_iT_t f(x)=t(g_i^+-g_i^-)/2$，故逐项有 $|D_iT_t f|\le t/2$。同时，条件分布下 $(x_iY_i-t)/\sqrt{1-t^2}$ 是一组标准正交的零均值函数，其与 $f(Y)$ 的内积为 $\sqrt{1-t^2}(g_i^+-g_i^-)/2$。Bessel 给

$$
\sum_i |D_iT_t f(x)|^2
\le \frac{t^2}{1-t^2}\operatorname{Var}(f(Y)\mid x)
\le\frac{t^2}{4(1-t^2)}.
$$

设外侧点有 $k$ 个邻点在 $A$。逐项积分的代价至多 $k(1-\rho)/2=k/(1+\Lambda)$。若用 Bessel 和 Cauchy，代价至多
$\sqrt{k}\arccos(\rho)/2=\sqrt{k}\arctan(1/\sqrt\Lambda)\le\sqrt{k/\Lambda}$。
这两个界是逐点成立的，故允许根据外侧点选择其中一个。

**回到删坐标后的奇偶类。** 取 $A=H\cap U$，$W=H\cap U^c$，$k_y=|N(y)\cap A|$，$y\in U^c$。每次删一个坐标将 $U$ 识别为 $d-1$ 维立方体。沿所删坐标与 $y$ 匹配的 $x\in U$ 若在 $A$ 外，其小立方体内的 $A$ 邻点数恰为 $k_y$。对 $y\in W$ 用逐项界，对 $y\notin W$ 用 Bessel 界。平均所删的坐标得到

$$
\begin{aligned}
\tfrac n2(1-e^{-1})Q
&\le \sum_{y\in W}(1-k_y/d)\frac{k_y}{1+\Lambda}
 +\sum_{y\notin W,\ y\in U^c}(1-k_y/d)\sqrt{k_y/\Lambda}\\
&\le \frac{e(H)}{1+\Lambda}
 +\sqrt{\frac d\Lambda}
       \left(\frac n2-|H|+\frac{e(H)}d\right).
\end{aligned}\tag{I}
$$

第一项用 $\sum_{y\in W}k_y=e(H)$。第二项用 $\sum_{y\in U^c}k_y=d|A|$，从而括号恰为 $\sum_{y\in U^c\setminus W}(1-k_y/d)\ge0$。这里不能把全部外侧点都按 $\sqrt{k}$ 收费，否则只能得到平方根对数因子。

由 (B)、(G)，(I) 的第二项为 $O(n\log d/\sqrt{d\Lambda})$。对固定 $\alpha$，它是 $o(nQ)$。对于可变 $\alpha$，只需 $Q\sqrt{\log(1/Q)}$ 至少是 $\log d/\sqrt d$ 的足够大常数倍。函数 $x\sqrt{\log(1/x)}$ 在 $0<x\le e^{-1}$ 上递增，在 $x=C_0\sqrt{\log d/d}/3$ 处与 $(C_0/(3\sqrt2))\log d/\sqrt d$ 渐近相等，故也可由选择 $C_0$ 保证。于是

$$
e(H)\ge c_2 n Q(1+\Lambda)\ge c_3 n\alpha\log(1/\alpha).
$$

和 (B) 比较，增大 $d$ 后可吸收 $O(n\log d/\sqrt d)$，得到 $D\ge c_4\alpha\log(1/\alpha)n/d^2$。若 $D>n/d^2$，缩小 $c_4$ 后同一结论自动成立。

最后在所研究的计数事件中选取概率最大的记录，记录数对数为 $O(d+nd^{-19})$，即使在上述最小 $\alpha$ 处也为 $o(\alpha\log(1/\alpha)n/d^2)$。因此可从最大记录的成本扣除这部分而得到 (A)。这里所有常数均与 $\alpha$ 无关。

## 6. 正向倾斜时如何使用这个成本

这一节的编号引用 `endpoint.tex`。固定 $0\le s\le S$，把权重乘以 $e^{sN/d}$，其中 $N=N_E$。即 $\lambda_E=\lambda e^{s/d}$，$\lambda_O=\lambda$，单点概率分别为 $p_E,p_O$。正向倾斜后，小计数截断在全空间的概率可能很小。即使已经截断，两个样本排序后的并集也未必满足截断。下面分别处理。

### 6.1 两个截断与边界带

令 $w$ 是 $e^{-cx}$ 的固定点。先选很小的固定 $\alpha>0$，使

$$
\alpha<\min\{1/32,(w-\ell)/(4\chi)\},\qquad
K_0\log(1/\alpha)>5S(c+1)\chi/2+1.
$$

取 $K_\delta=\lfloor(\ell+\delta\chi)pn/2\rfloor$，$\mathcal A=\{N\le K_\alpha\}$，$\mathcal B=\{N\le K_{4\alpha}\}$。记 $Z_{\mathcal A},Z_{\mathcal B},Z_{\rm all}$ 为正向倾斜后的相应配分函数，$\pi$ 为正向倾斜并限制到 $\mathcal A$ 后的概率律。未倾斜时由固定参数的端点集中及对称性，$2N/(pn)\in[\ell-\alpha\chi,\ell+\alpha\chi]$ 的概率趋于 $1/2$。对固定多项式宽度 $d^m$，区间 $K_\alpha-d^m\le N\le K_{4\alpha}$ 包含在 (A) 的区间内。用上述低相事件估计分母，得到

$$
\frac{Z_{\{K_\alpha-d^m\le N\le K_{4\alpha}\}}}{Z_{\mathcal A}}
\le 3\exp\left[-K_0\alpha\log(1/\alpha)\frac n{d^2}
                    +\frac{5S\alpha\chi pn}{2d}\right]
\le e^{-\Omega_\alpha(n/d^2)}. \tag{J}
$$

故 $\pi$ 下的上边界带概率和 $\log(Z_{\mathcal B}/Z_{\mathcal A})$ 都指数小。这里 $\alpha$ 依赖固定的 $S$。若同时研究负向与正向倾斜，在同一个小截断上，负向的一侧也可用原稿的单调性处理。

### 6.2 条件乘积的散度损失

直接在 $\pi$ 下制作原稿第 4 页的自适应记录。给定奇侧 $X_O$ 后，可用偶点个数记为 $m_0$。未截断的条件参考律 $\mathsf P$ 是可用点上参数 $p_E$ 的乘积。给定奇侧后的 $\pi$ 正是 $\mathsf P$ 限制到 $N\le K_\alpha$。令

$$
b(X_O)=\Pr(\operatorname{Bin}(m_0,p_E)\le K_\alpha).
$$

逐个奇侧配置有

$$
-\log b(X_O)\le C n^2\,\pi(N=K_\alpha\mid X_O). \tag{K}
$$

若 $K_\alpha\ge m_0$，左端为零。若 $K_\alpha$ 在二项分布的一个众数处或其右侧，右尾概率至多为 $m_0$ 倍的顶点质量，用 $-\log b\le(1-b)/b$ 即可。若在众数左侧，截断后的顶点概率至少 $1/(K_\alpha+1)$，而 $-\log b\le-m_0\log(1-p_E)=O(n/d)$，也足够。由 (J) 得 $\mathbb E_\pi[-\log b]\le e^{-\Omega_\alpha(n/d^2)}$。

因此正向截断律在给定奇侧后的条件分布与乘积的总变差平均至多 $\mathbb E_\pi(1-b)$，指数小。给定偶侧后奇侧仍为乘积。原稿 (6) 的空中心局部噪声估计保持成立，邻居占据数上尾改用 $\max(p_E,p_O)=O(1/d)$ 支配。逐样本的自适应残差递推无需修改。

给定一个记录后的分布记为 $\nu$，令 $D_{\mathcal A}=D(\nu\Vert\pi)$。除原稿的好记录条件外，再要求 $\mathbb E_\nu[-\log b]\le nd^{-J}$。按所有记录平均并用 Markov，新增坏记录的总质量指数小。对好记录，链式法则给

$$
\begin{aligned}
\mathbb E_\nu D(\nu_{E\mid O}\Vert\mathsf P)
&=\mathbb E_\nu D(\nu_{E\mid O}\Vert\pi_{E\mid O})
      +\mathbb E_\nu[-\log b]\\
&\le 2nd^{-J}.
\end{aligned}
$$

另一侧的条件散度至多 $nd^{-J}$。故原稿 (7)–(9) 的全部结论保留，常数允许变大。与第 3 节不同，此处记录散度相对于**已截断**的参考律。额外的条件损失由 (K) 单独处理。

### 6.3 只在偶侧作排序

取任一保奇偶自同构 $\sigma$，只比较偶侧边际。由原稿 (7) 的固定容差近似方程 $a_x\approx f((Pa)_x)$，从 $[0,1]$ 开始迭代有限次嵌套区间，得到对每个所需的小固定 $\delta>0$，

$$
\#\{x\in E:a_x<\ell-\delta\}=O_\delta(nd^{1-J}).
$$

由固定偶侧计数和原稿 (8) 的单点熵估计，

$$
\frac2n\sum_{x\in E}a_x\le\frac{2K_\alpha}{np_E}+o(1)
\le\ell+\alpha\chi+o(1).
$$

故 $\max(a_x,a_{\sigma x})$ 在偶侧的平均至多 $\ell+2\alpha\chi+\delta+o(1)$，因为两值之和减去其最小值就是最大值。先固定 $\delta\le\alpha\chi/8$，再选原稿的记录容差即可。

用新鲜共同均匀数按原稿第 6 页耦合两个偶侧输入。在原历史上把每个阈值裁剪到离相应 $p_E a$ 不超过 $p_E\delta$ 的区间。由原稿 (9)，两输入的期望改动位数为 $O_\delta(nd^{-J})$。裁剪后并集逐点被同一独立均匀数组产生的参数

$$
p_E\big(\max(a_x,a_{\sigma x})+\delta\big)
$$

的独立位支配。其总均值至多 $(pn/2)(\ell+3\alpha\chi)$，与 $K_{4\alpha}$ 之间尚有常数乘 $\alpha pn$ 的余量。用 Chernoff 处理独立位超过一半余量，再对改动位数用 Markov，可知**未经裁剪**的并集超过 $\mathcal B$ 的概率

$$
\zeta\le e^{-\Omega_\alpha(n/d)}+O_\alpha(d^{1-J}).
$$

对一个偶侧分布，按原稿 (10) 在奇侧最优补全，记得到的自由能为 $\mathcal F$。两输入各至少为 $\log Z_{\mathcal A}-D_{\mathcal A}$。交集必在 $\mathcal A$ 内，故其自由能至多 $\log Z_{\mathcal A}$。将并集按是否超过 $\mathcal B$ 分裂，二元熵至多 $\log 2$，故

$$
\begin{aligned}
\mathcal F(\mathrm{union})
&\le \log 2+(1-\zeta)\log Z_{\mathcal B}+\zeta\log Z_{\rm all}\\
&\le \log Z_{\mathcal A}+O_\alpha(nd^{-J}).
\end{aligned}
$$

最后一步用 (J)、$\log Z_{\rm all}=O(n/d)$、$Z_{\mathcal A}\ge1$ 及固定 $J$ 下 $nd^{-J}\to\infty$。交并排序的熵和不减，偶侧期望总占据数守恒，因此原稿 (10) 变为

$$
\log(1+\lambda_O)\sum_{y\in O}G_y\le O_\alpha(nd^{-J}).
$$

这个幂次与原稿在好记录上的估计相同，足以得到 (11)、(12) 在偶侧的结论。无需证明奇侧排序后最优偶侧补全仍落在截断内。

### 6.4 单侧排序足以选相

对偶侧 $x$，原稿 (12) 只涉及二步走的两个偶端点。结合两侧 (7) 可以推出 $a_x$ 逼近 $f(f(a_x))$，继而在偶侧分成 $\ell,w,u$ 三类。按偶侧 $P^2$ 的谱隙，主标签之外的点数为 $O(nd^{1-\beta})$，其中 $\beta=(J-1)/2$。已知偶侧均值至多 $\ell+\alpha\chi+o(1)$，且 $\alpha\chi<(w-\ell)/4$，选小的固定标签半径即可排除 $w,u$。因此偶侧主标签为 $\ell$。利用正则性与奇侧的 (7)，奇侧 $a_y$ 接近 $f(\ell)=u$，例外点数同阶。再次用正则性并代回 (7) 的第一行即可得到场的两支。

最后在截断律 $\pi$ 内平均记录，用保奇偶对称性把分侧平均化为逐点概率，选 $J>2M+12$。这给出原稿 (5) 对所有固定 $M$ 和固定容差的逐点尾界，且对 $0\le s\le S$ 一致。上限误差由 (J) 控制，删点树上的空置条件代价仍为多项式。因此正向倾斜的后续删点递推也适用。

**审查结论。** 线性响应与短时噪声积分均成立，给出 (A) 的完整对数因子。若要将它用于正向倾斜的局部引理，单靠边界带很小无法直接照搬原稿对未截断测度的条件化步骤。上面的条件二项分布损失和放宽一次上限后的排序估计补足了这一处。
