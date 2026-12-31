# 有限活动度下的平衡阈值及其推论核查

## 审查结论与前提

**以下应用推导成立，前提是相集中估计成立。** 这里独立核对标量函数、常数、阈值事件、面拼接、临界翻转和量词。本文不验证相集中定理本身。特别是临界点的局部翻转只使用固定误差下的高概率集中，毋须先证明收敛速度随误差一致。

令 $Q_d=\{0,1\}^d$，$n=2^d$，$p=\lambda/(1+\lambda)$，$L=\log(1+\lambda)$。独立集 $I$ 的概率为 $\mu(I)=\lambda^{|I|}/Z_d(\lambda)$。记
$$
Z_I=\frac1{pn}(|I\cap E|,|I\cap O|),\qquad
\mathsf{Bal}_\theta=\{\min Z_I>\theta\}.
$$
考虑任意 $d\to\infty$、$d\lambda\to c\in(0,\infty)$。设 $\ell=\ell(c),u=u(c)$ 是 $f_c\circ f_c$ 的最小和最大不动点，其中 $f_c(x)=e^{-cx}$。记
$$
\mathcal P_c=\{(\ell/2,u/2),(u/2,\ell/2)\},\qquad
\mathcal S_c=\operatorname{conv}(\mathcal P_c).
$$

应用部分的两个输入应分开看。对每个固定 $\eta>0$，
$$
\begin{aligned}
(\mathrm P)\qquad
&\mu(\operatorname{dist}_\infty(Z_I,\mathcal P_c)>\eta)
\le \exp(-\Omega_{c,\eta}(n/d^2)),\\
(\mathrm S)\qquad
&\mu(\operatorname{dist}_\infty(Z_I,\mathcal S_c)>\eta)
\le \exp(-\Omega_{c,\eta}(n/d)).
\end{aligned}
$$
仅用 (P) 即可推出题设的低于阈值时趋于一、高于阈值时的双向指数估计、临界点的小量结论和线段内点球的双向估计。低于阈值时若进一步宣称补事件概率为 $\exp(-\Theta(n/d))$，下面的证明使用 (S)。全部活动度的统一结论另用 *Balanced independent sets in the discrete cube* 的定理 (1) 来处理 $d\lambda$ 大的范围。

## 1．标量方程与阈值

### 两周期的全部解

$f_c$ 严格递减，其唯一不动点 $w$ 满足 $\log w=-cw$，故 $w'(c)=-w^2/(1+cw)<0$，且 $w(e)=1/e$。任何非平凡两周期依次记为 $\ell<u$，令
$$
r=\log(u/\ell)=c(u-\ell)>0,\quad
A=c\ell=\frac r{e^r-1},\qquad B=cu=A+r=\frac r{1-e^{-r}}.
$$
那么 $\ell=e^{-B}$，$u=e^{-A}$，$c=Ae^B=Be^A$。反向代入可知每个 $r>0$ 都给出一对解。由
$$
\frac{d}{dr}\log c=\frac1r-\frac{r}{4\sinh^2(r/2)}>0
$$
以及 $c(0+)=e$、$c(+\infty)=+\infty$，知 $c>e$ 时恰有一对，$c\le e$ 时没有非平凡两周期。非平凡两周期必有 $\ell<w<u$，因为 $f_c$ 递减并互换这两个端点。由此也核实了 $\mathcal P_c$ 的分岔位置。

当 $r>0$ 时，$A'<0$ 由 $1-e^{-r}<r$ 得到，$B'>0$ 由 $1+r<e^r$ 得到。因此 $\ell$ 从 $1/e$ 严格下降到 $0$，$u$ 从 $1/e$ 严格上升到 $1$。在 $0<c\le e$ 上两者均为 $w$，均随 $c$ 下降。特别要注意 $u$ 在整个正半轴上并不单调。

### 两端之和

写 $t=r/2$，则 $A=t\coth t-t$、$B=t\coth t+t$。直接计算得
$$
\log\frac{\ell+u}{2}=\log\cosh t-t\coth t,\qquad
\frac{d}{dt}\log\frac{\ell+u}{2}
=\frac{t-\tanh t}{\sinh^2t}>0.
$$
在 $t\downarrow0$ 时左式趋于 $-1$。再用 $c\le e$ 时 $w\ge1/e$，得到所有 $c>0$ 上
$$
\ell(c)+u(c)\ge 2/e,
$$
且仅在 $c=e$ 取等。这条下界恰好保证两面拼接后两侧都能超过任何固定 $\theta<1/(2e)$。

### 选取正确的根

固定 $0<\theta<1/(2e)$。$\ell(c)=2\theta$ 在 $c>e$ 有唯一解 $c_\theta$。此时 $B=\log(1/(2\theta))>1$，$A=2\theta c_\theta<1$。因此
$$
c_\theta e^{-2\theta c_\theta}=\log(1/(2\theta)),\qquad
e<c_\theta<1/(2\theta).
$$
函数 $x\mapsto xe^{-2\theta x}$ 在这个区间上严格递增。另一个正根为 $\log(1/(2\theta))/(2\theta)$，对应 $w=2\theta$，与所需的非平凡两周期下端不同。若用 Lambert 函数，应取主支
$$
c_\theta=-\frac{W_0(-2\theta\log(1/(2\theta)))}{2\theta}.
$$
$c_\theta$ 随 $\theta$ 严格递减，在 $\theta\downarrow0$ 时趋于无穷，在 $\theta\uparrow1/(2e)$ 时趋于 $e$。

### $\theta=1/10$ 的可复算区间

设 $F(x)=xe^{-x/5}-\log5$。有理数区间算术给出
$$
\boxed{2.84053224172356047116<c_{1/10}<2.84053224172356047117}.
$$
相应地 $\ell=0.2$，且 $0.56659730482676572504<u<0.56659730482676572506$。另一个根为 $5\log5>8$。

下列验证只需有理数四则运算。取 $z=2/3$，
$$
B_0=2\sum_{j=0}^{90}\frac{z^{2j+1}}{2j+1},\quad
B_1=B_0+\frac{2z^{183}}{183(1-z^2)},\quad
T_m(y)=\sum_{j=0}^{m}\frac{(-y)^j}{j!}.
$$
由几何级数余项 $B_0<\log5<B_1$。对 $0<y<1$，交错级数给出 $T_{31}(y)<e^{-y}<T_{30}(y)$。将左右端点 $x_-,x_+$ 作为精确十进有理数，计算 $[xT_{31}(x/5)-B_1,\,xT_{30}(x/5)-B_0]$ 得
$$
-951<10^{24}F(x_-)<-950,\qquad
1496<10^{24}F(x_+)<1497.
$$
由严格单调性即得上述根区间。

## 2．两个开区间

**当 $0<c<c_\theta$。** 取 $\eta=(\ell/2-\theta)/2>0$。$\mathcal P_c$ 以及整条 $\mathcal S_c$ 的每个坐标都至少为 $\ell/2$。故 $\mathsf{Bal}_\theta^c$ 迫使到 $\mathcal S_c$ 及 $\mathcal P_c$ 的距离都大于 $\eta$。由 (P) 得 $\mu(\mathsf{Bal}_\theta)\to1$。若有 (S)，又因空集属于补事件且 $Z_d(\lambda)\le(1+\lambda)^n$，得到
$$
e^{-Ln}\le\mu(\mathsf{Bal}_\theta^c)\le e^{-\Omega(n/d)}.
$$
由于 $dL\to c$，补事件概率为 $\exp(-\Theta(n/d))$。

**当 $c>c_\theta$。** 取 $\eta=(\theta-\ell/2)/2>0$，则 $\mathsf{Bal}_\theta$ 迫使到两个端点的距离均大于 $\eta$，由 (P) 得 $\exp(-\Omega(n/d^2))$ 上界。

为证匹配的概率下界，取 $M=n/2$，在两个平行的 $(d-1)$ 维面上独立采样 $J,K$，按其余坐标对齐。因为 $(d-1)\lambda\to c$，(P) 仍适用，归一化分母为 $pM$。选足够小的固定 $\xi>0$，使两个端点的 $\xi$ 邻域互不相交且
$$
\frac{\ell+u}{4}-\frac{3\xi}{2}>\theta.
$$
两面按局部奇偶性落在同一个端点邻域的概率至少为 $1/2-o(1)$，由两个邻域概率的平方和得出。每个顶点的无条件占据概率至多 $p$，故 $\mathbb E|J\cap K|\le p^2M$。再要求 $|J\cap K|\le\xi pM$，由 Markov 至多损失 $p/\xi=o(1)$ 的概率。

保留第一面的 $J$ 和第二面的 $K\setminus J$。第二面局部奇偶性在全局反转，每个全局计数至少为 $[(\ell+u)/2-3\xi]pM>\theta pn$。由第一面确定 $J$，第二面被删的点只能从 $J$ 中选，所以每个输出的原像权重至多是其权重的 $(1+\lambda)^{|J|}$ 倍。用 $|J|\le[(\ell+u)/2+2\xi]pM$ 和 $Z_d(\lambda)\le Z_{d-1}(\lambda)^2$，有
$$
\mu(\mathsf{Bal}_\theta)\ge(1/2-o(1))
 \exp\!\left(-\left[\frac{\ell+u}{2}+2\xi\right]pML\right).
$$
因此负对数为 $\Theta(n/d^2)$。先取上极限，再令 $\xi\downarrow0$，还得到 $\limsup d^2[-\log\mu(\mathsf{Bal}_\theta)]/n\le c^2(\ell+u)/4$。没有从此推出精确首项。

## 3．临界点的单面翻转

设 $d\lambda\to c_\theta$，所有标量均取临界值。记
$$
\delta=\frac{u-\ell}{2}>0,\quad M(I)=|I\cap E|-|I\cap O|.
$$
在两个端点，较小的坐标都是 $\theta$，较大的坐标都是 $\theta+\delta$。取任意固定整数 $k$，使 $m=2^k\ge16/\delta$，再取 $d>k$。按前 $k$ 位将立方体分成 $m$ 个面。令 $\rho=\delta/(8m)$，下面所有概率极限都先在这个固定的 $k$ 下取得。

### 高概率事件与选择面的依赖性

由 (P)，以概率 $1-o_k(1)$ 同时有
$$
\min Z_I\ge\theta-\rho,\qquad |M(I)|\ge\delta pn/2.
$$
按固定次序暴露任何顶点，给定其余全部顶点时占据参数只能为 $0$ 或 $p$，故给定部分历史时参数至多为 $p$。逐点用共同均匀数可将 $I$ 耦合为独立 Bernoulli$(p)$ 集合的子集。特别地，每个面 $F$ 上 $|I\cap F|$ 受 $\operatorname{Bin}(n/m,p)$ 支配，两个不同顶点同时被占据的概率至多 $p^2$。并集界给出
$$
\Pr(\exists F:\ |I\cap F|>2pn/m)\le m\exp(-pn/(3m))=o_k(1).
$$

设 $x^{(j)}$ 是翻转坐标 $j$ 得到的点。若把 $F$ 中的样本按自由坐标 $k+1$ 翻转，面内仍独立。潜在的跨面冲突数为
$$
C_F(I)=\sum_{x\in F}\sum_{i=1}^k
\mathbf1_{\{x^{(k+1)}\in I\}}\mathbf1_{\{x^{(i)}\in I\}} .
$$
每一项涉及两个不同顶点，故 $\mathbb E C_F\le knp^2/m$。选面依赖样本，因此先对所有面同时控制，
$$
\Pr(\exists F:\ C_F>\rho pn)\le\frac{knp^2}{\rho pn}=\frac{8kmp}{\delta}=o_k(1).
$$
此处不能直接把固定面的期望估计当作被选面的期望估计。把以上三个要求的交集记为 $\mathcal G_k$，其概率趋于一。

### 翻转与严格门槛

对 $I\in\mathcal G_k$，用全局多数类作为正号。令
$$
D_F=\operatorname{sgn}M(I)
\big(|I\cap E\cap F|-|I\cap O\cap F|\big).
$$
面差的和为 $|M(I)|$。取最大者，平局时取固定序列中的第一个。于是
$$
\delta pn/(2m)\le D_F\le |I\cap F|\le2pn/m.
$$
在此面内翻转坐标 $k+1$，然后只删除与该面新占据点相邻的面外占据点。删除数至多 $C_F\le\rho pn$。翻转使原少数类增加 $D_F$，原多数类减少 $D_F$，这里没有额外因子二。以 $pn$ 归一化，输出中原少数类计数至少为
$$
\theta-\rho+\frac{\delta}{2m}-\rho=\theta+\frac{\delta}{4m}>\theta,
$$
原多数类计数至少为
$$
\theta-\rho+\frac{\delta}{2}-\frac2m-\rho
=\theta+\frac{\delta}{2}-\frac{2+\delta/4}{m}>\theta .
$$
最后一步由 $m\ge16/\delta$ 及 $\delta\le1/2$ 保证。面外删除不会引入新边。因此输出是满足严格门槛的独立集。

### 反向恢复的加权代价

给定输出 $J$ 和所选面 $F$，在面内按同一坐标翻转即可恢复原面内配置。被删除点只能来自
$$
B_F(J)=\{x^{(i)}:x\in J\cap F,\ 1\le i\le k\},\qquad
|B_F(J)|\le k|J\cap F|\le2kpn/m.
$$
候选集合用输出面内占据点确定，面内点在删除时全部保留。对每个恢复子集 $R$，输入权重为 $\lambda^{|J|}\lambda^{|R|}$。过计所有子集，再对 $m$ 个可能的面求和，原像总权重至多
$$
\lambda^{|J|}\,m(1+\lambda)^{2kpn/m}.
$$
坐标 $k+1$ 已固定，也无须猜多数类的方向。输入输出在同一个 $d$ 维立方体上，配分函数直接抵消，得到
$$
0\le-\log\mu(\mathsf{Bal}_\theta)
\le-\log\mu(\mathcal G_k)+\log m+\frac{2k}{m}pLn.
$$
对每个固定的合格 $k$，$d^2pL\to c_\theta^2$。因此
$$
\limsup_{d\to\infty}\frac{d^2}{n}
[-\log\mu(\mathsf{Bal}_\theta)]\le\frac{2k}{2^k}c_\theta^2.
$$
此后才令 $k\to\infty$，得 $\boxed{-\log\mu(\mathsf{Bal}_\theta)=o(n/d^2)}$。全过程没有让 (P) 的误差随 $d$ 缩小。

## 4．统一下限与精确可取区间

令 $s=\min(p,d^{-1/2})$。对任意固定 $\varepsilon>0$，取主稿定理 (1) 中的常数 $C_*$，必要时增大到 $C_*>c_\theta+\varepsilon$。当 $d\lambda\ge C_*$，已有 $-\log\mu(\mathsf{Bal}_\theta)=\Theta_\theta(Lsn)$。剩余范围
$$
c_\theta+\varepsilon\le d\lambda\le C_*
$$
是紧区间。如果负对数与 $Lsn$ 之比没有正的统一下界或有限统一上界，则可选出比值趋零或趋于无穷的序列，取子列使 $d\lambda\to c$ 落在该区间内。此时 $Lsn\sim c^2n/d^2$，与第 2 节的双向估计矛盾。这个论证不要求先知道 (P) 的常数如何依赖 $c$。

故对于固定 $\theta\in(0,1/(2e))$，使某组正常数和 $d_0$ 能够对全部 $d\ge d_0,\lambda\ge C/d$ 给出双向统一估计的下限参数 $C$，**精确范围是 $(c_\theta,\infty)$**。$C=c_\theta$ 取 $\lambda=c_\theta/d$ 就与第 3 节矛盾，更小的 $C$ 也包含该反例。即使把端点改成 $\lambda>c_\theta/d$，仍可取 $\lambda=(c_\theta+1/d)/d$ 否定统一下界。代入 $\theta=1/10$ 正好是 Hadas–Peled 猜想 14.5 的两个量级。

低侧的量词需要另作说明。对任意紧子区间 $K\subset(0,c_\theta)$，同样的子列论证给出 $d\lambda\in K$ 上的统一估计。若允许 $d\lambda\to0$，原结论不能无条件推广至所有更小的活动度，例如 $\lambda=o(1/n)$ 时空集概率趋于一。若另有 $pn\to\infty$，则可以用上面的独立乘积耦合 $I\subseteq B$ 来证明平衡概率仍趋于一。因为 $\Pr(v\in I)=p\Pr(N(v)\cap I=\varnothing)\ge p(1-dp)$，所以 $\mathbb E|B\setminus I|\le d p^2 n=o(pn)$，而 $B$ 的两侧计数均为 $(1/2+o_{\Pr}(1))pn$。

## 5．两个可进一步核实的结论

### 线段的任意相对内点

设 $c>e$，令 $z$ 是线段 $\mathcal S_c$ 的相对内点，$U$ 是以它为中心的固定开球，闭包不含两个端点。到端点集的距离有正下界，故由 (P) 得 $\mu(Z_I\in U)\le e^{-\Omega(n/d^2)}$。

对下界，写 $z=\alpha z_1+(1-\alpha)z_2$，$z_1,z_2$ 为端点。取固定 $k$ 和 $m=2^k$，使某个 $j/m$ 代替 $\alpha$ 得到的 $z'$ 落在 $U$ 内。选小常数 $\eta>0$，使 $z'$ 的闭 $\ell_\infty$ 半径 $2\eta$ 球包含在 $U$ 内，且两个端点的 $\eta$ 邻域不交，$\eta<1/4$。

独立采样 $m$ 个 $(d-k)$ 维面。因 $(d-k)\lambda\to c$，在其中 $j$ 个面预设全局方向 $z_1$，其余预设 $z_2$。局部奇偶性需按前缀奇偶性转换。给定的每个方向以概率 $1/2-o(1)$ 达到 $\eta$ 精度，由对称性和 (P) 得出。全部达到的概率为 $2^{-m}+o_k(1)>0$，这里 $m$ 固定。面间冲突数期望至多 $knp^2/2$，故再要求冲突数至多 $\eta pn$ 仅损失 $o_k(1)$ 概率。

所有跨面边都从前 $k$ 位前缀为偶的面连到前缀为奇的面。**只删除前缀为奇的面上的冲突点**，使另一端永远完整保留。输出落在 $U$ 内，且可恢复的被删位置至多有 $k$ 乘所有前缀偶面占据数。在上述精度要求下每面的占据数至多 $2pn/m$，故候选数至多 $kpn$。原像总权重至多为输出权重的 $(1+\lambda)^{kpn}$ 倍，又有 $Z_d(\lambda)\le Z_{d-k}(\lambda)^m$，得
$$
\mu(Z_I\in U)\ge(2^{-m}-o_k(1))e^{-kpLn}=\exp(-O(n/d^2)).
$$
这补齐了线段内点球的双向指数阶，依然只需 (P)。

### 临界参数列能有任意概率极限

只要求 $d\lambda\to c_\theta$ 时，$\mu(\mathsf{Bal}_\theta)$ 的可能极限恰为 $[0,1]$。这是一条关于可变参数列的结论，不能由它判断精确序列 $\lambda=c_\theta/d$ 的极限。

先固定充分大的 $j$，取 $\lambda_\pm=(c_\theta\pm1/j)/d$。第 2 节给出对全部充分大的 $d$，低端平衡概率大于 $1-1/j$，高端平衡概率小于 $1/j$。取严格递增的整数 $d_j$ 使这两条在所有 $d\ge d_j$ 成立。在维数区间 $d_j\le d<d_{j+1}$ 选对应低端或高端，即分别得到极限 $1$ 或 $0$。

对任意指定的 $v\in(0,1)$，固定 $d$ 考虑 $\lambda\mapsto\mu_\lambda(\mathsf{Bal}_\theta)$。它在区间 $[\lambda_-,\lambda_+]$ 上分段连续，只有在 $m=\theta pn$ 为整数时出现跳跃。由严格大于的定义，跳跃量等于当时较小计数恰为 $m$ 的概率。该量至多为两个单侧计数恰为 $m$ 的概率之和。

给定另一侧配置，任一侧计数均服从 $\operatorname{Bin}(N,p)$，其中 $N$ 为该侧可用点数。令 $Y$ 服从这个二项分布。若 $Np<m/2$，则
$$
\Pr(Y=m)\le 2^{-m}\mathbb E2^Y\le\exp(-(\log2-1/2)m).
$$
若 $Np\ge m/2$，对所有充分大的 $d$ 有 $p\le1/2$，由傅里叶反演
$$
\begin{aligned}
\Pr(Y=m)&\le\frac1{2\pi}\int_{-\pi}^\pi
         |1-p+pe^{it}|^N\,dt\\
&\le\frac1{2\pi}\int_{-\pi}^\pi
    \exp(-2Np(1-p)t^2/\pi^2)\,dt=O(m^{-1/2}).
\end{aligned}
$$
最后一行用 $|\sin(t/2)|\ge|t|/\pi$。因 $m\asymp n/d$ 且误差对 $N$ 一致，每次跳跃至多 $O(\sqrt{d/n})$。所以在两个端点概率跨过 $v$ 时，总能在区间内选某个 $\lambda$ 使概率与 $v$ 的差为 $O(\sqrt{d/n})$。只需在有限个连续片段上考察首次越过，无须假设全局单调。按上述 $j$ 分段选择参数，就有 $d\lambda\to c_\theta$ 且概率趋于 $v$。这些序列都满足第 3 节的负对数小量结论。

## 6．局部动力学的分岔常数

相集中 (P) 对动力学给出与固定门槛平衡事件不同的常数。若 $c>e$，选定 $0<\gamma<u(c)-\ell(c)$。令 $S=\{|M(I)|\le\gamma pn/2\}$，则到两端点的 $\ell_\infty$ 距离至少为 $(u-\ell-\gamma)/4>0$。由 (P) 得 $\mu(S)\le e^{-\Omega(n/d^2)}$。对每步至多改动 $\gamma pn$ 位的任意平稳核，在 $S$ 外的两个相之间不能直接跳转。由 *Slow mixing of local chains on the discrete cube* 第 3 页的平稳流量论证，
$$
t_{\rm mix}(1/4)>1/[16\mu(S)].
$$
给定 $\varepsilon>0$，取 $\gamma<u(e+\varepsilon)-\ell(e+\varepsilon)$，由单调性和紧区间子列论证，再接上大 $d\lambda$ 的混合下界，得到所有 $\lambda\ge(e+\varepsilon)/d$ 上的统一 $\log t_{\rm mix}(1/4)=\Omega_\varepsilon(Lsn)$，特别适用于单点热浴链。

反向对单点热浴链，若 $0<\varepsilon<e$ 且 $\lambda\le(e-\varepsilon)/d$，因 $d\lambda_{\rm tree}(d)\to e$，有 $\lambda\le(1-\delta)\lambda_{\rm tree}(d)$，某个 $\delta>0$ 仅依赖 $\varepsilon$。此时 [Chen、Feng、Yin、Zhang 的推论 1.5](https://arxiv.org/pdf/2203.07771#page=4) 对任意最大度给出 $O_\delta(n\log n)$ 的混合时间。由此可区分相分岔与单点动力学的常数 $e$，以及特定平衡门槛的常数 $c_\theta>e$。这个对照不判定 $d\lambda\to e$ 的整个临界窗口。

对精确序列 $\lambda=e/d$，上述外部推论给出的常数为 $\exp(O(1/\delta))$。利用
$$
\log(d\lambda_{\rm tree}(d))
=(d-1)\log(1-1/d)-d\log(1-2/d)
=1+\frac{5}{2d}+O(d^{-2}),
$$
可取 $\delta=1/d$，得到单点链混合时间至多 $\exp(O(d))n\log n=n^{O(1)}$。这个多项式上界只用既有文献，独立于 (P) 和 (S)。

## 7．已有原始文献的适用范围

截至本次检索，未在查阅的原始论文中找到有限立方体上、所有固定 $d\lambda\to c\in(0,\infty)$ 的 (P) 或 (S)，也未找到针对 Hadas–Peled 的固定 $1/10$ 门槛给出上述 $c_{1/10}$ 和临界小量的结果。这只说明检索所及，不能证明优先权。

- [Hadas 与 Peled，第 33–34 页](https://arxiv.org/pdf/2603.27144#page=33) 定义了严格门槛并讨论有限立方体上预期的 $1/d$ 量级。[第 36 页猜想 14.5](https://arxiv.org/pdf/2603.27144#page=36) 要求某个足够大常数以上的双向量级。[第 5 页推论 1.3](https://arxiv.org/pdf/2603.27144#page=5) 的既有集中结论使用 $\lambda>C_1\log d/d$，无法直接覆盖固定 $d\lambda\to c$。
- [Jenssen、Malekshahian 与 Park，第 2 页定理 1.1](https://arxiv.org/pdf/2411.03393#page=2) 研究立方体上典型独立集的结构，所用活动度为 $C\log^2 d/\sqrt d\le\lambda\le\sqrt2-1$。这属于 $d\lambda\to\infty$ 范围。
- [Keevash，第 1 页定理 1.1 和推论 1.2](https://arxiv.org/pdf/2612.37337#page=1) 给出无限格点 $\mathbb Z^d$ 上 $2d\lambda_c^+(d)\to e$。[第 27–28 页](https://arxiv.org/pdf/2612.37337#page=27) 的变分分析有同类标量方程和对称稳定性计算。其主结论是无限体积 Gibbs 测度共存，不能直接代入此处的有限立方体计数估计。
- [Park，第 1 页定理 1.1](https://arxiv.org/pdf/2103.11198#page=1) 研究两侧计数完全相等的独立集总数。其“平衡”定义和本题的固定比例严格门槛不同。

综上，应用部分的主要依赖是 (P)，更强的低侧补事件上界还依赖 (S)。临界翻面、内点拼接和统一量词的推导不需要外部无限体积定理。
