# 计数上限内的双向倾斜与两侧尾概率

2026 年 12 月 30 日。本文独立核查英文稿 endpoint.tex 的式 (4) 能否对有界的正、负倾斜参数同时成立。下文是**以过渡层估计为前提的候选证明**，不证明该输入，也未经过外部同行评审。

**结论。** 在下列输入下，式 (4) 对任意预先固定的紧区间 $[-S,S]$ 一致成立，上限的选择可以依赖 $S$。据此可同时计算较小计数偏低和偏高的对数率。若 $B(h)<0$，平衡事件的负对数与 $a(1-q) B(h)^2 n/(4d^3)$ 渐近相等。若 $B(h)>0$，同样的公式适用于平衡失败。若 $B(h)=0$，两者的负对数均为 $o(n/d^3)$，本论证不判定精确二阶序列上的概率极限。

最关键的是允许排序并集偶尔超过上限。若一份记录的相对熵预算为 $\Gamma=nd^{-J}$，那么越界概率 $O(\Gamma/(pn))$ 已足够，因为越界部分的自由能上界为 $O(pn)$。这个概率界可由下一位预测误差及 Markov 不等式得到。只需记录两侧计数和逐轮投影，无需单独记录可用奇点数，也无需逐路径似然比估计。

## 1. 参数、输入与目标

在 $d$ 维离散立方体上取 $n=2^d$。记偶、奇两侧为 $E,O$，独立集指示向量为 $X$，两侧入选数为 $N_E,N_O$，$N=N_E$。未倾斜律 $\mu$ 对每个独立集赋予与 $\lambda^{|X|}$ 成正比的概率。固定 $0<\theta<1/(2\mathrm e)$，令

$$
 c=c_\theta,\quad
 \ell=2\theta,\quad u=e^{-c\ell},\quad \ell=e^{-cu}<u,\quad
 a=c\ell,\quad b=cu,\quad q=ab<1 .
$$

此处 $c$ 是 $ce^{-2\theta c}=\log(1/(2\theta))$ 在 $(\mathrm e,1/(2\theta))$ 内的唯一根。设 $d\lambda=c+h/d+o(1/d)$，$h$ 为固定实数，仍用 $p=\lambda/(1+\lambda)$。给定 $S>0$，对 $|s|\le S$ 置

$$
 \lambda_E=\lambda e^{-s/d},\qquad \lambda_O=\lambda,\qquad
 p_U=\frac{\lambda_U}{1+\lambda_U},\qquad L_U=\log(1+\lambda_U)
 \quad(U=E,O).
$$

记 $\mu_s$ 为倾斜后未加上限的律。选固定 $0<\delta<(u-\ell)/2$，置

$$
 K=\lfloor(\ell/2+\delta)pn\rfloor,\quad
 \mathcal A=\{N\le K\},\quad
 \pi_s=\mu_s(\cdot\mid\mathcal A).
$$

上限与 $p$ 均不随 $s$ 改变。允许 $s<0$ 后，单点条件入选概率的共同上界应取 $p_{\max}=\max(p_E,p_O)=p(1+O_S(1/d))$。

**外部输入。** 对上述 $S$ 和适当的固定 $\delta$，假定对每个固定 $\varepsilon>0$ 有

$$
 \sup_{|s|\le S}\pi_s\big(|N/(pn)-\ell/2|>\varepsilon\big)
 \le \exp(-\Omega_{\varepsilon,S,\delta}(n/d^2)).
 \tag{T1}
$$

这也给出 $\pi_s(K-d\le N\le K)\le\exp(-\Omega(n/d^2))$，因为 $d/(pn)\to0$。文末从 $\pi_0$ 回到 $\mu$ 还使用 finite-activity.tex 定理 1 的未倾斜两端点集中。下面不要求 $\mu_s(\mathcal A)$ 对负 $s$ 有常数下界。事实上在本地估计中，只用到 (T1) 对固定正偏差的上尾，且比任意固定负幂衰减得更快已能处理记录的筛选。

沿用英文稿的记号

$$
 H=\frac{b\{b-a^2+3a(b-1)\}}{2(1-q)}+\frac q2+c-a,
 \qquad B=B(h)=H-\frac{u(1-a)}{1-q}h.
$$

目标是证明

$$
 \frac{\mathbb E_{\pi_s}N}{\theta pn}
 =1+\frac{B-s/(1-q)+o(1)}d,\qquad |s|\le S .
 \tag{T2}
$$

## 2. 截断乘积律的精确代价

给定偶侧 $X_E$，奇侧在可用点上仍是参数 $p_O$ 的独立乘积。给定奇侧 $X_O$，令 $M_E=M_E(X_O)$ 为可用偶点数。偶侧在这些点上是参数 $p_E$ 的独立乘积再条件于总数不超过 $K$。记

$$
 m=p_E M_E,\qquad
 \beta(X_O)=\Pr(\operatorname{Bin}(M_E,p_E)\le K),\qquad
 \mathcal B=\{m\ge(\ell/2+3\delta/4)pn\}.
$$

先证 $\pi_s(\mathcal B)\le \exp(-\Omega(n/d^2))$。固定 $p_E,K$，截断后的二项分布随试验次数 $M$ 随机递增。确实，在共同支撑上，两相邻分布的质量之比为

$$
 C_M(1-p_E)\frac{M+1}{M+1-k},
$$

随计数 $k$ 递增，多出的支撑点也只能在右端。故对任一左尾，试验次数增大只会降低其概率。

在 $\mathcal B$ 上取基准次数
$M_0=\lfloor(\ell/2+2\delta/3)pn/p_E\rfloor\le M_E$。基准二项均值与 $K$ 以及 $(\ell/2+\delta/2)pn$ 各相距至少常数倍的 $pn$。二项 Chernoff 界给出

$$
 \pi_s\big(N\le(\ell/2+\delta/2)pn\mid X_O\big)
 \le \frac{\exp(-\Omega(pn))}{1-\exp(-\Omega(pn))}
 \quad\text{在 }\mathcal B\text{ 上}.
$$

因此 $\pi_s(\mathcal B)(1-o(1))\le\pi_s(N>(\ell/2+\delta/2)pn)$，结论由 (T1) 得到。在 $\mathcal B^c$ 上，未截断均值比上限低至少 $\delta pn/4-1$，故 $1-\beta\le\exp(-\Omega(pn))$。无论在哪个事件上，取全部为空的构型都有 $\beta\ge(1-p_E)^{M_E}$。合并得到

$$
 0\le-\log\beta\le
 \begin{cases}
  \exp(-\Omega(pn)),&\mathcal B^c,\\
  O(pn),&\mathcal B .
 \end{cases}
 \qquad
 \mathbb E_{\pi_s}[-\log\beta]\le\exp(-\Omega(n/d^2)).
 \tag{T3}
$$

这个估计只针对给定奇侧后的平均费用。它不把任意给定奇侧配置下的截断律当作乘积律。

## 3. 先在截断律下记录局部场

令 $P$ 为立方体邻接矩阵除以 $d$，$N(v)$ 为邻域。记

$$
 A_v=\mathbf1_{\{N(v)\cap X=\varnothing\}},\quad
 h_v=(PA)_v,\quad
 h^*_v=\frac1d\sum_{w\sim v}
 \mathbf1_{\{(N(w)\setminus\{v\})\cap X=\varnothing\}},\quad f(t)=e^{-ct}.
$$

这里 $h_v=(1-X_v)h_v^*$。对每个固定的 $\eta>0$，有

$$
 \sup_{|s|\le S,v}\pi_s\big(|h_v^*-(Pf(h^*))_v|>\eta\big)
 \le \exp(-\Omega_\eta(d)).
 \tag{T4}
$$

给定 $v$ 所在侧 $U$ 的对侧 $W$，先在 $U$ 的未截断条件乘积下计算。单项的条件均值为 $\exp(-dL_U h_w+L_U A_v)$，与 $f(h_w^*)$ 的绝对差至多为 $X_w+o(1)$，因为 $dL_U\to c$ 且 $X_w=0$ 时 $h_w=h_w^*$。上述量在给定 $X_W$ 后都已确定。和中任一输入至多进入两项。对各项减去乘积均值得 $Y_w$，逐输入使用 Cauchy–Schwarz 不等式，

$$
 \mathbb E\exp(t\sum_{w\sim v}Y_w)
 \le\prod_{w\sim v}(\mathbb E e^{2tY_w})^{1/2}
 \le e^{dt^2/4}.
$$

第二步用中心化二元变量的对数矩母函数至多为 $t^2/8$。由此乘积下固定偏差概率至多为 $\exp(-\Omega_\eta(d))$。若 $U=E$，在 $\mathcal B^c$ 上按截断条件转回 $\pi_s$ 时只需除以 $\beta\ge1/2$，另付 $\pi_s(\mathcal B)$。若 $U=O$ 无需转换。再由逐位条件入选概率至多为 $p_{\max}$，邻点占据数被 $\operatorname{Bin}(d,p_{\max})$ 随机支配，其占比超过固定正数的概率指数小。这就证明 (T4)。

### 构造记录并筛选

给定所需多项式尾界的指数 $M>0$，取整数 $J>2M+12$，记

$$
 \Gamma=nd^{-J},\qquad m_0=2J+5,\qquad
 \rho=\sqrt{2(J+8)\log d/d}.
$$

令 $Q$ 为 $P$ 的绝对特征值大于 $\rho$ 的谱投影。由超立方体的字符特征值 $1-2|D|/d$ 及二项尾界，$\operatorname{rank}Q\le2nd^{-(J+8)}$，且 $\|P(1-Q)\|_{\mathrm{op}}\le\rho$。以下用未归一化的欧氏范数。

取足够小的固定终端容差 $\zeta>0$，置 $\zeta_j=\zeta(c+3)^{j-m_0}$，$v_0=0$。对 $0\le j<m_0$ 令

$$
 T_j=\{x:|h^*_x-(v_j)_x|>\zeta_j\},\qquad
 Y_j=(f(h^*)-f(v_j))\mathbf1_{T_j}.
$$

只记录 $QY_j$ 在 $\operatorname{im}Q$ 的一组固定标准正交基下的系数，向下取整到网格 $d^{-(J+4)}$。以 $b_j$ 记重建向量，令 $v_{j+1}=\operatorname{clip}_{[0,1]}(Pf(v_j)+Pb_j)$。记录还包括 $(N_E,N_O)$。系数绝对值至多 $\sqrt n$，记录总数的对数至多为 $O_J(d+d\operatorname{rank}Q)=o(nd^{-J-1})$。

在截入区间前，误差由 (T4) 的残差、$T_j^c$ 贡献的至多 $c\zeta_j$ 的坐标误差、$P(1-Q)Y_j$ 及舍入误差 $P(QY_j-b_j)$ 组成。后两项的平方范数分别至多为 $\rho^2|T_j|$ 和 $nd^{-2J-8}$。截入区间不增大误差。其余三项各用阈值 $\zeta_j$，按 (T4) 得

$$
 \mathbb E_{\pi_s}|T_{j+1}|
 \le C_j\rho^2\mathbb E_{\pi_s}|T_j|+O_j(nd^{-2J-8})+ne^{-\Omega_j(d)} .
$$

从 $|T_0|\le n$ 迭代给出 $\mathbb E_{\pi_s}|T_{m_0}|=o(nd^{-2J-3})$。

令 $\nu$ 为 $\pi_s$ 给定一份正概率记录的条件律，$D=\mathrm D(\nu\Vert\pi_s)$。取小的固定 $\varepsilon_0>0$，保留满足

$$
 D\le\Gamma,\quad
 \mathbb E_\nu|T_{m_0}|\le\Gamma,\quad
 \mathbb E_\nu[-\log\beta]\le\Gamma,\quad
 N/(pn)\le\ell/2+\varepsilon_0
 \tag{T5}
$$

的记录。第一项费用超过阈值的总概率受记录总数乘 $e^{-\Gamma}$ 控制。第二、三项分别由上面的期望及 (T3) 再用 Markov 界，最后一项用 (T1)。舍去的总质量为 $O(d^{-J})$。第三个条件直接控制记录内的截断代价。记录所含的 $N_E$ 保证最后一项是确定条件。

## 4. 记录内的两侧方程和偶侧下一位估计

下文固定满足 (T5) 的记录。记 $P_U^{X_W}$ 为给定对侧、在可用点上以 $p_U$ 选点的**未截断**乘积律。令

$$
 D_U^{\mathrm{prod}}=\mathbb E_\nu
 \mathrm D\big(\nu(X_U\mid X_W)\Vert P_U^{X_W}\big).
$$

注意 $D$ 的参考分布是截断律 $\pi_s$，而 $D_U^{\mathrm{prod}}$ 中的参考分布是条件乘积。由相对熵链式法则和 $\nu$ 的支撑在 $\mathcal A$ 内，

$$
 D_O^{\mathrm{prod}}\le D,\qquad
 D_E^{\mathrm{prod}}
 =\mathbb E_\nu\mathrm D\big(\nu(X_E\mid X_O)\Vert \pi_s(X_E\mid X_O)\big)
   +\mathbb E_\nu[-\log\beta]
 \le 2\Gamma.
 \tag{T6}
$$

这个分解是双向倾斜所需的改动。以下条件比较均使用 (T6)。

### 4.1 两侧局部方程

记 $a_v=\mathbb E_\nu A_v$，$r_v=\nu(X_v=1)$，对 $v\in U$ 令 $m_v=\mathbb E_\nu(A_v\mid X_U)$，$W$ 指另一侧。用 $J_2$ 表示二元相对熵。两侧合并后有

$$
 \sum_v\mathbb E_\nu|m_v-e^{-dL_W h_v}|^2\le \tfrac32 d\Gamma,\qquad
 \sum_v a_v J_2(r_v/a_v,p_U)\le 3\Gamma .
 \tag{T7}
$$

第一式在给定 $X_U$ 后对每个邻域的边际相对熵按相同次序展开。把各位的前史扩至 $W$ 的完整前史，乘积参考概率不变，凸性使平均代价只增不减。每位至多在 $d$ 项出现，故两侧总和至多为 $d(D_E^{\mathrm{prod}}+D_O^{\mathrm{prod}})$。再投影到全空指标，利用其乘积概率为 $e^{-dL_W h_v}$ 和 $J_2(x,y)\ge2(x-y)^2$ 即得。第二式给定 $W$ 后对各可用点用凸性，再平均 $W$。若 $a_v=0$，则 $r_v=0$，该项取零。

对每个固定 $\eta>0$，只要 $\zeta$ 选得充分小，便有

$$
 \begin{aligned}
 \sum_v\nu(|h_v^*-(Pa)_v|>\eta)&=O_\eta(\Gamma),\\
 |\{v:|a_v-f((Pa)_v)|>\eta\}|&=O_\eta(d\Gamma).
 \end{aligned}
 \tag{T8}
$$

由 (T7)，$r_v$ 超过任一固定正数的点只有 $O_\eta(\Gamma)$ 个，因 $a_v J_2(r_v/a_v,p_U)\ge2(r_v-p_U a_v)^2$。又
$|\mathbb E_\nu h_v^*-(Pa)_v|\le r_v$，
$|\mathbb E_\nu h_v^*-(v_{m_0})_v|\le\zeta+\nu(v\in T_{m_0})$。与 (T5) 合用给出第一行。第二行用第一行、(T7) 的均方界、$dL_W\to c$、$f$ 的 Lipschitz 界和 $\nu(h_v\ne h_v^*)\le r_v$，再对各项使用固定容差的 Markov 界。

另有

$$
 \sum_v|r_v/p_U-a_v|
   =O\big(\sqrt{n\Gamma/p}+\Gamma/p\big)=o(n).
 \tag{T9}
$$

确实，写 $t_v=r_v/p_U$，则 (T7) 第二式的单项至少为 $p_U(t_v-a_v)^2/(2\max(t_v,a_v))$。分母为零时按零处理。利用 $\sum_v\max(t_v,a_v)\le n+\sum_v|t_v-a_v|$，Cauchy 不等式给出 (T9)。

### 4.2 只在偶侧预测下一位

任取固定次序，仅揭示 $E$ 的各位。令 $\mathcal H_x$ 为 $x$ 的同侧前史，并写
$s_x=\nu(X_x=1\mid\mathcal H_x)$，
$b_x=\mathbb E_\nu(A_x\mid\mathcal H_x)$。
对任意固定 $\eta>0$，一致于次序，有

$$
 \sum_{x\in E}\mathbb E_\nu
    (1+s_x/p_E)\mathbf1_{\{|s_x/p_E-a_x|>\eta\}}
 \le C_\eta d\Gamma.
 \tag{T10}
$$

先给定 $O$ 再展开 $D_E^{\mathrm{prod}}$，用联合凸性平均 $O$，得
$\sum_{x\in E}\mathbb E_\nu J_2(s_x,p_E b_x)\le2\Gamma$。
令 $t=s_x/p_E$。若 $|t-b_x|>\alpha$，则

$$
 J_2(s_x,p_E b_x)\ge
 \frac{p_E(t-b_x)^2}{2\max(t,b_x)}
 \ge\frac{p_E(1+t)\alpha^2}{2(1+\alpha)(2+\alpha)}.
$$

这部分历史的总权重为 $O_\alpha(d\Gamma)$。在其余历史上，$s_x\le p_E(1+\alpha)$ 且 $1+t\le2+\alpha$。取 $K_0$ 为 $dL_O$ 的固定上界，对小常数 $\gamma>0$，

$$
 \begin{aligned}
 |b_x-e^{-dL_O(Pa)_x}|
 &\le \mathbb E_\nu(|m_x-e^{-dL_O h_x}|\mid\mathcal H_x)
      +s_x+K_0\gamma\\
 &\quad+\nu(|h_x^*-(Pa)_x|>\gamma\mid\mathcal H_x).
 \end{aligned}
$$

这里 $s_x$ 是把中心强制为空时的条件误差上界。由 (T7) 的条件 Jensen 界和 (T8)，首、末两项超过固定容差的概率和为 $O_\eta(d\Gamma)$。同时 $e^{-dL_O(Pa)_x}$ 与 $a_x$ 相差超过固定容差的点数也为 $O_\eta(d\Gamma)$。选择 $\alpha,\gamma$ 和各项容差充分小，得到 (T10)。保留 $s_x$ 的条件形式很重要，直接将所有中心占据概率求和会产生 $\Theta(pn)$ 的损失。

## 5. 排序前先取得粗略的全侧下界

这里需要消除对排序结论的循环依赖。令 $w$ 为 $f$ 的唯一不动点，$\ell<w<u$。置

$$
 e_0=\frac1{100}\min\{\delta,w-\ell\},\qquad
 \varepsilon_0=e_0\quad\text{用于 (T5)}.
$$

仅依靠 (T8) 的第二行，对任一指定的固定 $\eta_0>0$，

$$
 a_v\in[\ell-\eta_0,u+\eta_0]\quad
 \text{在至多 }O_{\eta_0}(d\Gamma)\text{ 个点以外}.
 \tag{T11}
$$

证明如下。从 $[0,1]$ 出发反复取 $f$ 的像，得到嵌套区间，交集为 $[\ell,u]$。先取固定步数使区间两端足够接近这两个端点。若上一步的例外点集为 $J_0$，有超过 $\eta'$ 比例邻点落入 $J_0$ 的点至多 $|J_0|/\eta'$ 个。在其余点上，邻居平均距上一步区间至多为上一步误差加 $\eta'$。用 $f$ 的 Lipschitz 界及 (T8)，每一步误差至多为 $c$ 倍此量再加方程容差。先定步数再把 $\eta'$ 和方程容差选小，例外总量仍为 $O_{\eta_0}(d\Gamma)$。

对偶侧使用 (T9)、(T5) 的计数限制及 $p_E/p\to1$，得

$$
 \sum_{x\in E}a_x
 =\frac{N}{p_E}+o(n)\le(\ell/2+e_0)n+o(n).
$$

取 $\eta_0=e_0$，由 (T11) 得
$\sum_{x\in E}(\ell-a_x)_+\le e_0 n/2+O_{e_0}(d\Gamma)$。
所以对充分大的 $d$，

$$
 \sum_{x\in E}|a_x-\ell|\le3e_0 n .
 \tag{T12}
$$

这里只要误差为足够小的固定比例。之后使用 (T12) 控制排序并集，不能先假定两步游走已给出单一标签。

## 6. 截断下的排序及越界费用

令 $\sigma$ 为任一保持奇偶两侧的立方体自同构。把 $\nu$ 与 $\sigma^{-1}\nu$ 的偶侧边际按相同次序用逐位共同独立均匀数 $U_x$ 耦合，输入集记为 $I_1,I_2$。令 $I_-=I_1\cap I_2$、$I_+=I_1\cup I_2$。两份历史各自生成真实的下一位阈值。$\sigma$ 保持 $\pi_s$ 和上限，第二份输入下点 $x$ 对应原律的 $\sigma x$，所用次序只是重排，故 (T10) 对两份输入都适用。

### 6.1 并集越界的概率

选 $0<\alpha\le e_0$。把两阈值分别投影到 $[0,1]$ 与
$p_E[a_x-\alpha,a_x+\alpha]$、
$p_E[a_{\sigma x}-\alpha,a_{\sigma x}+\alpha]$
的交内。用同一个 $U_x$ 生成辅助位。**阈值始终由真实历史给出，辅助位不写回历史。** 记两份辅助集为 $\widehat I_1,\widehat I_2$。对第一份，给定历史后改位概率至多为
$p_E(1+s_x/p_E)\mathbf1_{\{|s_x/p_E-a_x|>\alpha\}}$。
故由 (T10)，

$$
 \mathbb E W_0=O_\alpha(\Gamma),\qquad
 W_0=|I_1\triangle\widehat I_1|+|I_2\triangle\widehat I_2|.
 \tag{T13}
$$

辅助并集的大小逐样本不超过

$$
 V=\sum_{x\in E}\mathbf1_{\{U_x\le p_E(\max(a_x,a_{\sigma x})+\alpha)\}} .
$$

这些阈值都是确定数，因此 $V$ 是独立二元变量之和。由 (T12)，

$$
 \begin{aligned}
 \mathbb EV
 &\le p_E\left(\ell n/2+
       \sum_{x\in E}|a_x-\ell|+\sum_{x\in E}|a_{\sigma x}-\ell|
       +\alpha n/2\right)\\
 &\le p_E n(\ell/2+6e_0+\alpha/2)
 \le (\ell/2+\delta/4)pn
 \end{aligned}
$$

对充分大的 $d$ 成立。由于 $|I_+|\le V+W_0$，Chernoff 和 Markov 界给出

$$
 \begin{aligned}
 r_{\mathrm{out}}:=\Pr(|I_+|>K)
 &\le\Pr(V>K-\delta pn/4)+\Pr(W_0>\delta pn/4)\\
 &\le e^{-\Omega_\delta(pn)}+O_\alpha\big(\Gamma/(pn)\big)
 =O_\alpha(d^{1-J}).
 \end{aligned}
 \tag{T14}
$$

这里第一项的独立性来自确定上界，未对辅助位本身作独立假设。也未把期望改位数直接当作稀有事件的概率。

### 6.2 相对熵与自由能比较

记 $Z_s$ 与 $Z_s^{\mathcal A}$ 为倾斜后未截断和截断的配分函数。对任意偶侧随机集 $Y$，记 $A_O(Y)$ 为给定 $Y$ 后可用奇点的数目，写

$$
 \Phi(Y)=\mathsf H(Y)+(\log\lambda_E)\mathbb E|Y|
                    +L_O\mathbb E A_O(Y).
$$

这是在奇侧做最优乘积补全后的自由能。奇侧补全不改变偶侧上限。由输入相对熵 $D$ 及对称性，
$\Phi(I_i)\ge\log Z_s^{\mathcal A}-D$。
交集一定在上限内，故 $\Phi(I_-)\le\log Z_s^{\mathcal A}$。并集按越界事件分解熵，内、外两部分分别使用截断和未截断自由能上界，得

$$
 \begin{aligned}
 \Phi(I_+)&\le H_2(r_{\mathrm{out}})
 +(1-r_{\mathrm{out}})\log Z_s^{\mathcal A}
 +r_{\mathrm{out}}\log Z_s\\
 &\le\log Z_s^{\mathcal A}+O_\alpha(\Gamma).
 \end{aligned}
 \tag{T15}
$$

最后一步用
$0\le\log Z_s^{\mathcal A}\le\log Z_s\le(n/2)(L_E+L_O)=O(pn)$、
$H_2(r_{\mathrm{out}})\le\log 2$、
$\Gamma=nd^{-J}\to\infty$
及 (T14)。

对 $y\in O$，令 $G_y$ 为两输入都命中 $N(y)$ 但其交集没有命中该邻域的概率。给定两份输入的前史，交、并的下一位概率分别是两输入概率的较小者与较大者。只给定各自输出前史时，条件熵只会增加。逐位求和得到
$\mathsf H(I_-)+\mathsf H(I_+)\ge\mathsf H(I_1)+\mathsf H(I_2)$。
占据总数守恒，两个可用指标之和在 $y$ 处的期望增加恰为 $G_y$。故

$$
 L_O\sum_{y\in O}G_y
 \le\Phi(I_-)+\Phi(I_+)-\Phi(I_1)-\Phi(I_2)
 \le 2D+O_\alpha(\Gamma)
 =O_\alpha(\Gamma).
 \tag{T16}
$$

这就是截断律下英文稿式 (10) 的替代，右侧不再要求恰为 $2D$。证明只排序了偶侧。

## 7. 从偶侧两步路径推出两侧的场

### 7.1 两步路径比较

给定固定 $\eta>0$，将第 6 节中的 $\alpha$ 取到 $\min(e_0,\eta/4)$ 以下。在 $y\in O$ 的邻域中用 $n_y^\pm$ 记满足 $\pm(a_x-a_{\sigma x})>\eta$ 的点数。真实输入的 $\sum_yG_y$ 由 (T16) 至多为 $O_\eta(d\Gamma)$。每个改动位最多影响 $d$ 个邻域，故由 (T13)，辅助输入的对应和也为 $O_\eta(d\Gamma)$。

对任一有序的正负邻点对，让这两个均匀数分别落在截取后阈值区间之间的确定间隙中，其余邻点的均匀数全大于 $p_E(1+\alpha)$。这确保两辅助集各恰选中该邻域的一个不同点。这些事件对固定 $y$ 的不同有序点对互斥，每个概率至少为
$(p_E\eta/2)^2(1-p_E(1+\alpha))^{d-2}\ge c_\eta/d^2$。
故一致于 $\sigma$，

$$
 \sum_{y\in O}n_y^+n_y^-\le C_\eta d^3\Gamma = C_\eta nd^{3-J}.
 \tag{T17}
$$

取均匀的保持奇偶性的平移与坐标置换的复合。该群在 $x,z\in E$、$x\ne z$、$x\sim y\sim z$ 的有序路径上传递。全体此类路径共 $T=nd(d-1)/2$ 条。对两个间距超过 $\eta$ 的高、低区间，设 $F$ 条路径满足 $a_x$ 在高区间而 $a_z$ 在低区间。反向亦有 $F$ 条，均匀 $\sigma$ 平均将 $F^2/T$ 条从前一类送入后一类。这些都被计入 (T17)，所以
$(F/T)^2=O_\eta(d^{1-J})$。
把 $[0,1]$ 分成宽度小于 $\eta/3$ 的有限个区间，按高低区间求和。由此对均匀起点 $x\in E$ 的两步简单随机游走 $x,y,z$，允许折返时仍有

$$
 \Pr(|a_x-a_z|>2\eta)=O_\eta(d^{-\gamma}),\qquad
 \gamma=(J-1)/2 .
 \tag{T18}
$$

### 7.2 偶侧挑出低标签

令 $\mathcal L=\{\ell,w,u\}$，三者正是 $f\circ f$ 的不动点。取小于最小间距十分之一的固定标签半径 $\varepsilon_1$。对固定小量 $\eta,\tau>0$，由 (T8)、(T18)、正则性及 Markov 界，除 $O_{\eta,\tau}(nd^{-\gamma})$ 个偶点外，

- 本点满足 $|a_x-f((Pa)_x)|\le\tau$。
- 邻点中违反同一方程误差界的比例至多为 $\tau$。
- 给定起点 $x$，两步后 $|a_z-a_x|>2\eta$ 的概率至多为 $\tau$。

在这些点上逐步得到

$$
 \begin{aligned}
 \mathbb E_{y\mid x}|(Pa)_y-a_x|&\le2\eta+\tau,\\
 |(Pa)_x-f(a_x)|&\le2\tau+c(2\eta+\tau),\\
 |a_x-f(f(a_x))|&\le\tau+c(2\tau+c(2\eta+\tau)).
 \end{aligned}
$$

对指定的 $\varepsilon_1$，由紧性可使右端足够小，从而 $a_x$ 距 $\mathcal L$ 至多 $\varepsilon_1$。按最近值给每个偶点赋标签。使 $2\eta$ 小于最小标签间距减去 $2\varepsilon_1$，用 (T18)，两步后变标签的概率为 $O(d^{-\gamma})$。链 $P^2$ 在偶侧的谱隙为 $1-(1-2/d)^2$，故各标签示性函数的方差至多为 $O(d^{1-\gamma})$。最常见的标签质量至少 $1/3$，从而实际占 $1-O(d^{1-\gamma})$。

若该标签为 $w$ 或 $u$，则 $\sum_E|a_x-\ell|\ge(w-\ell-\varepsilon_1)(n/2-o(n))$，与 (T12) 矛盾。因此有

$$
 |\{x\in E:|a_x-\ell|>\varepsilon_1\}|=O(nd^{1-\gamma}).
 \tag{T19}
$$

这里只用了偶侧两步链，不需要奇侧的排序或新的自由能变分论证。

### 7.3 从偶侧传到奇侧，再回到场

由正则性，除了 $O_\tau(nd^{1-\gamma})$ 个奇点外，邻居中违反 (T19) 所述容差的比例至多为 $\tau$。因此 $(Pa)_y$ 距 $\ell$ 至多为 $\varepsilon_1+\tau$。再由 (T8) 第二行，除同阶数量的奇点外，$a_y$ 距 $u=f(\ell)$ 至多为 $\tau+c(\varepsilon_1+\tau)$。按相同的正则性计数传回偶点，得到 $(Pa)_x$ 距 $u$ 至多为 $2\tau+c(\varepsilon_1+\tau)$，仍只舍去 $O_\tau(nd^{1-\gamma})$ 个点。

给定最终场容差 $\varepsilon>0$，把上面的常数选得足够小。由 (T8) 第一行，对每份保留的记录都有

$$
 \sum_{v\in E}\nu(|h_v^*-u|>\varepsilon)+
 \sum_{v\in O}\nu(|h_v^*-\ell|>\varepsilon)
 =O_\varepsilon(nd^{1-\gamma}).
$$

对所有记录按质量平均，舍去的记录贡献至多 $O(nd^{-J})$。$\pi_s$ 在每一侧的保奇偶自同构下不变，故侧内平均等于任一固定点的尾概率。由于 $1-\gamma<-M$，对充分大的 $d$ 得

$$
 \sup_{|s|\le S}\pi_s(|h_v^*-z_v|>\varepsilon)
 \le d^{-M},\qquad
 z_v=\begin{cases}u,&v\in E,\\ \ell,&v\in O.\end{cases}
 \tag{T20}
$$

各项容差只需有限次选择。先定 $S,\delta,\varepsilon,M,J$ 和 $e_0$，再按所需精度定标签半径、游走容差、排序截取半径和预测容差，连同 (T11) 所需的有限步容差一起，最后选定第 3 节的 $\zeta$。常数可以依赖这些量，不依赖记录、$\sigma$、揭示次序或 $s$。界 (T20) 对逐个固定点成立，无需一次采样使全立方体都满足场界。

## 8. 双向倾斜下的删点展开

为说明局部结论与英文稿后半段的衔接，下面逐项核对符号及误差。此处 $D$ 改表示删点集，$F_D$ 表示其中各点全空。对 $v\notin D$ 写

$$
 x(v,D)=\frac{\pi_s(X_v=1,F_D)}
                  {\lambda_v\pi_s(X_v=0,F_D)} .
$$

把 $N(v)\setminus D$ 按翻转坐标递增排成 $w_1,\ldots,w_k$，令 $D_i=D\cup\{v,w_1,\ldots,w_{i-1}\}$。可逆插入并逐个要求邻居为空，给出

$$
 x(v,D)=\prod_{i=1}^k(1+\lambda_{w_i}x(w_i,D_i))^{-1}
 -\mathbf1_{\{v\in E\}}\pi_s(N=K,A_v=1\mid F_{D\cup\{v\}}).
 \tag{T21}
$$

从偶点出发，取 $T=\lceil C_0\log d\rceil$。深度 $j$ 时 $|D|\le dj$，缺失邻点数 $m_v=d-k\le3j$，因为每个祖先至多删去本身和两个共同邻居。所需空置条件的概率至少为

$$
 (1-p_{\max})^{dT+1}\ge d^{-C_1}
$$

对某固定 $C_1$ 成立。用 (T1) 可知 (T21) 的修正项在所有路径上一致为 $\exp(-\Omega(n/d^2))$ 或更小。

给定 $F_{D\cup\{v\}}$ 及块 $N(v)\setminus D$ 外的全部占据，块内可用点数是 $dh_v^*+O(T)$。若块在偶侧且块外偶点占据数大于 $K-d$，截断可能起作用。这类历史的总概率在空置条件下仍指数小。其余情况下块内可用点独立入选，概率为 $p_W$，$W$ 是 $v$ 的对侧。于是邻点全空概率由 $e^{-L_W(dh_v^*+O(T))}$ 的条件均值给出，误差指数小。选 $M>C_1+1$ 用 (T20)，先固定场容差令 $d\to\infty$，再令容差趋零，得到所有叶值统一等于 $f(z_v)+o(1)$。这是对不同确定路径的条件概率逐一给出的同一界，无需对路径数作并集估计。

令 $c_d=d\lambda$，$z_j^0$ 在偶层、奇层分别为按 $c_d$ 求出的两周期极值 $\ell_d,u_d$。由连续性，叶值可写为 $z_T^0+o(1)$。把叶值换成 $z_T^0$ 并去掉上限修正，得到确定树 $y_v$。在 $E,O$ 两侧用正半径 $R_E,R_O$ 加权，使
$b<R_O/R_E<1/a$。乘积映射绝对导数和至多为 $d\max_U\lambda_U$ 乘输出值，此处 $d\max_U\lambda_U=c+o(1)$。在小固定邻域内，单步加权收缩率可以统一取 $\xi<1$，因为两个极限因子是 $aR_O/R_E$ 与 $bR_E/R_O$。在参考输入处，缺少 $O(T)$ 个孩子和两侧活度相差 $O(1/d^2)$ 只给出 $O(T/d)$ 的偏差，所以邻域在递归下保持不变。选 $C_0>1/|\log\xi|$，根部差异为 $O(\xi^T)+\exp(-\Omega(n/d^2))=o(1/d)$，且 $y_v-z_j^0=O(T/d)$。选择顺序是先定 $\xi,C_0$，再定 $C_1$ 和场界指数 $M$。

置
$D_v=d(y_v/z_j^0-1)$，
$t_j=c_d z_{j+1}^0$，
$s_{j+1}=s$ 当孩子为偶点，否则为零。由
$\lambda_w y_w=(t_j/d)(1+(D_w-s_{j+1})/d+O(T^2/d^2))$
及 $\log z_j^0=-t_j$，乘积取对数后得

$$
 D_v=t_j(m_v+s_{j+1}+t_j/2)-\frac{t_j}{d}\sum_{w\text{ 是孩子}}D_w
      +O(T^2/d).
 \tag{T22}
$$

二阶余项只用 $|s|\le S$。设 $F_j=d^{-j}\sum_{v\in L_j}D_v$，$L_j$ 为第 $j$ 层节点，则孩子项成为 $-t_jF_{j+1}$。对任一固定层，$|L_j|/d^j\to1$，归一化的缺失数和在根、第一层及更深层分别趋于 $0,1,3/2$。互异坐标的路径必存在，深度至少二时只有父点和祖父点处较早删去的另一个共同邻居可能缺失。后者在末坐标小于倒数第二坐标时出现，交换末两步恰好配对。重复坐标的路径只占 $O(j^2/d)$，且 $m_v\le3j$。

从根展开层平均递归，因 $t_jt_{j+1}\to q<1$，各主项受可和的 $C(j+1)\xi_0^j$ 控制，$\sqrt q<\xi_0<1$，总余项 $O(T^2/d)=o(1)$。从第二层起偶、奇项分别解
$A=b(3/2+b/2)-bC$，
$C=a(3/2+s+a/2)-aA$。
首两层的修正给出

$$
 F_0=\frac{b(3/2+b/2)-q(3/2+s+a/2)}{1-q}-3b/2+q/2+o(1).
$$

根部 $x=\ell_d(1+F_0/d)+o(1/d)$，除以未倾斜的 $p$ 时，

$$
 \frac{\pi_s(X_v=1)}p
 =\frac{e^{-s/d}x(1+\lambda)}{1+\lambda_E x}
 =\ell_d\left(1+\frac{F_0-s+c-a+o(1)}d\right).
$$

代数化简得 $F_0-s+c-a=H-s/(1-q)+o(1)$。两周期方程求导得 $\ell'(c)/\ell=-u(1-a)/(1-q)$。以 $c_d=c+h/d+o(1/d)$ 展开 $\ell_d$，再乘 $n/2$，即得 (T2)。各步骤对 $[-S,S]$ 一致。

## 9. 两个方向的尾概率

记 $m_d=\theta pn$，
$Y=d(N/m_d-1)$，
$v_d=m_d/d^2\sim(a/2)n/d^3$。因 $v_dY=(N-m_d)/d$，上限固定，故

$$
 \psi_d(s)=v_d^{-1}\log\mathbb E_{\pi_0}e^{-s v_dY},
 \quad
 \frac{\mathrm d\pi_s}{\mathrm d\pi_0}=\exp[-v_d(sY+\psi_d(s))],
 \quad
 \psi'_d(s)=-\mathbb E_{\pi_s}Y .
$$

积分 (T2)，在 $[-S,S]$ 上一致得到

$$
 \psi_d(s)\to\psi(s)=-sB+\frac{s^2}{2(1-q)} .
 \tag{T23}
$$

任取固定 $|s|<S$，写 $y_s=B-s/(1-q)$。对任意 $\eta>0$，取 $0<t<\min\{S-|s|,2(1-q)\eta\}$。指数 Markov 界给出

$$
 \begin{aligned}
 v_d^{-1}\log\pi_s(Y\ge y_s+\eta)
 &\le \psi_d(s-t)-\psi_d(s)-t(y_s+\eta),\\
 v_d^{-1}\log\pi_s(Y\le y_s-\eta)
 &\le \psi_d(s+t)-\psi_d(s)+t(y_s-\eta).
 \end{aligned}
$$

两个右端均趋于 $-t\eta+t^2/(2(1-q))<0$，故 $Y$ 在 $\pi_s$ 下指数集中于 $y_s$。现给定固定 $r\in\mathbb R$，先取 $S>(1-q)|B-r|$，再据此选上限。则

$$
 \begin{aligned}
 \lim_{d\to\infty}\frac{-\log\pi_0(Y\le r)}{v_d}
 &=\frac{1-q}{2}(B-r)_+^2,\\
 \lim_{d\to\infty}\frac{-\log\pi_0(Y\ge r)}{v_d}
 &=\frac{1-q}{2}(r-B)_+^2 .
 \end{aligned}
 \tag{T24}
$$

两式也适用于严格不等号。证明分两步。

- **概率上界。** 对左尾用 $s\ge0$，对右尾用 $s\le0$，相应概率均至多为 $\exp(v_d(\psi_d(s)+sr))$。左、右两侧的最优参数分别为 $s_L=(1-q)(B-r)_+$ 和 $s_R=-(1-q)(r-B)_+$，均在可用区间内。
- **概率下界。** 对左尾取 $s>s_L$，对右尾取 $s<s_R$，且 $|s|<S$。于是 $y_s$ 严格落在相应事件内部。选 $0<\eta<|y_s-r|$，反向换测度给出

$$
 \pi_0(\text{相应尾事件})\ge
 \pi_s(|Y-y_s|\le\eta)\,
 \exp\big(v_d[\psi_d(s)+sy_s-|s|\eta]\big).
$$

前因子趋于一。由 $\psi(s)+s y_s=-s^2/(2(1-q))$，先令 $\eta\downarrow0$，再从相应方向令 $s\to s_L$ 或 $s_R$，即得 (T24)。右尾使用负倾斜时，最后的扣减项必须是 $-|s|\eta$。

## 10. 从一侧条件律回到未倾斜的较小计数

令 $Y_{\min}=d(\min(N_E,N_O)/m_d-1)$，
$\mathcal A_E=\{N_E\le K\}$，
$\mathcal A_O=\{N_O\le K\}$。
由于 $\ell/2<\ell/2+\delta<u/2$，未倾斜两端点集中给出

$$
 \mu(\mathcal A_E\cap\mathcal A_O)+
 \mu(\mathcal A_E^c\cap\mathcal A_O^c)\le\exp(-\Omega(n/d^2)).
$$

在恰有一侧落在上限内的构型中，该侧就是较小的一侧。对任一可测集 $C\subset\mathbb R$，用奇偶对称性，

$$
 \left|\mu(Y_{\min}\in C)-2\mu(\mathcal A_E)\pi_0(Y\in C)\right|
 \le\mu(\mathcal A_E\cap\mathcal A_O)+\mu(\mathcal A_E^c\cap\mathcal A_O^c).
$$

在两侧都落入上限的情形，较小值必等于其中一个计数，所以两个示性函数之和与最小值示性函数相差至多一。这解释了上式的常数。又 $2\mu(\mathcal A_E)=1+O(e^{-\Omega(n/d^2)})$，而 (T24) 的各尾事件概率至少为 $\exp(-O(n/d^3))$。因此这个加性误差不影响对数率，

$$
 \begin{aligned}
 \lim_{d\to\infty}\frac{d^3}{n}\big[-\log\mu(Y_{\min}\le r)\big]
 &=\frac{a(1-q)}4(B-r)_+^2,\\
 \lim_{d\to\infty}\frac{d^3}{n}\big[-\log\mu(Y_{\min}>r)\big]
 &=\frac{a(1-q)}4(r-B)_+^2 .
 \end{aligned}
 \tag{T25}
$$

取 $r=0$，左式对应平衡失败，右式对应严格平衡，得开头的结论。这里每个固定 $r$ 可选不同的辅助上限。最终对象 $Y_{\min}$ 及其未倾斜概率均与所选上限无关。

## 11. 证明依赖和范围

1. 过渡层估计只通过 (T1) 进入。对固定精度，实际用到的计数上尾阈值为 $\ell/2+\delta/2$ 和 $\ell/2+e_0$，另用 $K-d$ 附近的上尾。后者包含在前一上尾内。若只有这几个上尾比任意固定负幂更小，(T3) 最后一项改成同样的超多项式小量，(T4) 中的噪声尾可相应减弱，有限轮筛选、叶值和根部误差仍够用。本文主推导始终采用 (T1) 的指数界。
2. 未倾斜集中只在第 10 节用于恢复完整事件。不能把式 (T1) 换成未倾斜的常数精度集中再直接乘全局似然比。负倾斜可以在 $n/d^2$ 尺度改变权重。
3. 在 (T16) 里越界费用必须单列。直接对截断配分函数作无条件的并集最优性比较会遗漏越界构型。误差阶 $O(\Gamma)$ 足以贯穿后续 (T17)–(T20)。
4. $S$ 在选上限前固定。本文不证明同一个上限能处理任意大的负倾斜，也不把固定 $h,r,\theta$ 的结论外推到随维数任意变化的参数。
