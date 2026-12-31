# 平衡阈值的二阶偏移与失败概率核查

## 范围和结论

本记录核查两个衔接步骤。第一步在给定偶侧占据数上限的分布下建立删点递归，说明从固定精度的局部场尾界如何进入对数深度的树。第二步从条件均值的一阶展开推出精确的对数尾概率。**这两步均成立。** 本记录将有限活动度相集中、局部场尾界及递归系数的一阶展开列为输入，不将它们视作已由本记录独立证明的结论。

固定 $0<\theta<1/(2e)$，令 $c=c_\theta>e$，$n=2^d$，$c_d=d\lambda=c+h/d+o(d^{-1})$，$p=\lambda/(1+\lambda)$。定义
$$
\ell=2\theta=e^{-cu},\qquad u=e^{-c\ell}>\ell,\qquad
a=c\ell,\quad b=cu,\quad q=ab,\quad w=1-q.
$$
这里 $0<a<1<b$，$0<q<1$。例如取 $t=\frac12\log(u/\ell)$，则 $a=te^{-t}/\sinh t$、$b=te^t/\sinh t$、$q=(t/\sinh t)^2$。再写
$$
H=\frac{b\{b-a^2+3a(b-1)\}}{2w}+\frac q2+c-a,\quad
\kappa=\frac{u(1-a)}{w},\quad B=H-\kappa h,\quad h_*=\frac{H}{\kappa}.
$$
$H,\kappa,h_*$ 都严格为正。条件均值展开成立时，结论为
$$
\boxed{\displaystyle
\lim_{d\to\infty}\frac{d^3}{n}\big[-\log\mu(\mathsf{Bal}_\theta^{\,c})\big]
=\frac{aw}{4}\max(B,0)^2.}
$$
其中 $\mathsf{Bal}_\theta=\{\min(N_E,N_O)>\theta pn\}$，上标 $c$ 表示补事件。当 $B<0$，还有 $\mu(\mathsf{Bal}_\theta)\to0$。当 $B=0$，上述对数极限为零，未指定更精细的活动度序列时，平衡概率没有共同极限。

## 1．截断事件与空位条件

令 $N=N_E$，$\tau=(\ell+u)/4$，$K=\lfloor\tau pn\rfloor$，$\mathcal A=\{N\le K\}$。原始硬核分布记作 $\mu$。令 $\mu_s$ 将每个构型的权重乘 $e^{-sN/d}$ 后归一化，并记 $\pi_s=\mu_s(\,\cdot\mid\mathcal A)$。偶、奇侧活动度分别为 $\lambda_E=\lambda e^{-s/d}$、$\lambda_O=\lambda$。以下 $0\le s\le S$，其中 $S$ 为任意固定常数。**截断事件和归一化中的 $p$ 始终按未倾斜的 $\lambda$ 定义。**

未倾斜时，两个归一化计数集中在 $(\ell/2,u/2)$ 及其互换处。由于 $\tau-\ell/2=u/2-\tau=(u-\ell)/4>0$，而 $d/(pn)\to0$，有限活动度相集中与奇偶对称性给出某个 $\beta>0$，使
$$
\mu(\mathcal A)=\tfrac12+O(e^{-\beta n/d^2}),\qquad
\mu(K-d\le N\le K)\le e^{-\beta n/d^2}.
$$
倾斜因子在 $N$ 上递减，因此 $\mu_s(\mathcal A)\ge\mu(\mathcal A)$。在 $\mathcal A$ 内，事件 $\{K-d\le N\le K\}$ 是 $N$ 的上尾，故
$$
\pi_s(K-d\le N\le K)\le\pi_0(K-d\le N\le K)
\le \exp(-\Omega(n/d^2)).                                      \tag{A}
$$
这一步只需对实随机变量 $N$ 使用增减函数间的非正协方差。若直接在整个状态空间对中间区间作单调比较，理由将不充分。

对顶点集 $D$，写 $F_D=\{I\cap D=\varnothing\}$。给定除 $v$ 外的全部占据位，$\pi_s$ 下 $v$ 的占据概率为 $0$ 或 $\lambda_v/(1+\lambda_v)\le p$。邻居占据会禁止加入 $v$，偶侧总数达到 $K$ 时也禁止加入偶点。对部分历史平均仍得同一上界，依次查看各点便有
$$
\pi_s(F_D)\ge(1-p)^{|D|}=\exp[-|D|\log(1+\lambda)].
$$
若 $|D|\le (d+1)T+1$、$T\le K_0\log d+2$，则右边至少为 $d^{-C_0}$，其中 $C_0$ 仅依赖 $c,K_0$ 及固定的上界。由此 (A) 经这些空位条件化后仍为 $\exp(-\Omega(n/d^2))$。这是一条平均概率估计，不意味着每个任意给定的外部历史都具有同样小的边界概率。

## 2．带精确修正项的删点递归

对 $v\notin D$，定义
$$
 R_v(D)=\frac{\pi_s(v\in I\mid F_D)}{\pi_s(v\notin I\mid F_D)},
 \qquad x_v(D)=R_v(D)/\lambda_v .
$$
这里删点的含义是把相应占据位设为零并条件化。原来的 $K$ 不随删点重新计算。将剩余邻居 $\Gamma(v)\setminus D$ 依某固定顺序列为 $w_1,\ldots,w_r$，置
$$
D_i=D\cup\{v,w_1,\ldots,w_{i-1}\}.
$$
先在 $F_{D\cup\{v\}}$ 下考虑能否加入 $v$。加入允许时构型权重乘 $\lambda_v$，且该对应可逆。因此
$$
\begin{aligned}
x_v(D)
&=\pi_s(F_{\Gamma(v)\setminus D}\mid F_{D\cup\{v\}})-\epsilon_v(D)\\
&=\prod_{i=1}^r(1+R_{w_i}(D_i))^{-1}-\epsilon_v(D),\\
\epsilon_v(D)
&=\mathbf1_{\{v\in E\}}\,
\pi_s(N=K,\ F_{\Gamma(v)\setminus D}\mid F_{D\cup\{v\}}).
\end{aligned}                                                     \tag{B}
$$
第二个等式是逐个邻居取空的条件概率链式分解，无须假设各邻居独立。删去截断条件时校正项恰为零。保留截断条件时校正项非负，且在上述删点规模内由 (A) 一致地至多为 $\exp(-\Omega(n/d^2))$。另外 $0\le x_v(D)\le1$，乘积本身至少为 $(1+\lambda)^{-d}\to e^{-c}>0$。所以改用对数递归时该加性校正仍造成指数小误差。

### 路径计数与树的宽度

一条深度 $j$ 的路径上，每一步删去当前父点及其较早的邻居，故 $|D|\le j(d+1)$。任一祖先 $z$ 与当前根 $v$ 不同。祖先本身对 $\Gamma(v)$ 至多贡献一个删点，祖先邻居至多贡献两个，因为立方体两不同顶点至多有两个公共邻居。于是
$$
|\Gamma(v)\cap D|\le3j.
$$
还可由奇偶性把右侧改成 $\lceil j/2\rceil+2\lfloor j/2\rfloor$，但控制叶子只需线性界。每个节点的 $R_v(D)$ 都是确定的条件概率。上面的界对任选路径采用相同常数，因而不必找一个随机样本同时满足所有路径条件，也不必把多项式尾界乘上 $d^T$。

## 3．叶子处的条件乘积

对任一节点，令 $C=\Gamma(v)\setminus D$，先条件化 $F_{D\cup\{v\}}$，再固定 $C$ 外的所有占据位。$C$ 位于同一奇偶侧，内部无边。其可用点数
$$
M_C=\sum_{y\in C}\mathbf1_{\{(\Gamma(y)\setminus\{v\})\cap I=\varnothing\}}
$$
已知，因为各 $\Gamma(y)$ 与 $C$ 不交。写
$$
h_v^*=\frac1d\sum_{y\sim v}
\mathbf1_{\{(\Gamma(y)\setminus\{v\})\cap I=\varnothing\}},
\qquad 0\le d h_v^*-M_C\le3j.
$$
若 $C$ 在奇侧，给定外部后其可用位是独立的参数 $p_O$ 的 Bernoulli 变量。若 $C$ 在偶侧，用 $N_{\rm out}$ 记块外的偶侧占据数。只要 $N_{\rm out}\le K-d$，即使 $C$ 全部加入也不超上限，所以仍是参数 $p_E$ 的条件乘积。其余历史满足 $K-d<N\le K$，因此按 (A) 在给定空位下总概率指数小。对这些历史只用误差至多一。令 $L_{\rm op}=\log(1+\lambda_{\rm op})$ 对应 $v$ 的对侧，代入 (B) 得
$$
x_v(D)=\mathbb E_{\pi_s}
 [\exp(-L_{\rm op} M_C)\mid F_{D\cup\{v\}}]
+O\!\left(e^{-\Omega(n/d^2)}\right).                            \tag{C}
$$
这一做法避免了把给定上限后的整侧分布误当作无条件乘积。

假定对每个固定 $\eta>0$、$M>0$，有 $\pi_s(|h_v^*-z_v|>\eta)\le d^{-M}$，其中 $z_v=u$ 对偶中心成立，$z_v=\ell$ 对奇中心成立。先定 $K_0$，再取 $M>C_0+2$，条件化后的例外概率至多 $d^{C_0-M}$。又 $dL_{\rm op}=c+O(d^{-1})$，从 (C) 得
$$
\big|x_v(D)-e^{-cz_v}\big|
\le C_1\eta+O((1+j)/d)+d^{C_0-M}+e^{-\Omega(n/d^2)} .
$$
对固定 $\eta$ 先令 $d\to\infty$，再令 $\eta\downarrow0$。因此所有深度 $j\le T$ 上，$x_v(D)$ 在偶侧为 $\ell+o(1)$、奇侧为 $u+o(1)$。由 $c>e$ 和两周期分支连续，可同样写成 $\ell(c_d)+o(1)$、$u(c_d)+o(1)$。此结论本身只给固定精度，不能单独当成 $o(1/d)$。

### 为什么固定精度可以用于对数深度的递归

设 $P_v(x)=\prod_i(1+\lambda_{w_i}x_i)^{-1}$。在所有孩子都处于对应两周期端点的足够小固定邻域内时，
$$
\sum_i|\partial_i P_v|\le d\lambda P_v.
$$
当父点为偶点，右边可统一取小于 $a+\eta'$ 的界，父点为奇点时可取 $b+\eta'$。这是因为 $r=d-O(\log d)$ 且孩子落在所需端点附近。先选 $\eta'>0$ 使 $q'=(a+\eta')(b+\eta')<1$，再缩小上述固定邻域。若将叶子替换为对应的精确端点 $\ell(c_d),u(c_d)$，原树和替换后的树都在这些邻域内。具体地，从叶向上对两树的最大差异归纳，单步放大至多 $b+\eta'+1$，两步至多乘 $q'$，另加指数小误差。起始叶误差为 $o(1)$，原树各层与对应端点的距离也一致为 $o(1)$，所以归纳始终留在指定邻域内。根差异为
$$
O\!\left((q')^{\lfloor T/2\rfloor}\right)+e^{-\Omega(n/d^2)}.
$$
若 $T=K_0\log d+O(1)$ 且 $K_0>2/|\log q'|$，这就是 $o(d^{-1})$。需要 $O(d^{-2})$ 时可取 $K_0>4/|\log q'|$。先定收缩常数和深度，再选局部场尾界中的幂次，量词顺序没有循环。这只验证叶子替换和截断误差，根的一阶系数仍需另行计算。

## 4．由均值展开得到单边对数矩母函数

以下假定递归的一阶计算已经证明
$$
\frac{\mathbb E_{\pi_s}N}{\theta pn}
=1+\frac{B-s/w+o(1)}{d}                                      \tag{D}
$$
对任意固定紧区间 $[0,S]$ 一致成立。对偏移系数作一项独立检查。由 $\ell=e^{-cu}$、$u=e^{-c\ell}$ 两式求导，得到
$$
\frac{\ell'(c)}{\ell(c)}=-u-cu'
=-u+cu\ell+c^2u\ell',\qquad
\frac{\ell'(c)}{\ell(c)}=-\frac{u(1-a)}{w}.
$$
因此 $\ell(c_d)/\ell(c)=1-\kappa h/d+o(1/d)$，和 $B=H-\kappa h$ 的符号及系数相符。

定义
$$
m_d=\theta pn,\quad Y=d\left(\frac{N}{m_d}-1\right),\quad
v_d=\frac{m_d}{d^2},\quad
\psi_d(s)=\frac1{v_d}\log\mathbb E_{\pi_0} e^{-s v_dY}.
$$
必须用 $v_dY=(N-m_d)/d$，从而 $v_d/(n/d^3)=\theta dp\to\theta c=a/2$。特别地 $v_d\to\infty$ 且 $v_d/\log d\to\infty$。由于上限事件固定，对每个 $s\ge0$ 有精确恒等式
$$
\frac{d\pi_s}{d\pi_0}
=\exp[-s v_dY-v_d\psi_d(s)],\qquad
\psi'_d(s)=-\mathbb E_{\pi_s}Y.
$$
从 (D) 积分即得
$$
\psi_d(s)=-sB+\frac{s^2}{2w}+o(1)=:\psi(s)+o(1),              \tag{E}
$$
在每个固定紧区间上一致。即使 (D) 只先对每个固定 $s$ 证明，仍可由
$$
\frac{d}{ds}\mathbb E_{\pi_s}Y=-v_d\operatorname{Var}_{\pi_s}(Y)\le0
$$
和极限函数 $B-s/w$ 的连续性，通过有限网格逐段夹逼，升级为紧区间上一致收敛。

## 5．内点的两侧集中与边界的单侧集中

### 固定 $s>0$

写 $y_s=B-s/w$。对任意固定 $\eta>0$，取 $0<t<\min(s,2w\eta)$，选 $S>s+t$。直接在 $\pi_s$ 下作指数 Markov，得
$$
\begin{aligned}
\frac1{v_d}\log\pi_s(Y\ge y_s+\eta)
&\le\psi_d(s-t)-\psi_d(s)-t(y_s+\eta),\\
\frac1{v_d}\log\pi_s(Y\le y_s-\eta)
&\le\psi_d(s+t)-\psi_d(s)+t(y_s-\eta).
\end{aligned}
$$
两个右侧同趋于 $t^2/(2w)-t\eta<0$。因此 $\pi_s(|Y-y_s|>\eta)\le \exp(-\Omega_{s,\eta}(v_d))$。这里 $s-t$ 仍为非负数，全程没有借用负倾斜。

### $s=0$

此时不能照搬右尾估计。取 $0<t<2w\eta$，用 (E) 得
$$
\pi_0(Y\le B-\eta)\le
\exp\{v_d[\psi_d(t)+t(B-\eta)]\}\le e^{-\beta_\eta v_d}
$$
对充分大的 $d$ 成立，其中 $\beta_\eta>0$。由 $N\ge0$ 可知 $Y\ge-d$，所以
$$
\mathbb E_{\pi_0}(B-Y)_+
\le\eta+(d+|B|)e^{-\beta_\eta v_d}.
$$
先令 $d\to\infty$，再令 $\eta\downarrow0$，左边趋于零。用 (D) 在 $s=0$ 处的均值收敛，
$$
\mathbb E_{\pi_0}(Y-B)_+
=\mathbb E_{\pi_0}(Y-B)+\mathbb E_{\pi_0}(B-Y)_+\longrightarrow0.
$$
故 $Y\to B$ 在 $\pi_0$ 下以 $L^1$ 及依概率方式成立。特别地 $B<0$ 时 $\pi_0(Y\le0)\to1$。这个结论需要用到未倾斜均值，仅从单边矩母函数的极限本身看不出完整的右尾集中。

## 6．匹配指数与恢复奇偶对称

写 $r_d=\pi_0(Y\le0)$。这恰为 $N\le\theta pn$ 的条件概率，不必把非整数阈值强行改成等号事件。由 (E)，任意固定 $s\ge0$ 给出 $r_d\le e^{v_d\psi_d(s)}$。取 $s_*=w\max(B,0)$ 得
$$
\liminf_{d\to\infty}\frac{-\log r_d}{v_d}
\ge-\psi(s_*)=\frac w2\max(B,0)^2.                            \tag{F}
$$

反向必须在阈值内侧选取区间。固定 $s>s_*$，则 $y_s<0$。取 $0<\eta<-y_s$，令 $I_s=[y_s-\eta,y_s+\eta]\subset(-\infty,0)$。由第 5 节内点集中，$\pi_s(Y\in I_s)\to1$。反向变换给出
$$
\begin{aligned}
r_d&\ge \mathbb E_{\pi_s}
  [\mathbf1_{\{Y\in I_s\}}e^{v_d(\psi_d(s)+sY)}]\\
 &\ge \pi_s(Y\in I_s)
       \exp\{v_d[\psi_d(s)+s(y_s-\eta)]\}.
\end{aligned}
$$
这里反向密度中的 $sY$ 为正号。由于 $\psi(s)+sy_s=-s^2/(2w)$，
$$
\limsup_{d\to\infty}\frac{-\log r_d}{v_d}\le\frac{s^2}{2w}+s\eta.
$$
先令 $\eta\downarrow0$，再从上方令 $s\downarrow s_*$。这与 (F) 相合，包括 $s_*=0$ 的情形。直接选 $s=s_*$ 且 $B\ge0$ 时，倾斜均值恰在边界，单靠集中不能保证左半区间的概率，故此处严格内移是必要的。

最后设 $D_E=\{N_E\le m_d\}$、$D_O=\{N_O\le m_d\}$。因 $\theta<\tau$，$D_E\subseteq\mathcal A$。利用原始分布的奇偶对称性，有
$$
\mu(\mathcal A)r_d\le \mu(\mathsf{Bal}_\theta^{\,c})
=\mu(D_E\cup D_O)\le2\mu(\mathcal A)r_d .
$$
由于 $\mu(\mathcal A)\to1/2$，乘法常数不会影响对数率。乘以 $v_d/(n/d^3)\to a/2$ 就得到开头的 $aw\max(B,0)^2/4$。

若要推出 $B<0$ 时平衡概率趋于零，单用上面的夹逼还不够。$D_E\cap D_O$ 中两侧都至多为 $\ell pn/2$，和任一相的较大计数 $upn/2$ 有固定比例的差。由有限活动度相集中，
$$
\mu(D_E\cap D_O)\le e^{-\Omega(n/d^2)},\qquad
\mu(\mathsf{Bal}_\theta^{\,c})
=2\mu(\mathcal A)r_d-\mu(D_E\cap D_O).
$$
第 5 节给出 $r_d\to1$，故右侧趋于一。对于 $B>0$，则由正的失败率直接得到平衡概率趋于一。

## 7．$\theta=1/10$ 的数值与有理数证书

此时 $\ell=1/5$，$b=\log5$，$a=c/5$，$u=b/c$，且 $c$ 是 $xe^{-x/5}=\log5$ 在 $(e,5)$ 内的唯一根。可用下表中的严格端点区间逐一核查。表中 $R_0=awH^2/4$ 是精确 $\lambda=c/d$ 时的失败率，$R_*=aw\kappa^2/4$ 使一般失败率写为 $R_*(h_*-h)_+^2$。

| 量 | 严格下界 | 严格上界 |
|---|---:|---:|
| $c$ | 2.84053224172356047116 | 2.84053224172356047117 |
| $b$ | 1.60943791243410037460 | 1.60943791243410037461 |
| $a$ | 0.568106448344 | 0.568106448345 |
| $u$ | 0.566597304826 | 0.566597304827 |
| $q$ | 0.914332056264 | 0.914332056265 |
| $H$ | 24.57287504164 | 24.57287504165 |
| $\kappa$ | 2.85649114089 | 2.85649114090 |
| $h_*$ | 8.60246849354 | 8.60246849355 |
| $wH$ | 2.10510767649 | 2.10510767650 |
| $R_0$ | 7.34683040405 | 7.34683040406 |
| $R_*$ | 0.09927818600 | 0.09927818601 |

**前两行。** 令 $z=2/3$，
$$
L_0=2\sum_{j=0}^{90}\frac{z^{2j+1}}{2j+1},\qquad
L_1=L_0+\frac{2z^{183}}{183(1-z^2)},\qquad
T_m(y)=\sum_{j=0}^{m}\frac{(-y)^j}{j!}.
$$
由 $2\operatorname{arctanh}(2/3)=\log5$ 得 $L_0<b<L_1$，两端在表中 $b$ 的上下界内。对 $0<y<1$，交错级数给出 $T_{31}(y)<e^{-y}<T_{30}(y)$。把表中 $c$ 的两个端点记为 $c_-,c_+$，对 $F(x)=xe^{-x/5}-\log5$ 用区间
$$
[xT_{31}(x/5)-L_1,\ xT_{30}(x/5)-L_0].
$$
代入精确十进有理端点得 $-951<10^{24}F(c_-)<-950$、$1496<10^{24}F(c_+)<1497$。由于 $F$ 在 $(e,5)$ 严格递增，第一行成立。

**余下各行。** 用前两行的二十位端点直接运算，保留中间有理数，不要逐行将显示值回代。取
$$
\begin{aligned}
a_\pm&=c_\pm/5,\qquad u_\pm=b_\pm/c_\mp,\qquad
q_\pm=a_\pm b_\pm,\qquad w_\pm=1-q_\mp,\\
H_\pm&=
\frac{b_\pm[b_\pm-a_\mp^2+3a_\pm(b_\pm-1)]}{2w_\mp}
+\frac{q_\pm}{2}+\frac45c_\pm,\\
\kappa_\pm&=\frac{u_\pm(1-a_\mp)}{w_\mp},\qquad
(h_*)_\pm=H_\pm/\kappa_\mp .
\end{aligned}
$$
这里下标 $-$ 全取下界，$+$ 全取上界，$\mp$ 表示取相反一侧。所有相乘量和分母均为正。最后三行依次用 $w_\pm H_\pm$、$a_\pm w_\pm H_\pm^2/4$、$a_\pm w_\pm\kappa_\pm^2/4$ 上下夹逼。整个证书只需整数及有理数运算。

因此精确取 $\lambda=c/d$ 时，
$$
\mu(\mathsf{Bal}_{1/10})
=1-\exp\left[-(7.34683040405\ldots+o(1))\,2^d/d^3\right].
$$
二阶偏移的常数为 $h_*=8.60246849354\ldots$。它在 $\lambda$ 中乘 $d^{-2}$，在 $d\lambda$ 中乘 $d^{-1}$。

## 8．在 $B=0$ 处能说到哪一步

若仅给出 $d\lambda=c+h_*/d+o(d^{-1})$，平衡概率沿不同参数列可以趋于 $[0,1]$ 中任意指定的值。这个推论没有判定精确序列 $\lambda=c/d+h_*/d^2$ 的极限。

对任意固定正整数 $j$，取
$$
\lambda_\pm=\frac cd+\frac{h_*\pm1/j}{d^2}.
$$
低端 $B=\kappa/j>0$，高端 $B=-\kappa/j<0$，故平衡概率分别趋于一和零。选递增维数下限 $d_j$，使每个 $d\ge d_j$ 在对应两端的概率分别大于 $1-1/j$ 和小于 $1/j$。在区间 $d_j\le d<d_{j+1}$ 使用该 $j$，便可实现两个端点极限。

要得到中间值，固定 $d$ 考察 $\lambda\mapsto\mu_\lambda(\mathsf{Bal}_\theta)$。在整数门槛之间该函数连续，每个跳点 $m=\theta pn\in\mathbb N$ 处的跳幅至多为两个单侧计数恰为 $m$ 的概率之和。给定另一侧，一侧计数是 $X\sim\operatorname{Bin}(r,p)$。若 $rp<m/2$，有 $\Pr(X=m)\le2^{-m}(1+p)^r\le e^{-(\log2-1/2)m}$。否则由傅里叶反演和 $|\sin(t/2)|\ge |t|/\pi$ 对 $|t|\le\pi$ 成立，
$$
\Pr(X=m)\le\frac1{2\pi}\int_{-\pi}^\pi
e^{-2rp(1-p)t^2/\pi^2}\,dt=O(m^{-1/2})
$$
对 $p\le1/2$ 一致。两个端点之间 $m\asymp n/d$，故跳幅一致趋零。在任一连续片段内越过指定值可直接取到该值，否则首次跳过它时误差也至多是最大跳幅。由上述分段选择维数的方法，即得所述可变参数列。此补充不要求平衡概率关于活动度单调。
