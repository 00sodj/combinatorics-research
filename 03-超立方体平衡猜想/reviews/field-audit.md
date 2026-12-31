# 固定 $d\lambda$ 时的可用率与排序核验

本记录核验 `balanced-cube.tex` 第 5–11 节的方法在 $d\lambda\to c\in(0,\infty)$ 时能推出的三个结论。行文中所有 $o(\cdot)$ 均沿给定序列取极限。误差阈值始终先固定，再令维数趋于无穷。

## 结论与适用范围

在 $d$ 维离散立方体上记 $n=2^d$，$p=\lambda/(1+\lambda)$，$L=\log(1+\lambda)$。于是 $dp,dL\to c$。$\mu$ 为活动度 $\lambda$ 的硬核律，$\nu$ 为支撑在独立集上的试验律。假定

\[
 D=D(\nu\Vert\mu)=o(n/d^2)
\]

且 $\nu$ 集中于下文规定的同一个投影记录内。记 $P$ 为除以 $d$ 的邻接矩阵，$X\sim\nu$，并写

\[
 A_v={\bf1}_{N(v)\cap X=\varnothing},\quad
 a_v=\mathbb E_\nu A_v,\quad r_v=\nu(v\in X),\quad
 h=PA,\quad \bar h=Pa,\quad f_d(z)=e^{-dLz},\quad g(z)=e^{-cz}.
\]

以下三项均成立。

1. 对每个固定 $\eta>0$，满足 $|a_v-g(\bar h_v)|>\eta$ 的顶点数为 $o(n/d)$。若 $\ell,u$ 是从 $[0,1]$ 出发不断用 $g$ 映射区间所得极限区间的两个端点，则 $a_v\notin[\ell-\eta,u+\eta]$ 的点数也是 $o(n/d)$。
2. 在任一侧 $U$，按任意预设次序只揭示该侧的占据位。设 $\mathcal H_x$ 为揭示 $x$ 之前的历史，$s_x=\nu(x\in X\mid\mathcal H_x)$。对每个固定 $\eta>0$，一致于这些次序，有
   \[
   \sum_{x\in U}\mathbb E_\nu
     \left[(1+s_x/p){\bf1}_{|s_x/p-a_x|>\eta}\right]=o(n/d).
   \tag{A}
   \]
3. 若 $c>e$，则 $\ell<u$。存在只依赖于 $c$ 的常数 $\gamma>0$，使两个端点的半径 $\gamma$ 邻域各自诱导的边数均为 $o(n)$。具体地，满足
   \[
   \max(|a_x-\ell|,|a_y-\ell|)\le\gamma
   \quad\text{或}\quad
   \max(|a_x-u|,|a_y-u|)\le\gamma
   \tag{B}
   \]
   的无向边 $xy$ 总数为 $o(n)$。

第 1 项给的是区间约束，尚未排除区间内部的大量顶点。第 3 项只处理同端点边。三项本身尚不足以确定 $c>e$ 的平衡相变结论。

## 1. 投影记录与固定参数的误差尺度

取 $\rho=\sqrt{40\log d/d}$，$Q$ 为 $P$ 上绝对特征值大于 $\rho$ 的谱投影。将 $QA$ 在该子空间一组标准正交基下的坐标向下取到 $d^{-6}$ 的整数倍，即得到所需记录。特征值为 $1-2|J|/d$，由独立符号和的指数矩估计得 $\operatorname{rank}Q\le2nd^{-20}$。每个系数绝对值至多 $\sqrt n$，因此记录数的对数是 $O(d\,\operatorname{rank}Q)=o(n/d^2)$。

若原始试验律来自对概率至少 $\exp(-o(n/d^2))$ 的事件作条件化，取与此事件相交概率最大的记录即可。如果从任意满足小相对熵的律 $\nu_0$ 出发，令 $R$ 为记录，则其各个条件律的平均相对熵为
\[
 \mathbb E_{R\sim\nu_0}D(\nu_0(\cdot\mid R)\Vert\mu)
      = D(\nu_0\Vert\mu)+\mathsf H_{\nu_0}(R).
\]
所以也能选得满足假设的条件律。后面的 $a_v,r_v$ 均指选定记录后的量。此步骤没有证明任意原始混合律也具有相同的逐点结论。

### 1.1 检查英文稿式 (11) 的延伸

在给定投影记录内，原稿较小活动度分支证明的以下结论仍然成立。对每个固定 $\epsilon>0$，
\[
 \sum_v\nu(|h_v-\bar h_v|>\epsilon,\ v\notin X)=o(n/d).
 \tag{C}
\]
这里逐项检查常数尺度。令 $Y^\circ=Y-\mathbb E Y$，$P_0=(1-Q)P$。由记录和 $\|P_0\|\le\rho$，
\[
 \|QP A^\circ\|_2\le d^{-6}\sqrt n,\qquad
 \|h^\circ\|_2\le (\rho+d^{-6})\sqrt n.
\]
对任一侧 $U$，令 $W$ 为另一侧。保持 $X_W$，把 $U$ 中的占据位依次与 $\mu$ 给定同一个 $X_W$ 的乘积律耦合，得到 $X'$。每步用一个新的共同均匀数。参考概率不超过 $p$，故二元相对熵的二次下界和条件链式法则给出
\[
 \mathbb E|X\triangle X'|\le \sqrt{2pnD}+2D=o(n/d^{3/2}).
\]
记 $A'$ 为 $X'$ 的可用性指标，在 $W$ 上置 $R'=A'-f_d(h)$，在 $U$ 上置零。给定 $X_W$ 后，$R'$ 的均值为零，条件协方差矩阵每行绝对值和至多 $1+d^2$，因为不相交的邻域给出独立变量。因此
\[
 \mathbb E\|QP R'\|_2^2\le (1+d^2)\operatorname{rank}Q=o(n/d).
\]
$Q$ 是 $P^2$ 的谱投影，保持每个奇偶侧的坐标子空间。令 $M_U,M_W$ 表示对应的坐标投影。按英文稿第 9 节，
\[
 M_U h^\circ
 =M_U\big(QP A^\circ+P_0 f_d(h)^\circ\big)
 +M_U P_0 M_W(A-A')^\circ+M_U(PR'-QP R').
\]
由于 $dL$ 有界，$f_d$ 的 Lipschitz 常数有界。右边第二项和第三项的均方范数分别至多
\[
 \rho^2(dL)^2(\rho+d^{-6})^2 n
       =O(n\log^2d/d^2)=o(n/d),\qquad
 \rho^2 d\,\mathbb E|X\triangle X'|=o(n/d).
\]
后一式用了每改变一位至多改变 $d$ 个可用性指标。

余下 $PR'$ 的固定阈值尾概率由英文稿式 (14) 控制。给定 $X_W$ 后在乘积律中强制中心 $v\in U$ 为空，使邻居可用性的均值各改变至多 $p$。其余独立输入每个至多影响两个相邻指标，因为立方体中两不同顶点的共同邻居至多两个。对这 $d$ 个中心化二元量的指数矩逐输入使用 Cauchy–Schwarz，所得对数矩母函数至多 $dt^2/4$。因此对每个固定 $b>0$ 和充分大的 $d$，
\[
 \Pr(|(PR')_v|>b,\ v\notin X')\le2e^{-b^2d/4}.
\]
由 $\mathbb E|X\triangle X'|=o(n/d)$ 可把条件中的 $v\notin X'$ 换为 $v\notin X$，代价按全体顶点求和为 $o(n/d)$。对其余项用二阶矩界，再交换两侧便得 (C)。这里没有使用 $dp\to\infty$。

## 2. 可用率的近似方程与两周期端点

### 2.1 重叠邻域的相对熵

对 $v$ 所在侧 $U$ 记 $B_v=\mathbb E_\nu[A_v\mid X_U]$。参考律在给定 $X_U$ 后，另一侧 $W$ 上的位条件独立，各自的参数为 $pA_w$。因此邻域全空的条件概率为 $f_d(h_v)$。

对每个固定的 $X_U$，考虑 $W$ 上的条件律与参考乘积律。若按同一个次序暴露 $W$，每个邻域 $N(v)$ 上相对熵的链式展开，只使用该邻域内的前史。将相应的条件概率改为给定全部前史，凸性保证平均单步相对熵不会减小，因参考条件概率不随前史改变。每个坐标属于 $d$ 个邻域，故这些邻域的平均条件相对熵之和至多 $dD$。把邻域进一步投影到全空事件，利用二元相对熵 $J(b,q)\ge 2(b-q)^2$，得到
\[
 \sum_{v\in U}\mathbb E_\nu [B_v-f_d(h_v)]^2\le dD/2 .
\]
两侧合计不超过 $dD=o(n/d)$。特别地，Jensen 不等式给出
\[
 \sum_v(a_v-\mathbb E_\nu f_d(h_v))^2=o(n/d).
 \tag{D}
\]

### 2.2 从随机场到确定性方程

取常数 $K>c$，使 $dL\le K$ 对充分大的 $d$ 成立。对固定 $\epsilon>0$，
\[
 \left|\mathbb E_\nu f_d(h_v)-f_d(\bar h_v)\right|
 \le K\epsilon+\nu(|h_v-\bar h_v|>\epsilon,\ v\notin X)+r_v.
 \tag{E}
\]
(C) 控制第二项。对于第三项，用英文稿式 (5) 中的 $r_v\le(e-1)pa_v+d_v$ 和 $\sum_v d_v\le 2D$，其中 $d_v$ 为给定对侧后的平均单点相对熵。若 $r_v>2(e-1)p$，则 $r_v^2\le r_v\le 2d_v$，故
\[
 \sum_v r_v^2\le 4(e-1)^2p^2 n+4D=o(n/d).
\]
因此第三项超过任意固定阈值的点数也是 $o(n/d)$。先把 $\epsilon$ 取得足够小，再用 (D)、(E) 与 $\|f_d-g\|_\infty\le |dL-c|\to0$，得到
\[
 \forall\eta>0,\qquad
 |\{v:|a_v-g(\bar h_v)|>\eta\}|=o(n/d).
 \tag{F}
\]
(C) 本身只给固定阈值结论。以上推理没有将其升级成无阈值的均方误差估计。

### 2.3 固定步迭代

从 $\ell_0=0,u_0=1$ 开始，令 $\ell_{j+1}=g(u_j)$，$u_{j+1}=g(\ell_j)$。这些区间嵌套递减。对每个固定 $j$ 和 $\epsilon>0$，区间 $[\ell_j-\epsilon,u_j+\epsilon]$ 之外的 $a_v$ 只有 $o(n/d)$ 个。

证明用归纳。若某步针对每个固定宽容度都成立，选定下一步的误差 $\epsilon>0$ 后，先取足够小的固定 $\delta>0$，令 $2c\delta<\epsilon/2$。设 $Z$ 为上一步偏出 $\delta$ 的点集。由正则性，
\[
 |\{v:|N(v)\cap Z|>\delta d\}|\le|Z|/\delta=o(n/d).
\]
其余点的邻居平均值 $\bar h_v$ 至多偏出 $[\ell_j,u_j]$ 距离 $2\delta$。由 $g$ 递减、Lipschitz 常数至多 $c$ 以及 (F)，除 $o(n/d)$ 个点外，新值 $a_v$ 至多偏出下一步区间距离 $\epsilon$。有限次迭代不改变例外量级。令 $\ell=\lim_j\ell_j$，$u=\lim_j u_j$，在给定误差后只需选一个足够大的固定 $j$，即得第 1 项。

连续性给出 $\ell=g(u)$、$u=g(\ell)$。任意两周期都包含在每次迭代的区间内。为核实分界，若 $\ell<u$，写 $a=c\ell$，$b=cu$，$s=(b-a)/2>0$。由 $b/a=e^{b-a}$ 得
\[
 a=s(\coth s-1),\qquad b=s(\coth s+1),\qquad
 c=\frac{s}{\sinh s}\exp(s\coth s).
\]
最后一式右边的对数导数是 $1/s-s/\sinh^2 s>0$，其函数值在 $s\downarrow0$ 时趋于 $e$，在 $s\to\infty$ 时趋于无穷。反过来，任意给定 $c>e$ 都有相应的 $s>0$，上式的 $a/c,b/c$ 满足两周期方程并属于 $(0,1)$，因而极端区间不能退化。故 $c\le e$ 时 $\ell=u$，$c>e$ 时 $\ell<u$。

## 3. 单侧逐位概率的加权异常界

固定一侧 $U$ 和一个预设次序，$W$ 为另一侧。引入
\[
 q_x=\nu(x\in X\mid X_W,\mathcal H_x),\qquad
 m_x=\mathbb E_\nu[A_x\mid\mathcal H_x],\qquad t_x=s_x/p.
\]
给定 $X_W$ 再按此序暴露 $U$，参考下一位概率为 $pA_x$。条件相对熵链式法则和二元相对熵对两个参数的联合凸性给出
\[
 \sum_{x\in U}\mathbb E_\nu J(s_x,p m_x)
 \le\sum_{x\in U}\mathbb E_\nu J(q_x,pA_x)\le D .
 \tag{G}
\]
这里用到了 $\mathbb E[q_x\mid\mathcal H_x]=s_x$，无须假设两个输入之间独立。

对 $0\le m\le1$、$t\ge0$、$pt\le1$，以自然对数计，
\[
 J(pt,pm)\ \ge\ \frac{p(t-m)^2}{2\max(t,m)} .
\]
这由第一参数的二阶导数 $1/[x(1-x)]$ 立得，零分母时右侧按零处理。若 $z=|t-m|>\delta>0$，则 $\max(t,m)\le1+z$，$1+t\le 2+z$。因此
\[
 J(pt,pm)\ge
 \frac{\delta^2}{2(1+\delta)(2+\delta)}p(1+t).
\]
结合 (G) 可得
\[
 \sum_{x\in U}\mathbb E_\nu[(1+t_x){\bf1}_{|t_x-m_x|>\delta}]
 \le \frac{2(1+\delta)(2+\delta)}{\delta^2}\,\frac Dp=o(n/d).
 \tag{H}
\]

现在处理中心已占。因 $\mathcal H_x$ 只含 $U$ 的历史，$m_x=\mathbb E_\nu[B_x\mid\mathcal H_x]$。令
\[
 R_x=\mathbb E_\nu[|B_x-f_d(h_x)|\mid\mathcal H_x],\qquad
 T_x=\nu(|h_x-\bar h_x|>\epsilon,\ x\notin X\mid\mathcal H_x).
\]
由第 2.1 节及 (C)，
\[
 \sum_{x\in U}\mathbb E R_x^2=o(n/d),\qquad
 \sum_{x\in U}\mathbb E T_x=o(n/d).
\]
与 (E) 相同的分解在给定历史后成为
\[
 |m_x-f_d(\bar h_x)|\le R_x+K\epsilon+T_x+s_x.
 \tag{I}
\]
最后一项是当前条件下中心被占据的概率。它一般不能在所有顶点上直接求一阶矩后丢弃。

给定 $\eta>0$，取 $\delta=\min(\eta/8,1/8)$ 和 $K\epsilon\le\delta$。在 $|t_x-m_x|\le\delta$ 的历史上，有 $t_x\le1+\delta$，从而 $s_x\le(1+\delta)p\le\delta$ 对充分大的 $d$ 成立。在这些历史上，权重 $1+t_x$ 至多 $2+\delta$。再排除 $R_x>\delta$、$T_x>\delta$ 以及确定性事件 $|a_x-f_d(\bar h_x)|>\delta$，其余历史由 (I) 给出 $|t_x-a_x|\le6\delta<\eta$。这三类排除的概率总和为 $o(n/d)$，由二阶矩、一阶矩及 (F) 即得。剩下的坏历史已由 (H) 连同原权重一起控制，故 (A) 成立。每项右边上界只依赖于 $D$、场的误差和固定参数，一致于预设次序。

## 4. 同端点边的代价

本节假设 $c>e$。固定 $\Delta=u-\ell>0$，$\zeta=\Delta/8$，$\alpha=1/20$。以下各半径均仅依赖于 $c$。称 $q^*$ 为 $q\in\{\ell,u\}$ 对应的另一端点。

### 4.1 两档邻域

对任意固定 $0<R\le\zeta$，存在 $0<\gamma_R\le R$ 和异常集 $Z_R$，$|Z_R|=o(n/d)$，使下式对两个端点同时成立。
\[
 v\notin Z_R,\quad |a_v-q|\le\gamma_R
 \quad\Longrightarrow\quad
 |\{w\sim v:|a_w-q^*|\le R\}|\ge(1-\alpha)d .
 \tag{J}
\]

取 $\gamma_R$ 充分小，使 $2\gamma_R\le ce^{-c}\alpha R/4$。由 (F) 排除 $|a_v-g(\bar h_v)|>\gamma_R$ 的点。由于 $g(q^*)=q$ 且 $|g'|\ge ce^{-c}$，在其余点上若 $|a_v-q|\le\gamma_R$，则 $|\bar h_v-q^*|\le\alpha R/4$。再取 $b=\alpha R/20$，排除有多于 $bd$ 个邻居偏出 $[\ell-b,u+b]$ 的顶点。第 2.3 节和正则性说明这一步也只排除 $o(n/d)$ 个点。令 $Z_R$ 为这两批点的并集。

例如 $q=\ell$ 时，若有比例 $s$ 的邻居满足 $a_w<u-R$，则
\[
 u-\alpha R/4\le \bar h_v\le u+2b-sR .
\]
可见 $s\le\alpha/4+2b/R$。另有 $a_w>u+R$ 的比例至多 $b$，两项之和小于 $\alpha$。当 $q=u$ 时，对 $1-a$ 作同样的邻居平均估计即可。

置 $\gamma_1=\gamma_\zeta$，$\gamma=\gamma_{\gamma_1}$。除去点集
\[
 Z=Z_\zeta\cup Z_{\gamma_1}\cup
    \{v:|N(v)\cap Z_\zeta|>\alpha d\}.
\]
仍有 $|Z|=o(n/d)$，所以接触 $Z$ 的边总数为 $o(n)$。令 $F$ 为未接触 $Z$ 且满足 (B) 的边集。

对 $xy\in F$ 取 $x$ 偶、$y$ 奇，令 $q$ 为两者靠近的端点。均匀选择一个坐标翻转 $\sigma$。由 (J) 对 $R=\gamma_1$ 的结论和 $Z$ 的定义，至少 $1-3\alpha$ 比例的翻转同时满足
\[
 |a_{\sigma x}-q^*|\le\gamma_1,\qquad
 |a_{\sigma y}-q^*|\le\gamma_1,\qquad \sigma y\notin Z_\zeta .
 \tag{K}
\]
当 (K) 成立时，对 $y$ 用 (J) 的 $R=\gamma_1$ 情形，对 $\sigma y$ 用 $R=\zeta$ 情形。因 $\sigma$ 将 $N(y)$ 双射至 $N(\sigma y)$，至少 $(1-2\alpha)d$ 个 $z\sim y$ 满足
\[
 |a_z-q^*|\le\zeta,\qquad |a_{\sigma z}-q|\le\zeta.
 \tag{M}
\]
自然有 $z\ne x$。这里保留两档半径是为了确保 $\sigma y$ 也能适用一次邻域估计。

### 4.2 截断只用于辅助变量

对每个固定 $\sigma$，依英文稿第 11 节在偶侧耦合 $\nu$ 与 $\sigma\nu$ 的边缘。用 $X_E,Y_E$ 表示输入，共用独立的均匀数 $(U_i)_{i\in E}$。对每个 $i$，$s_i$ 和 $s'_i$ 为两份真实历史上的下一位概率，第一份的确定性可用率为 $a_i$，第二份为 $a_{\sigma i}$。采用同一固定次序即可。该次序经 $\sigma$ 还原为奇侧的某个预设次序，因此 (A) 对两份输入均成立，误差一致于 $\sigma$。

对 $a\in[0,1]$，令 $I(a)=[p(a-\zeta),p(a+\zeta)]\cap[0,1]$。把 $s_i,s'_i$ 分别投影至 $I(a_i),I(a_{\sigma i})$，用同一个 $U_i$ 比较后得到辅助位 $\tilde X_i,\tilde Y_i$。**所有投影均使用真实输入历史。** 辅助位不回填下一步的真实历史。因为原阈值给定历史后已知，$U_i$ 又独立于过去，所以
\[
 \Pr(X_i\ne\tilde X_i)
 \le p\,\mathbb E[(1+s_i/p){\bf1}_{|s_i/p-a_i|>\zeta}].
\]
事实上超出区间时，投影距离至多 $|s_i-pa_i|\le s_i+p$。对 $Y$ 同理。由 (A)，
\[
 \sum_{i\in E}\big(\Pr(X_i\ne\tilde X_i)+\Pr(Y_i\ne\tilde Y_i)\big)
       =o(pn/d).
 \tag{N}
\]

设 $G_y$ 为真实输入均击中 $N(y)$ 且其交集避开 $N(y)$ 的概率，$\tilde G_y$ 对应辅助输入。每个被改变的偶位至多影响 $d$ 个事件，故由 (N)
\[
 \sum_{y\in O}|G_y-\tilde G_y|=o(pn).
\]
英文稿式 (17) 应用于真实耦合，给出
\[
 \sum_{y\in O}\tilde G_y
 \le 2D/L+o(pn)=o(n/d).
 \tag{P}
\]
此处只比较事件概率，不对辅助分布主张任何熵性质。

### 4.3 反向差异的成对见证

固定一个满足 (K) 的 $xy$ 及翻转，再任取满足 (M) 的 $z$。考虑以下仅约束均匀数的事件。
\[
 U_x,U_z\in\big(p(\ell+2\zeta),\,p(u-2\zeta)\big],
 \qquad U_j>p(1+\zeta)\quad
 (j\in N(y)\setminus\{x,z\}).
\]
在低端点 $\zeta$ 邻域，辅助阈值不超过 $p(\ell+2\zeta)$。在高端点 $\zeta$ 邻域，辅助阈值不小于 $p(u-2\zeta)$。所以 $x,z$ 两处恰好分别有相反的一份辅助输入占据。其余邻居的两份位都为空。该事件必然贡献于 $\tilde G_y$，概率恰为
\[
 p^2(\Delta-4\zeta)^2\,[1-p(1+\zeta)]^{d-2}
       \ge C_c p^2
\]
对所有充分大的 $d$ 成立，其中可取 $C_c=\Delta^2 e^{-(1+\zeta)c}/8>0$。

对于固定的 $y,\sigma$，上述不同有序对 $(x,z)$ 的见证事件互斥。事件已指定 $N(y)$ 中恰有两枚均匀数落入所列中间区间，确定了无序对。$x$ 靠近 $y$ 所属的端点，$z$ 靠近另一端点，又唯一确定了两者的顺序。于是可以对每个 $y$ 直接相加，无须限制 $F$ 的度。再按 (K) 平均翻转，得到
\[
 \mathbb E_\sigma\sum_{y\in O}\tilde G_y
 \ \ge\ (1-3\alpha)(1-2\alpha)C_c\,d p^2|F|.
\]
由 (P) 和 $dp^2\sim c^2/d$ 得 $|F|=o(n)$。补回接触 $Z$ 的边仍为 $o(n)$，完成第 3 项。

## 5. 核验边界

* 固定 $c>0$ 足以完成前三节。第四节需要固定 $c>e$，以得到正的端点间距及不随 $d$ 缩小的阈值区间。所给常数并不对 $c\downarrow e$ 一致。
* $c\le e$ 时第 1 项直接给出单一端点附近的集中。$c>e$ 时不能仅由 (F) 宣称所有点都接近极端两周期。常数向量 $a_v=q$，其中 $q=e^{-cq}$，同样满足该确定性方程。它说明仍须使用其他概率或自由能信息来排除内部情形。
* 若后续论证另能证明除 $o(n/d)$ 个顶点外，所有 $a_v$ 都在本稿半径 $\gamma$ 的两个端点邻域中，那么接触其余顶点的边为 $o(n)$，而 (B) 已控制两类同端点边。这里没有预先假定这一步。

## 6. 变分比较和单侧边界论证

本节补上第 5 节提到的内部点问题。目标精度是 $o(n/\sqrt d)$。第 4 节的同端点边估计已经适用于全部顶点，所以此处无须把内部点数压到 $o(n/d)$。以下设 $c>e$ 固定。

### 6.1 保留随维数变化的参数

定义
\[
 c_d=dL,\qquad g_d(z)=e^{-c_d z}=f_d(z),\qquad
 \phi(z)=z(1-\log z),\quad\phi(0)=0,\qquad
 \psi_d(z)=\phi(z)+g_d(z)\quad(z\ge0).
\]
记 $m_d=\max_{z\ge0}\psi_d(z)$。在本节的自由能上、下界中均使用 $c_d=dL$。只假设 $d\lambda\to c$ 时，$|c_d-c|$ 未必要比 $d^{-1/2}$ 小，若把总量中的 $c_d$ 直接换成 $c$，可能引入超过目标精度的误差。

对大 $d$，$c_d>e$。将第 2.3 节的两周期端点记为 $\ell_d=\ell(c_d)$ 和 $u_d=u(c_d)$。函数 $\psi_d$ 的全部最大点恰为 $\ell_d,u_d$。事实上，
\[
 \psi_d'(z)=-\log z-c_d e^{-c_dz}\quad(z>0).
\]
驻点方程等价于 $z=g_d(g_d(z))$。除了递减函数 $g_d$ 的唯一不动点 $q_d$，其余解恰为 $\ell_d,u_d$，因为第 2.3 节的严格单调参数化给出唯一的非平凡两周期。由 $c_d q_d>1$ 和 $c_d^2\ell_d u_d=(s/\sinh s)^2<1$，知
\[
 \psi_d''(q_d)>0,\qquad \psi_d''(\ell_d)<0,\qquad \psi_d''(u_d)<0 .
\]
这里 $s>0$ 是对应 $c_d$ 的双曲参数。在零附近 $\psi_d$ 递增，在 $[1,\infty)$ 上递减，而且
\[
 \psi_d(\ell_d)=\psi_d(u_d)=\ell_d+u_d+c_d\ell_d u_d=m_d.
 \tag{Q}
\]

对任意固定 $\delta>0$，存在 $\kappa_\delta>0$，使充分大的 $d$ 满足
\[
 \operatorname{dist}(z,\{\ell,u\})\ge\delta,\ z\ge0
   \quad\Longrightarrow\quad m_d-\psi_d(z)\ge\kappa_\delta .
 \tag{R}
\]
确实，$\phi(z)\to-\infty$ 且 $g_d\le1$，故只需在固定紧区间内论证。在该区间上一致收敛至 $\phi+g$，而极限函数的最大点也恰为 $\ell,u$。这里才用到 $c_d\to c$，只为得到固定正间隙。

### 6.2 单侧自由能上界

记 $t_v=r_v/p\in[0,1/p]$。英文稿式 (5) 的条件相对熵满足 $J(r_v,pa_v)\le d_v$，由联合凸性即得。于是
\[
 |r_v-pa_v|\le\sqrt{2p d_v}+2d_v,\qquad
 \sum_v |t_v-a_v|
 \le 2\sqrt{nD/p}+4D/p=o(n/\sqrt d).
 \tag{S}
\]
特别地 $\sum_v t_v=O(n)$。不要求每个 $t_v$ 都至多一。

设 $U$ 为任一侧，$W$ 为另一侧。定义二元熵 $H_2(r)=-r\log r-(1-r)\log(1-r)$，并记
\[
 b_p(t)=H_2(pt)+pt\log\lambda.
\]
对 $0\le t\le1/p$ 都有
\[
 b_p(t)=-pt\log t-(1-pt)\log(1-pt)+ptL
         \le p\phi(t)+ptL.
 \tag{T}
\]
这里使用 $-(1-r)\log(1-r)\le r$，端点按连续性解释。由 $U$ 上熵的次可加性，及给定 $X_U$ 后 $W$ 上每个可用位的条件自由能至多 $L$，得
\[
 \mathcal F(\nu):=\mathsf H(\nu)+\mathbb E_\nu |X|\log\lambda
 \le \sum_{x\in U} b_p(t_x)+L\sum_{y\in W}a_y .
 \tag{U}
\]

下面估计 (U) 的第二项。由 (D) 和 Cauchy–Schwarz，
\[
 \sum_{y\in W}|a_y-\mathbb E_\nu g_d(h_y)|
 \le \sqrt{ndD}=o(n/\sqrt d).
\]
$g_d''$ 在 $[0,1]$ 上一致有界。围绕 $\bar h_y$ 作二阶 Taylor 估计，线性项的期望恰为零。由第 1.1 节中记录直接给出的方差界，
\[
 \begin{aligned}
 0\le\sum_{y\in W}(\mathbb E_\nu g_d(h_y)-g_d(\bar h_y))
 &\le \frac{c_d^2}{2}\mathbb E_\nu\|h-\bar h\|_2^2\\
 &\le O(n\log d/d)=o(n/\sqrt d).
 \end{aligned}
\]
这一步包括所有已占中心。由 $g_d$ 的凸性、正则二部图的双边求和恒等式及 (S)，
\[
 \begin{aligned}
 \sum_{y\in W}a_y
 &\le \sum_{y\in W}g_d((Pa)_y)+o(n/\sqrt d)\\
 &\le \sum_{y\in W}(P g_d(a))_y+o(n/\sqrt d)\\
 &=\sum_{x\in U}g_d(a_x)+o(n/\sqrt d)
  =\sum_{x\in U}g_d(t_x)+o(n/\sqrt d).
 \end{aligned}
\]
最后一步用 $g_d$ 在整个非负半轴上的 Lipschitz 常数至多 $c_d$。由 (T)、(U)、$L=p+O(p^2)$、$np^2=o(pn/\sqrt d)$，
\[
 \mathcal F(\nu)\le p\sum_{x\in U}\psi_d(t_x)+o(pn/\sqrt d).
 \tag{V}
\]

### 6.3 同参数下的试验律下界

在 $U$ 上独立地以概率 $pu_d$ 占据各点，再给定它们，在 $W$ 的可用位上独立地以概率 $p$ 占据。这个试验律的自由能不超过 $\log Z$。任一 $W$ 中顶点可用的概率为 $(1-pu_d)^d$，故
\[
 \log Z\ \ge\ \frac n2\big[b_p(u_d)+L(1-pu_d)^d\big].
\]
对全部 $z\in[0,1]$，由 $-(1-pz)\log(1-pz)=pz+O(p^2)$，
\[
 b_p(z)=p\phi(z)+O(p^2),\qquad
 d\log(1-pz)=-dLz+O(dp^2).
\]
这里 $dp^2=O(p)$，因此 $(1-pz)^d=g_d(z)+O(p)$。结合 (Q) 得
\[
 \log Z\ge \frac{pn}{2}m_d-O(p^2n).
 \tag{W}
\]
两侧所用的变分函数完全相同，故在相减时不发生极限参数替换的误差。

### 6.4 排除内部点

因 $\mathcal F(\nu)=\log Z-D$ 且 $D=o(n/d^2)$，由 (V)、(W)，对每个奇偶侧 $U$ 均有
\[
 0\le\sum_{x\in U}(m_d-\psi_d(t_x))=o(n/\sqrt d).
\]
用 (R) 可知，对每个固定 $\delta>0$，满足 $\operatorname{dist}(t_x,\{\ell,u\})\ge\delta$ 的点数为 $o(n/\sqrt d)$。再用 (S) 排除 $|t_x-a_x|\ge\delta$ 的点，得到任意固定 $\gamma>0$ 下的结论
\[
 \big|\{v:\operatorname{dist}(a_v,\{\ell,u\})>\gamma\}\big|
              =o(n/\sqrt d).
 \tag{X}
\]

### 6.5 从同端点边到几何矛盾

把 $\gamma$ 选得不大于第 4 节中的固定半径，并保持两个端点邻域不相交。令
\[
 H=\{v:|a_v-u|\le\gamma\},\quad
 B=\{v:|a_v-\ell|\le\gamma\},\quad
 M=V\setminus(H\cup B).
\]
由 (B)、(X)，记 $e(S)$ 为两端均在 $S$ 的边数，则
\[
 e(H)=o(n),\qquad e(B)=o(n),\qquad |M|=o(n/\sqrt d).
\]
因 $e(B\cup M)\le e(B)+d|M|$，利用正则性得
\[
 |H|-\frac n2=\frac{e(H)-e(B\cup M)}d\ge -o(n/\sqrt d).
 \tag{Y}
\]
这正是内部点只需控制到 $o(n/\sqrt d)$ 的原因。

若 $H$ 的两侧各含至少 $\kappa n$ 个顶点，其中 $\kappa>0$ 固定，则 (Y) 与 $e(H)=o(n)$ 冲突。具体地，令 $A=H\cap E$，$W_0=H\cap O$，$k_y=|N(y)\cap A|$，$b=2|A|/n$。由于
\[
 \sum_{y\in W_0}k_y=o(n),\qquad
 \sum_{y\in O}k_y=d|A|,
\]
有 $|A|\le n/2-|W_0|+o(n/d)$，故 $b$ 远离零和一。对每个坐标方向，将偶侧删去该坐标并视为 $(d-1)$ 维立方体。奇点 $y$ 沿该方向所匹配的偶点若不在 $A$ 中，则它在较小立方体里有恰好 $k_y$ 个邻点属于 $A$。对英文稿第 4 节的一侧平方根边界不等式 (3) 沿各方向平均，得到
\[
 \begin{aligned}
 \frac{2n}{\pi}b(1-b)
 &\le \sum_{y\in O}(1-k_y/d)\sqrt{k_y}\\
 &\le\sum_{y\in W_0}k_y+
 \sqrt d\left(\frac n2-|H|+\frac1d\sum_{y\in W_0}k_y\right)=o(n).
 \end{aligned}
\]
左侧是 $\Omega(n)$，矛盾。因而在目前的低相对熵与单记录假设下，$H$ 的两侧人数较小者必须为 $o(n)$。

### 6.6 对平衡事件的推论

固定 $\theta>\ell(c)/2$ 和 $c>e$，再把 $\gamma$ 缩小到 $\ell+\gamma<2\theta$。若 $\nu$ 还集中于 $\min(|X\cap E|,|X\cap O|)>\theta pn$，则由 (S) 和 (X)，每一侧 $U$ 都有
\[
 \theta n\le\sum_{x\in U}t_x
 \le (\ell+\gamma)n/2+|H\cap U|+|M|+o(n/\sqrt d).
\]
这将迫使 $|H\cap U|\ge\kappa n$，其中 $\kappa>0$ 固定，违反第 6.5 节。因此不存在概率为 $\exp(-o(n/d^2))$ 的这种平衡事件序列，否则选取第 1 节所述最大记录就会产生这样的 $\nu$。

等价地，在固定 $c>e$ 且 $\theta>\ell(c)/2$ 时，存在 $\xi,\delta_0>0$ 及 $d_0$，使 $d\ge d_0$ 且 $|d\lambda-c|<\delta_0$ 时，
\[
 \mu(\mathrm{Bal}_\theta)\le \exp(-\xi n/d^2).
\]
若不存在这些常数，取 $\xi=\delta_0=1/j$、$d_0=j$ 所得到的反例序列正是刚排除的情形。这一推论依赖阈值的严格不等式，没有处理临界等号或匹配概率下界。
