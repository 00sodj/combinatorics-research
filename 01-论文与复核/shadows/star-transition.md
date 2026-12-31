# The star threshold at fixed shadow depth

Research note · 28 December 2026. This is a written proof, without external peer review or formal verification. See the finite transition theorem in [the Chinese paper](../main/deep-shadows-cn.pdf) and the general reduction in [the one-depth paper](shadow-all.pdf). Here \(T\ge1\) is fixed, \(n=2R+T\) and \(1\le k\le R\). All constants in asymptotic estimates may depend on \(T\) and on the indicated compact intervals. The proof only uses the explicit majority candidates. The theorem reducing the full extremal problem to these candidates then transfers the comparison to all intersecting families.

## 1. The transition formula

Write \(V_j=|\mathcal H_j|-|\partial^k\mathcal H_j|\), where the majority block of \(\mathcal H_j\) has size \(2j-1\). Put
\[
 h=\frac{k^2}{R},\quad q=\frac{Tk e^h}{R},\quad
 x_j=\frac{k^2}{j}-h,\quad \tau=\frac hR,\quad
 \varepsilon=e^{-h},\quad A=\frac18+\frac{T(T+3)}4 .
\]
Use
\[
 f(x)=\sqrt{\pi x}\operatorname{erfc}\sqrt x,\qquad
 g(x)=e^{-x},\qquad u(x)=\frac{\sqrt{\pi x}}2,\qquad
 L(x)=g(x)-f(x).
\]
The unique maximizer \(x_0\) of \(f\) satisfies \(f(x_0)=2x_0e^{-x_0}\). In fact \(f'=f/(2x)-g\), and
\[
 \frac{f(x)}{xg(x)}=\int_0^\infty\frac{e^{-v}}{\sqrt{x(x+v)}}\,dv
\]
decreases strictly from infinity to zero. Since \(f/g<1\), we have \(0<x_0<1/2\). Also \(f''(x_0)=-g(x_0)(1-x_0)/x_0<0\).

Set
\[
 C=f(x_0),\quad b=\frac{1-2x_0}{2x_0},\quad u_0=u(x_0),\quad
 B=(T-2A)b+\frac{A}{3x_0}+\frac{T^2}{4(1-x_0)}-\frac{T^2b^2}{2}.
\]
Thus \(L(x_0)=Cb\). Numerically \(x_0=0.282595248300537\ldots,\ C=0.426054634542299\ldots,\ b=0.769314958432192\ldots\).

**Fixed-depth result.** For \(k\to\infty\) let \(H=W(Ck/T)>0\), equivalently \(He^H=Ck/T\), and put
\[
 \boxed{\displaystyle
 \mathcal R(k)=\frac{k^2}{H}
 -\frac{k(u_0+THb)}{H(H+1)}
 +\frac{H}{H+1}\left(\frac H6-B\right).}
 \tag{1}
\]
For some constant \(D_T\) and all sufficiently large \(k\), the star strictly beats every other candidate for \(k\le R<\mathcal R(k)-D_T/H\). It loses to a candidate for \(R>\mathcal R(k)+D_T/H\). The window has length \(o(1)\), so it contains at most one integer. Consequently the \(R\) for which the star is optimal, ties included, form an initial interval of integers starting at \(k\). Its last integer is \(\lfloor\mathcal R(k)+O_T(1/H)\rfloor\). The error belongs **inside** the floor.

**Uniform expansion.** When \(q\) and \(x=x_j\) range in compact intervals in \((0,\infty)\), set
\[
 Y_j=\sqrt{\pi x_j}\,\frac{2R}{Tk}\,
       \frac{V_j-V_1}{\binom nR}.
\]
Then
\[
 \boxed{\displaystyle
 Y_j=\left(1-\frac{h^2}{6R}\right)\frac{f(x)}q-1+
       \frac{u(x)}k+\varepsilon L(x)+\tau M(x,q)+O_T(R^{-1}),}
 \tag{2}
\]
where
\[
 M(x,q)=
 \frac{f(x)/4-(x+1)g(x)/2+(T-2A)L(x)}q
 +\frac{1/4+A/3}{x}.
 \tag{3}
\]
In particular the proposed \(+1/(2k)\) in the formula before multiplication by \(\sqrt{\pi x}\) comes from excluding the index zero. The weaker \(O_T(h^2/R)\) remainder is sharp before inclusion of the displayed \(-h^2 f(x)/(6Rq)\) term. The two discrete endpoint corrections in (3), \(-g/(2q)\) and \(1/(4x)\), cancel at \((x_0,C)\). The gain from optimizing over \(x\) at order \(\tau\) does not vanish.

## 2. Exact increments, monotonicity and compact localization

Write \(w_i=R-i\), \(r_i=\binom{2i}{i-k}/\binom{2i}i\), with \(r_i=0\) for \(i<k\), and
\[
 p_i=\frac{T}{2w_i+T}
   \frac{\binom{2w_i+T}{w_i}\binom{2i}i}{2\binom nR},
 \qquad
 \ell_i=\left(1+\frac ki+\frac{2kw_i}{Ti}\right)r_i .
\]
The exact increment is \((V_{i+1}-V_i)/\binom nR=p_i(\ell_i-1)\). Indeed, passing from block \(2i-1\) to block \(2i+1\), the depth-\(k\) sets lost have \(i-k\) old block points and neither new point. Those gained have \(i-k-1\) old block points and both new points. Subtract the corresponding count at \(k=0\) with the sign appropriate for \(V_i\).

For fixed \(R\), \(V_j-V_1\) is nonincreasing in \(k\). Beyond the fixed membership difference, the advantage over the star is exactly the number of \((R-k)\)-sets with at least \(R-j+1\) points outside the majority block. This is an upward-closed event. If \(a_s\) counts these \(s\)-sets, then \(a_{s+1}\ge(n-s)a_s/(s+1)\) by counting inclusions, with factor strictly greater than one for \(s\le R-1\).

For \(i\ge k\) the midpoint product gives
\[
 r_i=\prod_{s=1}^k
 \frac{1-(s-1/2)/(i+1/2)}{1+(s-1/2)/(i+1/2)}
 \le e^{-k^2/(i+1/2)}\le \sqrt e\,e^{-h-x_i}.
 \tag{4}
\]
Thus \(\ell_i\le2\sqrt e\,e^{-x_i}(\varepsilon+x_i/q)\). If \(q\) is in a positive compact interval then \(h\to\infty\), \(h=O(\log R)\) and \(\varepsilon=T\sqrt\tau/q\). For small fixed \(a>0\) and large fixed \(d\), the increments are therefore negative outside \(a\le x_i\le d\). Choose these constants so that \(a<x_0<d\). The sequence \(x_i\) decreases. All candidates at \(x_j>d\), other than the star itself, lose. Beyond the first crossing of \(a\) all increments are negative. The first crossing still has \(x_j\ge a/2\) for large \(R\), since the step size there is \(O(h/R)\). It suffices to test \(K=[a/2,d]\), where normalization by \(\sqrt{\pi x_j}\) is harmless for the sign. This argument handles \(j=R\) without multiplying its score by zero.

## 3. Proof of the expansion

Use the continuous variable \(t\in(0,j]\) and the substitution
\[
 y=\frac{k^2}t-h,\qquad
 D(t)=\left(1-\frac tR\right)^{-3/2},\qquad
 G(t)=\frac{D(t)}{2k\sqrt{\pi t}},\qquad
 P(y)=\frac1{2\sqrt\pi\,y^{3/2}}.
\]
Then \(G(t)=-P(y)y'(t)\). Let \(m=\lceil R/10\rceil\). On \([m,j]\) the variable \(y\) ranges from \(x=x_j\) to \(y_m=9h+O(h/R)\).

**A summation rule.** For \(Z\) with \(Z,Z',Z''\) uniformly bounded on \(y\ge\min K\), put \(J(t)=G(t)Z(y(t))\). Since \(y^{(s)}=O_s(h/R^s)\) for \(s=1,2,3\), one has \(J''=O_K(\tau^3)\). The composite trapezoidal error is \(O(R\tau^3)=O(R^{-1})\). Also \(J(m)=O(\tau h^{-3/2})=O(R^{-1})\), and \(J(j)=\tau P(x)Z(x)+O_K(R^{-1})\) because \(-y'(j)=\tau(1+x/h)^2\). Therefore
\[
 \sum_{i=m}^{j-1} G(i)Z(x_i)
  =\int_x^{y_m}P(y)Z(y)\,dy
      -\frac{\tau}{2}P(x)Z(x)+O_K(R^{-1}).
 \tag{5}
\]
This also gives \(\sum_{i=m}^{j-1}G(i)=O_K(1)\). In exponentially decaying terms with a fixed polynomial factor the upper limit may be replaced by infinity at an error \(o(R^{-1})\). For the term \(Z(y)=\tau/y\), the same replacement costs \(O(\tau h^{-3/2})=O(R^{-1})\).

### 3.1 The membership part

Let \(a_i=2Rp_i/(Tk)\), \(c_i=4^{-i}\binom{2i}i\), and \(d_v=2^{-2v-T}\binom{2v+T}v\). The identity
\[
 d_v=c_v\prod_{s=1}^T\frac{1+s/(2v)}{1+s/v}
\]
and Stirling's formula show that
\[
 d_v=(\pi v)^{-1/2}
 \left(1-\frac{1/8+T(T+1)/4}{v}+O_T(v^{-2})\right).
\]
Because \(a_i=R c_i d_{w_i}/[2k(w_i+T/2)d_R]\), this yields
\[
 a_i=\frac{c_iD(i)}{2k}
     \left(1-\frac{A\tau}{x_i}+O_T(R^{-1})\right),
 \qquad 1\le i<j.
 \tag{6}
\]
Here \(1/w_i=1/R+\tau/x_i\), and \(1/w_i^2=O_K(\tau^2)=O_K(R^{-1})\). For \(i\ge m\) replace \(c_i\) by \((\pi i)^{-1/2}\) with relative error \(O(1/R)\).

For the lower endpoint, the elementary identity
\(\sum_{i=0}^{v-1}c_i=2v c_v\) gives
\(\sum_{0\le i<t}c_i=2\sqrt{t/\pi}+O((1+t)^{-1/2})\) for \(t>0\). Partial summation with \(D(t)\), whose derivative on \([0,m]\) is \(O(1/R)\), yields
\[
 \sum_{i=1}^{m-1}a_i=\int_0^m G(t)\,dt-\frac1{2k}+O_T(R^{-1}).
\]
Indeed the discrepancy in the unscaled sum is \(O(R^{-1/2})\), the coefficient \(\tau/x_i\) is \(O(1/R)\) here, and the excluded term \(i=0\) has value exactly 1 in the unscaled sum.

Use (5) on the remaining range. The combined leading integral is \(\int_x^\infty P(y)\,dy=1/\sqrt{\pi x}\). The integral with \(1/y\) is \(1/(3\sqrt\pi\,x^{3/2})\). Thus
\[
 \sum_{i<j}a_i
 =\frac{1}{\sqrt{\pi x}}-\frac1{2k}
    -\frac{\tau}{\sqrt\pi\,x^{3/2}}\left(\frac14+\frac A3\right)
       +O_T(R^{-1}).
 \tag{7}
\]

### 3.2 The saved shadow

For \(i<m\), (4) gives \(r_i\le\sqrt e\,e^{-10h}\). The estimate \(\sum_{i<m}a_i\ell_i=O_T(R e^{-10h})=o(R^{-1})\) follows from (6), \(c_i=O(i^{-1/2})\), and \(1+k/i+2kw_i/(Ti)=O_T(kR/i)\).

For \(i\ge m\), expand the logarithm of the product in (4) through the cubic term. Using \(\sum_{s=1}^k(s-1/2)^3=(2k^4-k^2)/8\), one gets
\[
\begin{aligned}
 \log r_i
 &= -\frac{k^2}{i+1/2}
  -\frac{2k^4-k^2}{12(i+1/2)^3}+O(k^6/R^5)\\
 &= -h-x_i-\frac{h^2}{6R}+\frac{\tau}{2}(1-x_i)
             +O\big((1+x_i^2)/R\big).
\end{aligned}
 \tag{8}
\]
In the second line use \(i^{-1}=(h+x_i)/k^2\) and \(x_i\le9h\). Exponentiating preserves the last error order because \(h^4/R^2=o(1/R)\).

Now use \(e^{-h}(2kw_i/(Ti))=2x_i/q\) and \(e^{-h}k/i=T(h+x_i)/(qR)\). Combining (6) and (8) gives, with \(y=x_i\),
\[
 a_i\ell_i
 = G(i)e^{-y}\left[
 \left(1-\frac{h^2}{6R}\right)\frac{2y}q
 +\varepsilon+\frac{\tau}q\big(y(1-y)-2A+T\big)
 +O_T\big((1+y^3)/R\big)\right].
 \tag{9}
\]
The error sums to \(O_T(1/R)\) by (5) and boundedness of \(e^{-y}(1+y^3)\). In applying the boundary term of (5), only \(2ye^{-y}/q\) matters up to \(O(1/R)\). Its contribution is \(-\tau g(x)/(2q\sqrt{\pi x})\).

For the three integrals needed in (9), integration by parts gives
\[
\begin{aligned}
 \sqrt{\pi x}\int_x^\infty 2y P(y)e^{-y}\,dy&=f(x),\\
 \sqrt{\pi x}\int_x^\infty P(y)e^{-y}\,dy&=L(x),\\
 \sqrt{\pi x}\int_x^\infty y(1-y) P(y)e^{-y}\,dy
      &=f(x)/4-xg(x)/2 .
\end{aligned}
\]
Subtract (7) from the sum of (9) and multiply by \(\sqrt{\pi x}\). This proves (2) and (3).

## 4. Optimizing on the grid

Let \(\mathcal Y=\max_{j:x_j\in K}Y_j\). By Section 2 its sign suffices. Define
\[
 D(q)=M(x_0,q)+\frac{T^2g(x_0)x_0}{2q(1-x_0)}.
\]
Then
\[
 \mathcal Y=
 \frac Cq-1+\frac{u_0}k+\varepsilon Cb
 -\frac{h^2 C}{6Rq}+\tau D(q)+O_T(1/R),
 \qquad
 D(C)=B+\frac{T^2b^2}{2}.
 \tag{10}
\]
To see this, first optimize the smooth expression on the right of (2), omitting its remainder. All maximizers lie near \(x_0\) by the strict maximum of \(f\). Its second derivative is bounded above by a negative constant on a fixed small neighborhood of \(x_0\), uniformly for large parameters. The first derivative at \(x_0\) is \(O_T(\varepsilon)\), so the continuous maximum occurs at \(x_0+O_T(\varepsilon)\).

For \(d=O_T(\varepsilon)\), the change from \(x_0\) to \(x_0+d\) equals
\[
 \frac{f''(x_0)}{2q}d^2+\varepsilon L'(x_0)d+O_T(R^{-1}).
\]
This follows from \(\varepsilon^3=o(R^{-1})\), \(\varepsilon/k=O_T(R^{-1})\), and \(h^2\varepsilon^2/R=o(R^{-1})\). The quadratic has maximizing displacement \(-T h x_0/[k(1-x_0)]\), and the increase is
\[
 -\frac{q\varepsilon^2L'(x_0)^2}{2f''(x_0)}
 =\tau\,\frac{T^2g(x_0)x_0}{2q(1-x_0)}.
\]
Rounding the smooth maximizer to a nearby grid point costs only \(O_T(\tau^2)\), since the mesh there is \(O(\tau)\) and the second derivative is bounded. The uniform remainder of (2) costs \(O_T(R^{-1})\) on either side of the maximum. Finally \(g(x_0)=C/(2x_0)\) makes
\[
 M(x_0,C)=(T-2A)b+A/(3x_0).
\]
This proves (10).

## 5. Inversion for a fixed integer depth

Let \(k\) tend to infinity, with \(R\ge k\) an integer. It suffices to consider \(C/2\le q\le2C\). Indeed, for every large \(R\) one may choose integer depths at which \(q\) tends to \(3C/4\) and \(3C/2\), by rounding the real solutions. The real solutions are of order \(\sqrt{R\log R}\), and changing them by one changes \(q\) by a relative \(o(1)\). At the former depth the star loses, and at the latter it wins strictly, by (10). Monotonicity in \(k\) gives the same conclusions at \(q\le C/2\) and \(q\ge2C\), respectively.

For the remaining parameters take
\[
 H=W(Ck/T),\quad \delta=h-H,\quad d=1+1/H.
\]
Exactly \(q/C=e^\delta(1+\delta/H)\), so \(\delta=O(1)\). Equation (10) has the sign of \(-\delta\) when \(|\delta|>D H/k\) for some large fixed constant \(D\). This follows from \(C/q-1\) having derivative bounded away from zero in absolute value, and the remaining terms being \(O_T(H/k)\).

In \(|\delta|\le D H/k\), write
\[
\begin{aligned}
 C/q-1&=-d\delta+\delta^2/2+O_T(H/k^2),\\
 \varepsilon C b&=(THb/k)(1-\delta)+O_T(H/k^2),\\
 -h^2 C/(6Rq)+\tau D(q)
   &=\frac{H^2}{k^2}\big[-H/6+D(C)\big]+O_T(H/k^2).
\end{aligned}
\]
For instance, the difference between the exact quadratic coefficient of \(C/q-1\) and \(1/2\) is \(O(1/H)\), giving the stated error. Increasing powers of \(H=O(\log k)\) are absorbed by any extra factor \(1/k\).

Consequently, with
\[
 \delta_*=\frac{u_0+THb}{kd}
    +\frac{H^2}{k^2d}\left(-\frac H6+B\right),
\]
we have
\[
 \mathcal Y=-d(\delta-\delta_*)
   +\frac12(\delta-THb/k)^2+O_T(H/k^2).
 \tag{11}
\]
The displayed quadratic is strictly decreasing in this range with derivative below \(-1/2\). Its value at \(\delta_*\) is \(O_T(1/k^2)\), since \(\delta_*-THb/k=O_T(1/k)\). Thus the sign agrees with \(\delta_*-\delta\) outside a window of radius \(O_T(H/k^2)\) about \(\delta_*\).

Now \(R=k^2/(H+\delta)\) is decreasing in \(\delta\), with derivative of order \(k^2/H^2\) in absolute value. This converts the uncertainty into \(O_T(1/H)\). Expanding the reciprocal at \(\delta_*\) gives
\[
 \frac{k^2}{H+\delta_*}
  =\frac{k^2}{H}-\frac{k(u_0+THb)}{H(H+1)}
    +\frac H{H+1}\left(\frac H6-B\right)+O_T(1/H).
\]
The quadratic remainder in the reciprocal is itself \(O_T(1/H)\). This proves (1), including the direction of both comparisons. No exact monotonicity theorem in \(R\) is needed.

## 6. Conversely, the threshold in depth at fixed order

For fixed \(R\to\infty\) define
\[
 k_*=\sqrt{R W(2C^2R/T^2)/2},\quad H_*=k_*^2/R,\quad
 D_*=1+2H_*,\quad
 t_0=\frac{u_0+TH_*b}{D_*}.
\]
Thus \(q(k_*)=C\). On integer depths \(k=k_*+t\) with bounded \(t\), equation (10) gives
\[
 \mathcal Y=
 \frac{u_0+TH_*b-D_*t}{k_*}
 +\frac{H_*^2}{k_*^2}
       \left(-H_*/6+B+2(t-Tb/2)^2\right)+O_T(R^{-1}).
 \tag{12}
\]
Indeed \(C/q-1=-D_*t/k_*+2H_*^2t^2/k_*^2+O_T(1/R)\), while
\(\varepsilon Cb=(TH_*b/k_*)(1-2H_*t/k_*)+O_T(1/R)\). The bounded interval in \(t\) may be taken large enough to exhibit both signs at its ends. Monotonicity in \(k\) does the rest.

As \(t_0-Tb/2=O_T(1/H_*)\), the first integer depth for which the star is optimal is
\[
 \boxed{\displaystyle
 \left\lceil k_*+t_0+\frac{H_*^2}{k_*D_*}
                      \left(-\frac{H_*}6+B\right)+O_T(1/k_*)\right\rceil .}
 \tag{13}
\]
This is a sign comparison at integer depths with the uncertainty **inside** the ceiling. The weaker location \(k_*+Tb/2+O_T(1/H_*)\) follows immediately.

For a real-valued threshold it matters how one interpolates. At the weaker accuracy, linear interpolation of each individual score difference before maximizing gives the same location. In contrast, first maximizing over all \(j\ge2\) and then interpolating that maximum may alter a putative zero by order one. Beyond the transition, the almost-star indexed by \(j=2\) has standardized difference of order \(-1/k\) before multiplication by \(\sqrt{\pi x_j}\), whereas a genuinely critical competitor may already have fallen by order \(h/k\). Equation (13) avoids reliance on any interpolation convention.

## 7. Independent numerical checks

The script audit_star.py uses only Python's standard library. Run it next to this note with Python 3.10 or newer. It has no dependency on any manuscript script.

- It checks the exact adjacent difference identity in 85,280 cases, using ordinary integer binomial coefficients and direct majority counts.
- For larger orders it computes the two hypergeometric tails independently of the expansion and the increment recurrence. With \(w=R-j\) and \(Y_s\) the number of points outside the block in a uniform \(s\)-subset, the normalized difference before scaling is
\[
 \Pr(Y_R\le w)-R/n+\frac{\binom n{R-k}}{\binom nR}\Pr(Y_{R-k}>w).
\]
  The program starts the hypergeometric weights at a mode and sums both tails by adjacent probability ratios in 55-digit decimal arithmetic. Nine small instances agree with exact integer counts to absolute error below \(10^{-38}\).
- The printed values headed “scaled errors” are \(R\) times the discrepancy in (2), evaluated at grid points nearest \(x=1/8,1/2,1\). For \(T=1,2,5\) and \(k=10^2,10^3,10^4,10^5\), all 36 magnitudes were below 5. The column “R-location” is a diagnostic using the single test point displaced as in Section 4 and a local slope approximation. It indicates bounded errors after scaling by \(H\).
- These decimal checks are for error detection. The proof of (1)–(13) is analytic.
