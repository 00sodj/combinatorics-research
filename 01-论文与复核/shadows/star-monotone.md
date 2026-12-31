# Two exact rank comparisons for majority blocks

Internal proof record. This combines the fixed-index comparison with the Catalan overlap argument. All inequalities apply to arbitrary integers \(T\ge1\) and \(1\le k\le R\), subject to the trivial endpoint notes below.

Write \(n=2R+T\), \(b=R-k\), and
\[
 A_j=|\mathcal H_1|-|\mathcal H_j|,\qquad
 S_j=\binom nb-|\partial^k\mathcal H_j|,\qquad
 V_j-V_1=S_j-A_j .
\]
Let \(w_i=R-i\),
\[
 c_i=4^{-i}\binom{2i}i,\qquad
 d_T(w)=4^{-w}\frac{T}{2w+T}\binom{2w+T}w,\qquad d_i=d_1(i)=c_i/(i+1).
\]
For \(i\ge1\) put
\[
 u_i=\frac{\binom{2i}{i-k}}{\binom{2i}i},\qquad
 \ell_i=\left(1+\frac ki+\frac{2kw_i}{Ti}\right)u_i.
\]
Binomial coefficients with an illegal lower argument are zero. The adjacent differences give
\[
 \frac{2A_j}{4^R}=\sum_{i=1}^{j-1}c_i d_T(w_i),\qquad
 \frac{2(S_j-A_j)}{4^R}=\sum_{i=1}^{j-1}c_i d_T(w_i)(\ell_i-1).
 \tag{1}
\]
In particular \(A_j>0\) for \(j>1\). For \(w=R-j\), the saved sets contain at least \(w+1\) outside points, whence
\[
 S_j=\sum_{s\ge w+1}\binom{2w+T+1}s\binom{2j-1}{b-s}.
 \tag{2}
\]

A prime denotes parameters at \(R'=R+1\), with the same \(T\). The two claims are as follows.

- With \(k'=k\), if some \(j>1\) ties or beats the star at \(R\), then a block strictly beats the star at \(R+1\).
- With \(b'=b\), so \(k'=k+1\), if the star is optimal at \(R\), then it is the unique optimal block at \(R+1\).

## 1. Keeping the depth fixed

For \(k=1\) and \(R\ge2\), \(\ell_1=1+(R-1)/T>1\), so the first claim is immediate. For \(R=1\) it is vacuous. Now take \(k\ge2\), and let \(j>1\) be the smallest index with \(S_j\ge A_j\). The last summand of (1) is strictly positive, since the first is negative and the preceding nontrivial partial sums are negative.

### The same block at the next rank

Set \(\beta=T(k-1)/2\) and
\[
 r_T(w)=\frac{d_T(w+1)}{d_T(w)}
       =\frac{(2w+T)(2w+T+1)}{4(w+1)(w+T+1)} .
\]
The \(i\)-th summand in (1) changes only by replacing \(w_i\) with \(w_i+1\). When \(i\ge k\), the factor \(\ell_i-1\) is a positive multiple of \(w_i-B_i\), with
\[
 B_i=\frac{T}{2k}\left(\frac{i}{u_i}-i-k\right)\ge\beta.
\]
Indeed \(1/u_i=\prod_{s=1}^k(1+(2s-1)/(i-s+1))\ge1+k^2/i\).

Put \(\gamma_i=\max_{1\le s\le i}r_T(w_s)\), which is nondecreasing in \(i\). Every nonpositive summand at \(R\) transforms to at least \(\gamma_i\) times its old value, since the linear factor only increases and \(r_T(w_i)\le\gamma_i\). This remains true for \(i<k\) when that factor is constantly \(-1\).

A positive summand grows by a factor at least \(r_T(w_i)(1+1/(w_i-\beta))\). For \(v\ge w\),
\[
 \frac{r_{T+1}(w)}{r_T(w)}
 =1+\frac{T+2}{(2w+T)(w+T+2)}
\]
decreases in \(w\). Consequently
\[
 \frac{r_T(v)}{r_T(w)}-1
 \le\frac{r_1(v)}{r_1(w)}-1
 =\frac{3(v-w)}{(v+2)(2w+1)} .
 \tag{3}
\]
If \(j\le 2R/3\), then \(w=w_i>R/3\) for \(i<j\), and for \(w<v<R\) the right side is less than \(1/w\). Alternatively, for every \(0<w<v<R\),
\[
 w-\frac{(v+2)(2w+1)}{3(v-w)}
 < v\frac{z(1-3z)}{3(1-z)}
 \le v(1-\sqrt{2/3})^2<R/29,\qquad z=w/v .
\]
The maximum in the middle follows by differentiation. Thus if either \(j\le2R/3\) or \(\beta\ge R/29\), each positive summand grows by a factor strictly exceeding \(\gamma_i\). The case \(v=w\) is immediate.

Write \(z_i\) for the old summands and \(Z_s=\sum_{i=1}^s z_i\). We have \(Z_s<0\) for \(1\le s<j-1\) and \(Z_{j-1}\ge0\). The new sum is strictly greater than
\[
 \sum_{i<j}\gamma_i z_i
 =\gamma_{j-1} Z_{j-1}
    +\sum_{s=1}^{j-2}(\gamma_s-\gamma_{s+1})Z_s\ge0.
\]
This proves the first claim in both of the stated cases.

### When the star already has negative score

It remains to treat \(j>2R/3\) and \(T(k-1)<2R/29\). If \(R\ge2k^2\), then \(Tk<4R/29\) and \(k-1<2R/29\), giving
\[
 \log\frac{\binom nR}{\binom n{R-k}}
 \le\frac{Tk+k^2}{R-k+1}
 <\frac{1/2+4/29}{1-2/29}
 =\frac{37}{54}<\frac{56}{81}<\log 2 .
\]
The first inequality follows by expanding the product and using \(\log(1+x)\le x\). The last one uses the first two terms of \(2\operatorname{arctanh}(1/3)\). Thus \(V_1<0\), whereas \(V_R=\binom{2R-1}R-\binom{2R-1}{R-k}\ge0\). The same numerical conditions continue to hold at \(R+1\), proving strict loss there.

### Increasing the block index

We are left with
\[
 j>2R/3,\qquad T(k-1)<2R/29,\qquad R<2k^2 .
 \tag{4}
\]
Then \(k\ge7\), since \(29(k-1)<4k^2\) fails for \(2\le k\le6\), and so \(R>87\). Moreover
\[
 \frac{T(T+1)}R<
 \frac{8k^2}{29^2(k-1)^2}+\frac{2}{29(k-1)}
 \le \frac{8\cdot49}{29^2\cdot36}+\frac{2}{29\cdot6}<\frac1{36}.
 \tag{5}
\]

Compare \(j+1\) at \(R+1\) to \(j\) at \(R\). As \(S_j\ge A_j>0\), we have \(j\ge k+1\) by (2). For a nonzero summand there, \(r=b-s\) lies in \([0,j-k-1]\). The corresponding new summand uses \(r+1\) points in the larger block. Thus
\[
 S'_{j+1}\ge
 \frac{(2j+1)2j}{(j-k)(j+k+1)}S_j>4 S_j .
 \tag{6}
\]
Indeed \((r+1)(2j-r)\) is increasing on the relevant range and \(2k(k+1)>j\).

As \(c_i-c_{i+1}=d_i/2\), (1) gives
\[
 \frac{A'_{j+1}}4-A_j
 =\frac{4^R}{4}
  \left(d_T(R)-\sum_{i=1}^{j-1} d_i d_T(R-i)\right).
 \tag{7}
\]
We show that the bracket is negative. Set \(J=\lceil 2R/3\rceil\), so \(j\ge J\). At \(i<J\) put \(w=R-i>R/3\). Direct cancellation gives
\[
 \frac{d_T(w)d_R}{d_w d_T(R)}
 =\prod_{s=1}^{T-1}
   \left(1-\frac{(s+2)i}{(w+s+1)(2R+s)}\right)
 \ge1-\frac{(T-1)(T+4)i}{4Rw}
 \ge1-\frac{i}{40R}.
 \tag{8}
\]
The last step uses \((T-1)(T+4)\le 6T(T+1)/5\), equivalent to \((T-4)(T-5)\ge0\) for integer \(T\), and (5). The empty product is 1.

Write \(S_0=\sum_{i=1}^{J-1}d_i d_{R-i}\). Since \(i d_i\le c_i\) and \(d_{R-i}<3c_{R-i}/R\) in this range, (8) gives
\[
 \frac{d_R}{d_T(R)}\sum_{i=1}^{j-1}d_i d_T(R-i)
 \ge S_0-\frac1{40R}\sum_{i<J}c_i d_{R-i}
 \ge S_0-\frac{3}{40R^2}.
 \tag{9}
\]
Here \(\sum_{i=0}^R c_i c_{R-i}=1\) by the binomial series. Also
\(\sum_{i=0}^R d_i d_{R-i}=4d_{R+1}\) by the Catalan recurrence. Reflecting the initial interval and counting the overlap gives
\[
 S_0=d_R\left(1-\frac3{R+2}\right)
      +\frac12\sum_{i=R-J+1}^{J-1}d_i d_{R-i}.
 \tag{10}
\]
The estimates \(1/(2\sqrt i)\le c_i\le1/\sqrt{3i+1}\) for \(i\ge1\) follow by induction from \(c_{i+1}/c_i=(2i+1)/(2i+2)\). In particular every summand in the overlap is at least \(2/(R+2)^3\), by the arithmetic-geometric mean inequality on \(i+1,R-i+1\). Since \(R\ge88\),
\[
 \frac12\sum_{i=R-J+1}^{J-1}d_i d_{R-i}
 \ge\left(\frac R6-\frac12\right)\frac{2}{(R+2)^3}
   >\frac{0.29}{R^2},\qquad
 \frac{3d_R}{R+2}<\frac{0.19}{R^2}.
\]
For the first inequality after scaling by \(R^2\), use
\((1-3/88)/(3(1+2/88)^3)>0.29\). For the second use \(\sqrt{3/88}<0.19\). The remaining loss in (9) is at most \(0.075/R^2\). Thus (9) exceeds \(d_R\), proving \(A'_{j+1}<4A_j\) by (7). Together with (6) this yields \(S'_{j+1}>A'_{j+1}\). All comparisons remain valid when the old challenger only tied the star.

## 2. Keeping the bottom rank fixed

Take \(k'=k+1\) and \(b'=b\). Suppose \(S_j\le A_j\) for every \(j\) at rank \(R\). Again compare \(j+1\) at \(R+1\) with \(j\) at \(R\). In this case the number \(r=b-s\) of selected block points in (2) is unchanged. Both saved counts vanish when \(j\le k\), covering the case \(j=1\) in particular. If \(j>k\), then
\[
 S'_{j+1}
 \le\frac{(2j+1)2j}{(j+k+2)(j+k+1)}S_j
 < 4\left(1-\frac1{2j}\right)S_j
 \quad \text{when }S_j>0.
 \tag{11}
\]
To see this, the ratio of block binomials is \((2j+1)2j/[(2j+1-r)(2j-r)]\), with \(r\le j-k-1\). The last inequality holds already for \(k=1\).

For \(2\le j\le R\), we claim \(A'_{j+1}>4(1-1/(2j))A_j\). By (7) this is equivalent to
\[
 \sum_{i=1}^{j-1} c_i\left(\frac1{i+1}-\frac1j\right)d_T(R-i)<d_T(R).
 \tag{12}
\]
Every coefficient is nonnegative, and the product identity in (8) gives \(d_T(w)/d_T(R)\le d_w/d_R\) for \(0\le w\le R\), without assumptions (4) or (5). After dividing by \(d_T(R)\), the sum is therefore bounded by the case \(T=1\). It increases weakly when \(j\) is replaced by \(R\).

Using \(\sum_{i=0}^R c_i d_{R-i}=(2R+1)d_R\), one sees that \(\sum_{i=1}^{R-1}c_i d_{R-i}=(R-1)d_R\). The first identity follows by multiplying the generating functions \((1-z)^{-1/2}\) and \(2(1-\sqrt{1-z})/z\). Now at \(T=1,\ j=R\) the left side of (12) is
\[
 \left(2-\frac{6}{R+2}-\frac{R-1}{R}\right)d_R
 =\left(1+\frac1R-\frac6{R+2}\right)d_R<d_R.
\]
This proves (12), and (11) then gives strict victory of the star over \(j+1\). If the saved counts vanish, positivity of \(A'_{j+1}\) gives the same result. This includes \(R=1\) directly.

