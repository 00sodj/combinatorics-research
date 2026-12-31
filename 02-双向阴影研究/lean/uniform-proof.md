# 均匀布尔立方体上的同时分配定理

令 \(S\) 为 \([r]\) 的均匀随机子集，\(f:2^{[r]}\to\{0,1\}\) 单调递增，且任意两个被接受的集合都相交。记 \(\theta=2\mathbb E f(S)\)。则存在同一组权重
\[
 c_i\ge0,\qquad \sum_{i=1}^r c_i=\theta,\qquad
 \sum_{i\in T}c_i\le2\left(\mathbb E f(S\cup T)-\mathbb E f(S)\right)
 \quad\text{对每个 }T\subseteq[r].
\]
这里 \(r\) 任意，\(r=0\) 也包含在内。

**形式化入口。** [Walsh.lean](Walsh.lean) 第 368–375 行 `UniformAllocation.uniform_allocation`。独立文件只依赖 Mathlib，坐标从 0 起。第 222–230 行给出接受规则及强制取值的定义。Lean 检查的是上面的均匀版本，未包括非均匀积测度或严格不等式。

## 权重的显式构造

设 \(h(S)=f(S)-f(S^c)\)。用 \(P_A g\) 表示保持 \(A\) 外坐标、在 \(A\) 内重新均匀抽样后 \(g\) 的条件均值。写 \(w(A)=\mathbb E[(P_Ah)^2]\)。按自然顺序令
\[
 c_i=w([i-1])-w([i]).
\]
这个顺序可任取，但确定后所有 \(T\) 共用同一向量。

交换两个独立均匀样本在 \(A\) 内的坐标，是样本对上的保测对合。由此可得 \(P_A\) 自伴、保持均值，且 \(P_AP_B=P_{A\cup B}\)。因此，若 \(A\subseteq C\)，则
\[
 w(A)-w(C)=\mathbb E[(P_Ah-P_Ch)^2]\ge0.
\]
把同一结论用于 \(h-P_Bh\)，便得到
\[
 w(C)-w(C\cup B)\le w(A)-w(A\cup B).
\]
取 \(C=[i-1]\)、\(A=T\cap[i-1]\)、\(B=\{i\}\)，对 \(i\in T\) 求和后右边依次抵消，故 \(\sum_{i\in T}c_i\le w(\varnothing)-w(T)\)。相交性给出 \(f(S)f(S^c)=0\)，故 \(w(\varnothing)=2\mathbb E f(S)\)。又因 \(\mathbb E h=0\)，有 \(w([r])=0\)。这证明非负性和总质量。对应第 90–218 行与第 282–304 行。

## 由条件均值控制强制收益

固定 \(T\) 外的坐标。写 \(a=P_Tf(S)\)、\(b=P_T(f\circ{\rm comp})(S)\)，其中 \({\rm comp}(S)=S^c\)。令 \(x=f(S\cup T)\)，\(y=f(S^c\cup T)\)。单调性和相交性分别给出
\[
 0\le a\le x,\qquad 0\le b\le y,\qquad a+b\le1.
\]
逐一检查 \(x,y\in\{0,1\}\) 即得 \(2(a+b)-(x+y)\le(a-b)^2\)。例如 \(x=0,y=1\) 时 \(a=0\)，差值就是 \((1-b)^2\)。取期望得到
\[
 4\mathbb E f(S)-2\mathbb E f(S\cup T)\le w(T).
\]
代回前一节即为所求。对应第 306–365 行。

## 复核

在使用 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的工程中，保留本篇文件和 [verify_walsh.py](verify_walsh.py) 相邻，执行 `lake env python verify_walsh.py`。脚本用 Python 标准库检查源码指纹，在临时目录编译、核对四项定理的公理依赖并执行 `leanchecker -v Walsh`。见 [完整重放记录](walsh-run.txt)。
