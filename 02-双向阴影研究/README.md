# 双向阴影的进一步研究

研究稿，2026 年 12 月 30 日。可在本地打开 [交互目录](index.html)，或直接读 [中文报告](双向阴影的进一步研究.pdf)。包内所有链接均以解压后的目录为准。英文稿中有些是同一证明的不同阶段，目录按问题分组。

## 我们解决到哪一步

从 2m 个点中选出一个由 m 元集组成的相交族 G。删 k 个点再添 l 个点，每种可得到的集合只计一次。比较对象 Hⱼ 要求前 2j−1 个点中至少取 j 个，另有空族 H₀。我们希望把概率分给这些对象，使其平均大小等于 |G|，而每一对 k、l 的平均结果数都不超过 G 的结果数。

**任意规模下的双向问题仍未解决。** 这些结论适用于中间层。其他参数的结果请以各篇定理的假设为准。

- **底集至多 44 个点，即 m ≤ 22，所有相交族都有共同权重。** 见[整数流综述](papers/native-flows.pdf)和[网络归约](papers/sign-flows.pdf)。Python 与 C 两个独立实现交叉核对了前 16 阶的 252 组位置对。到第 22 阶共覆盖 715 组。较早的[有限层证明](papers/extended-ranks.pdf)和[线性证书](papers/linear-certificates.pdf)保留作对照。
- 以 D 表示最大族的规模 C(2m,m)/2 减去 |G|。将第 22 阶的结果与[缺口定理](papers/small-deficit.pdf)相接，**任意 m 下，只要 D ≤ 636 就有解。** 对 m = 3z + e ≥ 23、0 ≤ e ≤ 2，充分条件为 D ≤ min(4095, (3 + e)·2^z − 4)。较早的[第 14 阶结果](papers/extended-ranks.pdf)与[三块定理](papers/three-blocks.pdf)合用到 159。m ≥ 32 时，[缺口定理](papers/small-deficit.pdf)将这一充分条件放宽到 D ≤ 4,095。 指数级缺口定理的[自足证明](papers/linear-bound.pdf)、[改进稿](papers/averaged-costs.pdf)和[再改进证明](papers/averaged-audit.md)依次给出线性系数 60,000,000、500,000 和 400,000。对任意正整数 ℓ，D < 2^ℓ 且 m ≥ 400,000 ℓ 时成立。系数只是充分条件。
- 当 m 和 D 都不受限制时，仍能用同一组权重处理[大多数有序深度对](papers/deep-band.pdf)。例如 m = 1,000 时，[四分之一深度的改进](papers/quarter-band.pdf)把覆盖数提高到 991,944，总数为 1,002,001。[单候选限制的精确阈值](papers/sharp-band.pdf)适用于 m ≥ 2,048 的符号规则。它的上界可通过取平均用于一般族，下界仅针对单候选限制。
- 若单调相交符号规则接受前缀 [q] 和后缀 [p,m]，二者重叠[两位](papers/adjacent-pivots.pdf)或[三位](papers/three-pivots.pdf)时，权重可全放在重叠位置和空族上。[重叠四位](papers/four-pivots.pdf)时，[改进判据](papers/four-pivots-142.pdf)保证 p 和 m+1−q 都至少为 142 就够。这个数是充分条件。
- 把底集分成两个奇数大小的部分。若任意两成员在左侧总有共同选中的点，在右侧总有共同漏掉的点，则一个非空标准族就够了。只要族不空且未达到最大规模，所有非零深度都有严格余量。见[双侧相交定理](papers/two-traces.pdf)和[路径证明](papers/path-join.pdf)。给定左侧没过半的成员数，还能[精确计算最小缺口](papers/trace-profile-notes.md)。另有[指定族的最优扩张与稳定性](papers/trace-stability.pdf)和[分块乘积的密度比较](papers/product-shadows.pdf)。左右区间各多看一步时，可用[两个相邻标准族](papers/adjacent-join.pdf)。
- 如果一条非空单调符号规则中，任意两个通过的词在 [1,s] 与 [s,m] 都有共同的正号，则一个非空候选 Hₛ 就够了。见[分界点定理](papers/join-theorem.pdf)、[带余量的第二证](papers/join-lifts.pdf)与[三时刻正弦不等式](papers/bridge-sine.pdf)。
- [八点例子](papers/first-obstruction.pdf)只少一个成员，仍需要两个非空标准族。两个各分 17/35，再给空族 1/35，可以同时满足全部 25 个比较。交互目录中能直接切换分配方案。如果限定为单调相交符号规则，观察[三个符号总能用一个候选，四个就可能需要混合](papers/four-observations.pdf)。
- [固定线性公式的障碍](papers/linear-gates.pdf)和[候选数的下界](papers/multiscale.pdf)限制的是求解方法。它们都没有否定允许权重随 G 自由选择的原命题。
- [任意六个前缀](papers/six-marks.pdf)适用于另一类限制，底集大小不限。这项证明需要有限证书。条件分布和偏置概率分别见 [conditioning](papers/conditioning.pdf) 与 [biased](papers/biased.pdf)。关于[任意坐标翻转的协方差界](papers/translated-covariance.pdf)可独立阅读。

第一期研究的是 Li 与 Wu 的单向极值问题。双向比较是本项目继续提出的问题，不能把两者的求解状态混同。相关文献及已有证明的链接在中文报告末页。所有文稿未经外部同行评审，不主张优先权。

## 怎样复核

在本文件所在目录中运行，使用 Python 3.10 或更新版本，保留默认断言。不要加 `-O` 或设置 `PYTHONOPTIMIZE`。以下步骤只需要 Python 标准库。任何一项出现非零退出码都应视为尚未完成。

```powershell
python -B integrity.py
python -B verify.py
```

第一条按 [SHA256SUMS.txt](SHA256SUMS.txt) 核对分发文件的字节内容。清单自身和额外生成的文件不参与哈希比较。第二条检查 34 个 Lean 源文件的摘要，再逐个运行 92 个 Python 检验程序。它会读取部分压缩整数证书，并重算前 16 阶的整数流。全程可能需要十几分钟或更久。完整输出在 [verification.txt](verification.txt)。

在 `checks/` 中可单独运行检查。下面这些命令只读现有文件，无需搜索候选或安装数值求解器。

```powershell
Set-Location -LiteralPath checks
python -B check_first.py
python -B check_six_independent.py
python -B check_extended.py 10 11 12 13 14
python -B check_moments.py 10 11 12 13 14
Set-Location -LiteralPath ..
```

- 两个有限层检查器分别逐词核对系数、使用单项式矩复算。它们读取相同的整数证书，独立验证所需等式。产生候选用过浮点优化，判断每份证书成立只用整数。
- 六个前缀的检验重新展开等价类。其余程序中有些只抽查例子、检验恒等式或复算常数。抽查范围和完整证明的区别见各篇文稿。
- `checks/` 中另有部分生成工具，可能依赖 NumPy 与 SciPy。联合检查不运行生成工具。若要重新生成证书，请在副本中操作，保留原有证书以便比对。
- 六位上集的偏置检验另用 C#。见 [运行命令](papers/biased-guide.md) 和 [完整枚举记录](checks/tv6-check.txt)。使用 .NET Framework 编译器，枚举了 7,828,354 个有标号单调布尔函数，核对 16,876,539 份整数流，遗漏数为零。

## 单独重算 44 点以内的整数流

[完整日志](checks/native-check.txt)与[覆盖范围检查](checks/check_native_log.py)可以快速比对覆盖范围。重新求流需要独立运行 C 程序，Python 联合检查不会代为执行。算术设计、舍入方向和精确复查见[第 6、7 节](papers/native-flows.pdf#page=6)。

在 `checks/` 中，使用支持 `__int128` 的编译器。以下是带有本机运行库的标准 Clang 的一组命令，Windows 可将程序名改为 `cut.exe` 与 `compact.exe`。

```sh
clang -O3 -std=c11 cut.c -o cut
./cut 1 21
clang -O3 -std=c11 compact.c -o compact
./compact 22 22
```

本机 Windows 检验也可使用 Lean 自带的 C 编译器及宏定义。

```powershell
leanc -O3 -std=c11 -DLEAN_CRT cut.c -o cut.exe
.\cut.exe 1 21
leanc -O3 -std=c11 -DLEAN_CRT compact.c -o compact.exe
.\compact.exe 22 22
```

第 22 阶开销较大。先用 `1 8` 快速确认环境，再选择完整范围。实际结论仅到 m = 22，程序可接收的数字上限不代表已完成的范围。所有位置对的最终记录都要求 `uncertified=0`，中途单个候选未过不等于问题出现反例。

## 重新编译形式证明

七组 Lean 检验分别验证单向问题、双向归约、稀疏归约、指定候选、独立公平符号、区间分配与[双侧相交的精确缺口](lean/trace-proof.md)。它们没有形式化全套研究结论。各组共用部分文件，`lean/` 中的七份说明和 `*-run.txt` 列出了具体定理及公理依赖。

需要 Git、Elan、Lean 4.36.0 和 mathlib 对应修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。目录内的版本和依赖清单已固定。初次获取依赖需要网络和足够的磁盘空间。按下面的命令在解压后单独复算。

```powershell
Set-Location -LiteralPath lean
lake exe cache get
lake env python -B verify_liwu.py
lake env python -B verify_mixed.py
lake env python -B verify_sparse.py
lake env python -B verify_pivot.py
lake env python -B verify_interval.py
lake env python -B verify_walsh.py
lake env python -B verify_trace.py
```

每组应以 PASS 结束。脚本会核对源文件、在临时目录编译、检查定理的公理依赖，并调用 `leanchecker` 重放。只看 `verify.py` 输出的文件哈希不能替代重新编译。

## 文件与排版

| 位置 | 内容 |
| --- | --- |
| [index.html](index.html) | 离线阅读入口、八点实验、专题检索 |
| [中文报告源码](双向阴影的进一步研究.tex) | 以 XeLaTeX 连续编译两遍，字体差异可能影响分页 |
| [papers/](papers/) | 英文 PDF、同名 TeX 和中文审核笔记 |
| [checks/](checks/) | Python 脚本、C 和 C# 源码、整数证书和单项日志 |
| [lean/](lean/) | Lean 源文件、版本、七个独立的重放程序和日志 |

中文报告中的英文文稿简称均在 `papers/` 下。个别历史日志记录当时运行的环境和时长。路径与时长不参与数学判定。公开分享前建议由熟悉极值集合论的研究者人工复审。
