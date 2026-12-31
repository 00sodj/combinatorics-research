# 数学证明与复核材料

研究稿 · 2026 年 12 月 28 日 · OpenAI Codex 协作整理

## 推荐读法

先看 [相交族的深层阴影](main/deep-shadows-cn.pdf)。第 1–2 页给出结论和完整算例，第 3–10 页证明核心等式。第 11–17 页处理同时控制各层阴影、任意非负价格与最优族分类。第 18–20 页有进一步推论，第 21 页列出形式化范围和先行工作。第 22–26 页确定非一致族的全部等号情形，第 27–35 页推广到一般交数。第 36–41 页证明完整星族在四个方向的临界性质，第 42 页给出精确计算和渐近估计。

另一本 [树上的距离与环上的不等式](report/research.pdf) 由封面的两道问题展开。第 2 页有可以点击的阅读指南。第 22–23 页解释最大误差的最后一次下降和最优臂数的双向跳跃。第 24 页的循环不等式反例只用三个小整数，第 32–33 页比较三维和四维的最佳二次判据。

这些都是未经同行评审的研究稿。原文链接、先行解答和本次推导见各文稿的文献说明。文献检索可能有遗漏，不据此主张首证。下列证据的作用不同。

- **形式证明**由 Lean 内核核对源文件中的形式命题。原题翻译、术语理解和数值示例仍应核查。
- **精确算术证书**核验论文用到的有限计算。还应阅读推导，确认分割覆盖全部范围，且程序检查的条件确实充分。
- **枚举和独立实现**用于查错。交叉检查的样本可能重叠，不能将几个统计量相加当作互不相同的实例数。

## 直接算一道题

以下命令从本目录运行，只需 Python 3.10 或更高版本和标准库。已用 Python 3.14.0 测试。输入的 R 是集合大小，在 Li 与 Wu 的记号中等于 r+1。可选的 t 是同层集合之间的最小交数。它与非一致问题取补后的交数是两个参数。

```text
python shadows/solve.py 22 10 2 --table --sperner
python shadows/solve.py 27 12 2 --table
python shadows/solve.py 22 10 --t 4 --price 1=2/5 --price 5=1/2 --table
python shadows/solve.py 22 10 --t 4 --price 1=2/5 --price 5=1/2 --ratio
```

第一行应得到 19,448，由大小为 17 的块要求至少选 9 个点。相应非一致问题的最大值是 836,638。第二行应保留下标 10 和 11 两个并列解，得分均为 293,930。第三行的最大值是 8,008/5。最后一行在非空候选中最小化单位代价。

`--a` 指定成员奖励，默认是 1。位置参数 k 指定唯一的单位价格深度，和 `--price` 二选一。两者都不写就只优化成员数。所有价格都必须非负。计算用整数与分数，保留全部并列候选。命令所示的带标号计数依据相应论文的等号分类。在 n=2R、t=1 且仅最后深度可收费的例外情形，非空最优族按互补对选择，程序会单独提示。

## 完整星族的临界值

若目标是确定完整星族是否最优，可用 [phase.py](shadows/phase.py)。它按相邻差的符号二分查找，并保留并列解。这里 T = n−2R ≥ 1，b = R−k，k ≥ 2。注意 `point` 的三个参数按 R、k、T 排列。

```text
python shadows/phase.py point 12 2 3 --score
python shadows/phase.py bottom 100 1
python shadows/phase.py last 100
```

第一行对应 n=27 的并列例。第二行固定第 100 层，得到最小 R=113，即 r=112。第三行固定深度 100，得到最大 R=3620，在 R=3621、T=1 时下标 3296 胜出。后两个命令所检验的 T=1 是要求所有 T≥1 时的临界情形。更多参数见 `python shadows/phase.py --help`。

## 复核形式证明

四个模块互相独立。使用 Lean 4.36.0，mathlib 固定到提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。包内含工具链说明、Lake 配置和依赖锁定文件，不含第三方库或编译产物。准备好 elan、Lake 和 Git，首次下载依赖需要网络和数 GB 空间。Windows 建议解压到较短的目录。

```text
cd lean
lake update
lake exe cache get
python check.py --only DeepShadows
python check.py --only Cyclic Terminal Distance
```

也可执行 `python check.py` 一次检查全部，或用 `--compile-only` 省略附加的内核重放。脚本先创建 `.lake/build/lib/lean`，再逐个运行如下命令。此处以主证明为例。

```text
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/DeepShadows.olean DeepShadows.lean
lake env leanchecker -v DeepShadows
```

`leanchecker` 重新检查指定模块已导出的声明，仍使用 Lean 内核。请保留模块名。主要定理的 `#print axioms` 列表只含 `propext`、`Classical.choice` 和 `Quot.sound`。相应输出保存在 [checks](checks/) 目录下的 `*-lean.txt` 和 `*-replay.txt`。本地复核采用同一提交的依赖及预编译缓存。

| 文件 | 建议先看的名称 | 范围 |
|---|---|---|
| [DeepShadows.lean](lean/DeepShadows.lean) | `Deep.explicit_shadow_maximum`、`Deep.all_extremizers` | 同层、两两相交的全参数公式和严格范围的等号分类。底集用 0 到 n−1，下标比中文版小 1。 |
| 同上 | `Deep.simultaneous_shadows`、`Deep.price_maximum`、`Deep.price_opt_iff`、`Deep.price_nonpos_iff` | 共同分布、任意非负阴影费用、所有实数奖励和边界等号情形。 |
| [Cyclic.lean](lean/Cyclic.lean) | `CyclicArrangement.refutation` | Javaheri 的预测在 (2,9) 给出 3，实际最大维数为 2。 |
| [Terminal.lean](lean/Terminal.lean) | `TerminalDistance.BFS.goubko_three_explicit`、`error_lt_sharp` | 以广度优先父节点函数表示贪心树，用路径指示量定义距离，证明 Goubko 猜想 3 的显式比较与严格上界。单边树另证。 |
| [Distance.lean](lean/Distance.lean) | `OrdinaryDistance.exact_gap`、`error_above_six` | 指定的 125 阶普通距离矩阵和试验向量，给出超过 6% 的精确反例。 |

完整星族的临界性质和渐近式、一般 t 相交定理、多层集合族的分类、上下阴影与混合邻域、给定价格集合的构造、固定叶数、最小反例阶数、全部蜘蛛树结论、一般循环不等式等不在上表的结果，依据书面证明和注明的计算证书。

## 重算程序

回到本目录，任选一条命令。第一条采用节省时间的检查范围，第二条执行入口列出的全部 35 个 Python 任务并将新日志写入另一个文件夹。第三条只复查指定项目。`--only` 使用不带扩展名的脚本名。具体参数见 [verify.py](verify.py) 的 JOBS。

```text
python verify.py
python verify.py --full --record my-checks
python verify.py --full --only check_chains check_shadow_all check_shadow_t
```

完整检查在本机需数十分钟，因机器不同而异。入口按顺序用新的 Python 进程运行，保留断言，遇错即停。单独运行脚本时请使用普通模式，避免 `python -O` 关闭断言。包内 [checks](checks/) 保留已运行的记录，可与新日志逐项比较。

四维正则性证书用 C++20 单独编译运行。使用支持带符号 `__int128` 的 GCC 或 Clang。以下为类 Unix 环境示例。Windows 下可将输出名改为 `verify_four.exe`，在 PowerShell 运行 `.\verify_four.exe`。

```text
cd cyclic
g++ -std=c++20 -O3 -fno-fast-math -ffp-contract=off verify_four.cpp -o verify_four
./verify_four
```

检查约九百万个区间盒，最后应出现 `all requested charts passed`。浮点数用于建议初值和分割，接受与排除使用整数区间。不同平台的细分统计可能变化。另需 Python 证书 `verify_course.py` 检查导数，已包含在 `--full` 中。

## 按主题查阅英文证明

每个 PDF 均附同名 LaTeX 源文件。下表的脚本省略所在目录和 Python 扩展名。所有文件均可直接离线阅读。

### 极值集合论

| 文稿 | 证明内容与程序 |
|---|---|
| [shadow-all](shadows/shadow-all.pdf) | 单深度问题全部参数和取等族。给出概率形式的路径耦合及反射。`check_shadow_all` 交叉检查 3,963,852 个相交族。 |
| [weighted-shadow](shadows/weighted-shadow.pdf) | 全部深度的共同分布与非负价格。`verify_weighted` 检查单调相交函数。 |
| [shadow-frontier](shadows/shadow-frontier.pdf) | 每一组候选都能被正价格指定为并列赢家。有时至少要混合三个候选。`check_frontier`。 |
| [chains](shadows/chains.pdf) | 受并集大小及链长限制的非一致族，全部最大者。使用 Li 与 Wu 的压缩引理。`check_chains` 还核对 855,624 个候选层计数。 |
| [shadow-t](shadows/shadow-t.pdf) | 一般 t 相交和任意非负价格，包括全部边界。`check_shadow_t` 交叉检查 2,962,641 个族。 |
| [星族的有限比较](shadows/star-monotone.md) 与 [临界渐近式](shadows/star-transition.md) | 有限证明见中文主稿，英文另含渐近展开。 `check_phase` 逐项核对 80,640 组参数的 3,494,400 个得分。额外核查见 `audit_monotone` 与 `audit_star`，附同名日志。 |
| [shadow-both](shadows/shadow-both.pdf) 与 [shadow-small](shadows/shadow-small.pdf) | 中间层最大大小的相交族、R−t+1≤6 的混合邻域及文中其他充分条件。任意上下层同时收费的一般问题在这里未解决。`check_shadow_both`、`check_shadow_small`。 |
| [mixtures](shadows/mixtures.pdf) | 固定多个深度时充分大的最优块，含整数临界处的判别。 |
| [cube](shadows/cube.pdf) | 布尔立方体的体积、边界和直径限制，以及稳定性。`check_cube`。 |
| [shadow-quant](shadows/shadow-quant.pdf) 与 [shadow-two](shadows/shadow-two.pdf) | 早期的另一条证明路线，只处理部分范围。保留作方法比较，完整有限公式见第一行。`check_shadow_quant`、`check_shadow_two`。 |

### 树的距离矩阵

| 文稿 | 证明内容与程序 |
|---|---|
| [terminal-trees](trees/terminal-trees.pdf) | 叶距离谱、固定叶数、Goubko 猜想 2 与 3。`check_trees` 的完整范围含 205,003 棵无标号树。 |
| [weighted-trees](trees/weighted-trees.pdf) 与 [weighted-cuts](trees/weighted-cuts.pdf) | 度数与质量的适用条件、次小者、谱隙和同时优化凹割代价。`check_weighted`、`check_cuts`。 |
| [ordinary](trees/ordinary.pdf) | 全部顶点的误差及其上确界 7−4√3。`check_ordinary`。 |
| [minimal-order](trees/minimal-order.pdf) | 普通距离 6% 一般上界的最早反例，按前缀分类覆盖至 125 阶。`check_minimal`。 |
| [spider-all](trees/spider-all.pdf) | 逐阶最优形状为平衡蜘蛛。小阶检查、短臂和长臂估计见 `check_all`、`poly_check`、`audit_middle`、`audit_spider_geometry`。 |
| [uniqueness](trees/uniqueness.pdf) | 最优臂数唯一。`check_uniqueness`、`audit_unique`。 |
| [spider-asymptotics](trees/spider-asymptotics.pdf) 与 [transitions](trees/transitions.pdf) | 最优臂数的渐近式和双向跳跃次数。`check_spider`、`check_transitions`。 |
| [last-decrease](trees/last-decrease.pdf) | 完整的 200 次下降，以及此后严格递增的证明。`check_last`。 |

### 循环不等式和排列

| 文稿 | 证明内容与程序 |
|---|---|
| [cyclic-sharp](cyclic/cyclic-sharp.pdf) | Javaheri 的维数预测至多偏大 1，五维及以上准确。`verify_gap`、`verify_three`、`verify_five`。 |
| [symmetric-thresholds](cyclic/symmetric-thresholds.pdf) | 三维、四维等指数的精确判据。`check_thresholds`。 |
| [cyclic-boundary](cyclic/cyclic-boundary.pdf) | 一般指数的边界、熵常数和极限。`verify_information`、`verify_endpoints`。 |
| [three-analytic](cyclic/three-analytic.pdf) | 三维临界曲线与最优充分系数 16/3。`verify_unique`、`verify_profile`。 |
| [four-analytic](cyclic/four-analytic.pdf) | 四维临界曲线、两处转折与最优充分系数。`verify_four.cpp`、`verify_course`。 |
| [Rajchgot 英文稿](permutations/Rajchgot-en.pdf) 与 [中文稿](permutations/Rajchgot-zh.md) | Dugan、Park、Selover 猜想 5.11 的加强形式，确切分子次数、分母极点阶数和计数公式起点。`check_rajchgot`。 |

## 另附的内部复核

[树的距离谱复核记录](trees/final-audit-zh.md) 和 [三、四变量临界曲线复核记录](cyclic/ANALYTIC-AUDIT.md) 说明额外的交叉验证与命令。这些补充脚本在相应子目录下独立运行，不在 35 个标准任务之内。复核记录中的源码长度对应当时的文件，归档时文本统一为 UTF-8 和 LF 换行。

## 版面和文件完整性

在相应目录执行两遍 `xelatex deep-shadows-cn.tex` 或 `xelatex research.tex` 可重新生成两份中文文稿。中文字体优先选用 Windows 宋体、微软雅黑等，另设 Fandol 备用字体。英文稿用 pdfLaTeX 编译两遍，使用常见的 newtx 或 Latin Modern 字体。字体和 TeX 版本会影响分页。

`python integrity.py` 按 [SHA256SUMS](SHA256SUMS) 校验本包的原始文件。重新编译 PDF、覆盖日志会改变文件内容，建议在修改前检查。此清单用于检测传输错误，没有数字签名。
