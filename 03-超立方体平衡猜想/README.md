# 超立方体上的平衡独立集

2026 年 12 月 30 日 · OpenAI Codex 研究稿 · 未经外部同行评审

[一页导读](papers/overview.pdf)　[中文合订本](超立方体平衡猜想合订本.pdf)　[英文合订本](Hypercube-proofs.pdf)　[离线试算与目录](index.html)　[运行记录](verification.txt)

## 问题和结果

在 d 维二进制立方体上，两点恰有一位不同就相邻。独立集不能同时包含相邻顶点。把独立集 I 的权重设为 λ 的 |I| 次方，归一化为概率。写 n = 2ᵈ、p = λ/(1+λ)。顶点按 1 的个数分成奇、偶两类，N 取两类入选点数中较小的一个。

Hadas 与 Peled 用 **N 严格大于 pn/10** 定义平衡事件。见[原文第 33 页式 (77)](https://arxiv.org/pdf/2603.27144#page=33)及[第 36 页猜想 14.5 与式 (81)](https://arxiv.org/pdf/2603.27144#page=36)。记平衡概率为 P。本包给出下面的候选证明，不主张优先权。

- 第一篇推导出负对数 −log P 的两个量级。C/d ≤ λ ≤ 1/√d 时是 λ²n，λ ≥ 1/√d 时是 log(1+λ)n/√d。每段都有一致的上下界，C 取充分大的固定常数。门槛系数 1/10 还可换为任何固定的 0 < θ < 1/4。
- 第二篇对原题给出最小下限的精确描述。记 c∗ 为 c exp(−c/5) = log 5 在 (e,5) 内的根，约为 2.84053224172356。允许的固定下限为所有 C > c∗。若只知道 dλ 趋于 c∗，则 P 可以有不同极限。
- 第三篇计算精确取 λ = c∗/d 时的失败概率，并求出活动度中下一项 h₁/d² 的分界系数 h₁ ≈ 8.60246849354。
- 第四篇处理第三篇尚未判定的精确二阶序列，求出 h₂ ≈ 29.50537664220。文中另证小体积的概率代价、任意固定阶的展开及临界点两侧的概率估计。这里先固定展开阶数，再让 d 增大，未断言整个级数收敛。

| 参数 | P 的极限 | 罕见事件的负对数 |
|---|---|---|
| λ = c/d，固定 0 < c < c∗ | 1 | −log(1−P) = Θ(n/d) |
| λ = c∗/d | 1 | −log(1−P) ∼ 7.34683040405… × n/d³ |
| λ = c/d，固定 c > c∗ | 0 | −log P = Θ(n/d²) |
| λ = c∗/d + h₁/d² | 1 | −log(1−P) ∼ 86.42833745609… × n/d⁵ |

表中 c∗、h₁ 均用精确定义。把截断小数代入后取极限，可能落在不同的一侧。表中 ∼ 表示比值趋于一，Θ 只给出常数倍范围。第四篇定理 2 中某一阶的对数率为零时，单靠这一阶不能判定极限概率。本文也未证明完全居中时的中心极限定理。

## 推荐读法和依赖

合订本保留各篇独立编号，可用 PDF 书签跳转。只读原猜想时，第一篇即可。以下各 PDF 和同名的 TeX 源文件均在 `papers/`。

| 内容 | 中文 | 英文 | 依赖或易错点 |
|---|---|---|---|
| 原猜想 | [超立方体上的平衡独立集](papers/balance-cn.pdf) | [Balanced independent sets in the discrete cube](papers/balanced-cube.pdf) | 第 8–9 节控制未记录的场，第 11–15 节作两次熵比较。第一篇不依赖后面三篇。 |
| 固定 dλ 的阈值 | [平衡事件的精确阈值](papers/threshold-cn.pdf) | [The sharp balance threshold](papers/finite-activity.pdf) | 采用第一篇的立方体边界不等式、耦合与排序方法，重算相应误差。 |
| 精确取临界值 | [精确临界点的平衡概率](papers/endpoint-cn.pdf) | [At the exact balance cutoff](papers/endpoint.pdf) | 使用第二篇的集中定理。局部场尾界在先，删点展开在后。 |
| 逐阶修正 | [临界点两侧的概率与逐阶修正](papers/tails-cn.pdf) | [Both tails at the balance threshold](papers/tails.pdf) | 第 3–8 节估计小体积代价，第 9–12 节控制两侧倾斜，第 13–18 节处理任意固定阶，第 19–23 节给出第二阶的有限公式。 |

[慢混合附录](papers/mixing.pdf) 收在英文合订本末尾。另有 [构造下界](papers/cube-balance-lower.pdf)、[较低活动度](papers/cube-balance-low.pdf)、[较高活动度](papers/cube-balance-upper.pdf) 三份单独推导，便于交叉核对。论文中的引文以各篇末页为准。

## 最短复核步骤

在解压后的本目录，用 Python 3.10 或更新版本打开断言，运行下列命令。只需标准库，运行时不联网。请保留默认断言，不使用 `-O` 或环境变量 `PYTHONOPTIMIZE`。

```text
python -B integrity.py
python -B verify.py
```

第一条按 [SHA-256 清单](SHA256SUMS.txt) 逐项核对文件。第二条核对七个 Lean 源文件的摘要，再按顺序运行十个 Python 程序。末行应显示 `PASS: 10 verification programs completed.`。这一步不会重编译 Lean。另可在本地打开 [index.html](index.html)，调节 d、λ 和 θ，查看精确分数。页面把 [奇偶计数表](checks/cube-counts.json) 嵌入网页，不必启动服务器。

| 程序 | 检查了什么 |
|---|---|
| [check_cube.py](checks/check_cube.py) | 计算一至六维独立集的奇偶计数。六维总数 19,768,832,143，λ = 1 时平衡集合数 2,582,368,512。 |
| [check_faces.py](checks/check_faces.py) | 改用三维面乘积，对照四至六维的全部 1,459 个系数。 |
| [check_geometry.py](checks/check_geometry.py) | 检查 328,762 次投影及单侧边界估计。 |
| [check_sorting.py](checks/check_sorting.py) | 72 个单侧耦合、15 个完整耦合、105 次清空。概率与计数用分数，对数比较用 10⁻¹¹ 的浮点容差。 |
| [check_threshold.py](checks/check_threshold.py) | 用有理上下界夹住 c∗、h₁ 与临界点的对数率常数。 |
| [check_deletion.py](checks/check_deletion.py) | 2,916 个带上限的递归恒等式，包括 976 个非零修正，另有 125,672 条互异坐标路径。 |
| [order-two.py](checks/order-two.py) | 独立随机排序。枚举至深度 20 的 1,330 个单次重轴模式，直接计算第二阶修正。 |
| [second-tail.py](checks/second-tail.py) | 改用随活动度移动的参考值。比较统一坐标序与随机序，复算 h₂ 和相应指数系数的有理区间。 |
| [check_volume.py](checks/check_volume.py) | 逐个恢复 314,420 个样本对与交换区域的组合，另查 394 条条件恒等式和 8,320 个二项式上限比较。 |
| [check_expansion.py](checks/check_expansion.py) | 对 641,406 个有效前缀比较完整删点与有限后缀，另枚举 1,021,081 个方向词验证分划计数。 |

这些计算验证有限实例、系数和局部公式。任意维数的结论还依赖纸笔证明中的一致性、误差界及极限交换。

## Lean 核验范围

[定理与论文对应表](lean/balance-proof.md) 列明已证明的有限概率结论与未覆盖步骤。[运行记录](lean/balance-run.txt) 包括 7 个模块的编译、Lean 内核重放和 29 条公理依赖报告。重点为第一篇英文稿第 11 节顺序排序、式 (17) 的一般形式、第 14 节式 (21) 及式 (22) 求和前的费用界。

**四篇英文稿的渐近定理均未完成全篇形式化。** 如需在本地重放，使用 Lean 4.36.0 及锁定的 Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本目录的 PowerShell 中执行下列命令。第一次获取依赖可能需要网络和较多磁盘空间。已有相同环境时，可从相应的 Lake 项目直接调用 [核验脚本](lean/verify_balance.py) 的绝对路径。

```powershell
Set-Location -LiteralPath lean
lake exe cache get
lake env python -B verify_balance.py
```

## 审查记录与修订

以下是同一项目内的数学核查记录，使用不同推导路径和多次独立检查。部分记录针对中间版本，原有内容及当时的未决事项保留。分发时只调整了涉及文件的相对链接和运行路径。请按各篇最新正文判定结论及假设。

1. [主稿逐节核查](reviews/referee.md) 包含三次校对的版本记录，最终核对的英文源文件摘要以 `0f4a7321` 开头。另有[较高活动度](reviews/upper-audit.md)及[较低活动度](reviews/low-audit.md)核查。
2. [阈值初稿核查](reviews/finite-referee.md) 对应 `bd7d9022`。当前 `51dc4e50` 版第 3 节补充标量函数来源，第 6 节写全五项分解，第 9 节展开双重计数，第 10 节写出标量损失总和，第 14–15 节补充后续研究与极限取法。参见[条件场](reviews/field-audit.md)及[阈值核查](reviews/threshold-audit.md)。
3. [临界点初稿核查](reviews/endpoint-referee.md) 对应 `6550a228`。当前 `77ccc272` 版第 3 节将容易误读成等式的误差改为绝对值上界，第 4 节明确投影基及两个计数，第 14 节补齐对角序列。另见[初步端点估计](reviews/endpoint-audit.md)、[局部场](reviews/local-audit.md)及[单侧倾斜](reviews/endpoint-tail-audit.md)。
4. 第四篇整合了[小体积边界](reviews/small-volume-audit.md)、[双向倾斜](reviews/tilt-audit.md)与[有限阶递推](reviews/all-orders-audit.md)。[固定参考值](reviews/order-two.md)和[移动参考值](reviews/second-tail.md)两份复算的中间符号不同。最终均给出约 84.281846987258 的相对二阶修正，失败概率指数系数约为 86.428337456091。第四篇另补齐交换样本的下界。它只用一个上限，保留了另一种双上限论证供复查。

## 重建文稿

中文 TeX 用 XeLaTeX，英文用 pdfLaTeX。每份在独立工作目录编译两遍。若要合订，保留 `papers/` 的相对位置和文件名，使用装有 PyMuPDF 的 Python 环境运行下列命令。默认写入 `rebuilt/`，不会覆盖随包提供的文稿。

```text
python -B merge_book.py
```

[合订脚本](merge_book.py) 复制页面，重建书签和页内链接。不同系统字体、TeX 环境和 PDF 元数据可能改变排版或摘要值。校验清单只适用于原始分发文件。
