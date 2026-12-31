# 组合数学研究稿与复核材料

三期研究稿收录了中英文论文、LaTeX 源码、Lean 证明、计算证书和复核记录。想先看主要结论，可以从[超立方体平衡问题的一页导读](03-超立方体平衡猜想/papers/overview.pdf)或[第一期研究摘要](outputs/研究成果摘要.pdf)开始。

这些稿件由 OpenAI Codex 参与整理，尚未经外部同行评审。文中的候选证明不主张首证，计算核验和 Lean 形式化的范围见各期说明。

## 阅读与下载

| 主题 | 推荐阅读 | 复核说明 | 独立下载 |
| --- | --- | --- | --- |
| 第三期 · 超立方体上的平衡独立集 | [中文合订本](03-超立方体平衡猜想/超立方体平衡猜想合订本.pdf) · [English papers](03-超立方体平衡猜想/Hypercube-proofs.pdf) | [74 个文件](03-超立方体平衡猜想/README.md) | [ZIP](https://github.com/00sodj/combinatorics-research/releases/download/v2026.12.30/03-hypercube-balance.zip) |
| 第二期 · 双向阴影与整数流 | [双向阴影的进一步研究](02-双向阴影研究/双向阴影的进一步研究.pdf) | [433 个文件](02-双向阴影研究/README.md) | [ZIP](https://github.com/00sodj/combinatorics-research/releases/download/v2026.12.30/02-two-sided-shadows.zip) |
| 第一期 · 相交族、树上距离、循环不等式 | [相交族的深层阴影](01-论文与复核/main/deep-shadows-cn.pdf) · [树上的距离与环上的不等式](01-论文与复核/report/research.pdf) | [207 个文件](01-论文与复核/README.md) | [ZIP](https://github.com/00sodj/combinatorics-research/releases/download/v2026.12.30/01-proofs-and-checks.zip) |

第三期给出 Hadas 与 Peled 猜想 14.5 的候选证明及临界点分析，完整的渐近论证仍需人工审阅。第二期对中间层双向阴影问题给出有限范围和若干一般条件下的结果，任意规模的完整问题仍未解决。

下载或克隆整个仓库后，用浏览器打开 [outputs/index.html](outputs/index.html) 即可离线浏览三期目录、论文和交互示例。单独下载某期时，解压后从该期的 `README.md` 开始。三个 ZIP 的原始内容保持不变，下载文件名采用英文。

## 复核

从仓库根目录运行以下命令，检查三个目录中的文件是否与各自的 SHA-256 清单一致。只需 Python 3 和标准库。

```sh
python -B 01-论文与复核/integrity.py
python -B 02-双向阴影研究/integrity.py
python -B 03-超立方体平衡猜想/integrity.py
```

文件校验只检查副本是否一致。要重算数值或重放证明，请按上表中的复核说明准备相关依赖，再运行对应的 `verify.py` 或 Lean 脚本。各期 Lean 工程使用 Lean 4.36.0，Mathlib 修订已锁定。

[发行页](https://github.com/00sodj/combinatorics-research/releases/tag/v2026.12.30)提供三个独立复核包及 [ZIP 校验值](RELEASE-SHA256.txt)。仓库保留可复核的正式材料，本机研究底稿、浏览器配置和构建缓存留在本地。
