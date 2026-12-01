# 核查与复现记录

## 题目与文献状态

核查日期为 2026 年 11 月 30 日。Richard J. Mathar 的 *Paving Rectangular Regions with Rectangular Tiles: Tatami and Non-Tatami Tilings*，arXiv:1311.6135，提交记录仅列 2013 年 11 月 24 日的 v1。PDF 首页署 11 月 26 日。目标是 §5.2 第 36 页猜想 28、式（54），数表在第 37 页表 55，符号见第 1–2 页定义 2、5、7。[提交与版本](https://arxiv.org/abs/1311.6135) · [原文及表 55](https://arxiv.org/pdf/1311.6135#page=36)

用原题名、arXiv 编号、§5.2、`5×6m`、`Table 55`、`Conjecture 28`、`four tile meets`、`2×3`、`incongruent tilings`、`Losanitsch`、`A034851` 和 `A002620` 的组合检索，并查看引用原作的论文。**截至 2026 年 11 月 30 日，在下列来源中未找到从原题的铺砖等价类到式（54）的已发表完整解答。** 两种块的分解及反读串的计数有明确先例。这次核查不能确定首次公开解决的归属。

| 来源 | 与目标命题的关系 |
|---|---|
| [Mathar, 2013，§5.1，第 31–32 页](https://arxiv.org/pdf/1311.6135#page=31) | 给出两种五砖块以及保留棋盘方向时的计数 $2\binom{m-1}{t}$。§5.2 单列按全板对称取商的猜想。 |
| [Mathar, 2014，§1 及 §3.4，图 10、式（31）](https://arxiv.org/pdf/1406.7788#page=10) | 高 5 的前沿图剪枝后有两个五步回路。文中明确保留反射或旋转产生的铺法重数，式（31）计算总数。其 §3.4 中的变量按砖数计。 |
| [Johann Cigler, 2017，定理 3.5，第 10–11 页](https://arxiv.org/pdf/1711.03340#page=10) | 证明定长、定重量的二进制串按反读取商就是 Losanitsch 三角形。将此定理用于本题，需要证明铺法和标记串之间的双向对应以及交点统计相符。 |
| [OEIS A034851](https://oeis.org/A034851) · [OEIS A002620](https://oeis.org/A002620) | 前者记录可反读双色串及其列生成函数，后者记录四分之一平方数。其中相关组合公式早于本次工作。检索时并核对 OEIS 官方数据仓库的同号条目。 |
| [Daryl DeFord, 2014，§§4–5](https://people.csail.mit.edu/ddeford/DeFord_Enumerating_Distinct.pdf) | 研究等距取商的铺砖计数和递推，所列定理中未见本题的高 5、两处四砖角约束及其系数。 |
| [Kenji Kimura 与 Saburo Higuchi, 2016](https://arxiv.org/abs/1509.05983) · [Yoshiaki Ueno, 2025，第 1 页](https://doi.org/10.1051/itmconf/20257101012) | 前者用单体–二聚体模型估算受约束的骨牌铺法数。后者使用 $1\times2$ 榻榻米砖，房间高度为 2、3、4。 |

引用线索来自 [Semantic Scholar 的原作引用接口](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1311.6135/citations?fields=title,year,externalIds) 和按题名的检索。结果针对条目和论文全文核对。上表所述数学结论以各自原文为依据。

## 数学自查与协作

全文证明保存在同目录的 `proof.md`。逐列考察时须取**极大**同型列段，只有它的两端能保证两条横带同时从整砖起止。同型相邻块的公共边仍是一个标准块边界。四角统计逐一覆盖块内、同型接缝、异型接缝和外沿。选择首块可从任意标记串复原整个块串，左右镜像在商集上确实给出反读。

直接把保留方向的计数除以 4 会漏计有稳定对称的铺法。例如，$m=3$ 时两个有向铺法 $AAA,BBB$ 共同构成一类，除以 4 会得到 $1/2$。正文采用标记串取商，保留所有反读固定者。

协作模型为 `gemini-4-neon-xhigh`，Antigravity CLI 返回的协作对话 ID 为 `3d4c4cca-e6d8-4eba-a038-e4a10b033fe8`。该次实际答复检验了列段两端的相位、排除块内和换型处交点的理由，以及 $m$ 奇偶改变哪些有向铺法被反射或半周旋转固定。Codex 逐项复核，在证明第 1、2 节给出相应论证。通过先按互补取商，反读串统一处理两种奇偶性。

## 复现方法

在论文目录的 `lean/` 子目录运行下列命令。新签出、尚无本地模块编译产物时，先执行 `lake build MathResearch.Mathar28.Columns` 以构建前两层模块，再做逐文件检查。

```powershell
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean --version
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean MathResearch/Mathar28/Words.lean
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean MathResearch/Mathar28/Columns.lean
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean MathResearch/Mathar28.lean
& "$env:USERPROFILE\.elan\bin\lake.exe" build
python -B ../verification/check_tilings.py
```

Lean 工程内的 `lean-toolchain` 和 `lake-manifest.json` 固定了 Lean 4.36.0 及相应 mathlib。实测 Lean 提交号为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。三个文件各自经 `lake env lean` 退出码 0。接入默认目标后，`lake build` 退出码 0，输出 `Build completed successfully (2964 jobs).`。`wordSetoid_iff`、`class_count`、`raster_read`、`boardCount_blocks`、`quarter_square` 和 `conjecture28` 的 `#print axioms` 输出均为 `[propext, Classical.choice, Quot.sound]`。源文件检查无占位证明或自设公理。

`check_tilings.py` 逐次取最左、同列最下的未铺单元格，尝试两种方向的单砖。覆盖该格的下一块砖一定以它为左下格，否则会与一个更早已铺格重叠。程序直接数内点的砖角并对四种全板变换取代表。实测遍历所有整数长度 $0\le n\le48$，其中 $n=0,6,\ldots,48$ 的两交点类数依次为 $0,0,0,1,2,4,6,9,12$。另将闭式与表 55 从 $n=6$ 到 $108$ 的全部 18 个已印系数核对，全部相符。这两项有限核对用于排错，一般性来自证明和 Lean 定理。

## Gemini 独立评审

初审和复核使用 `gemini-4-neon-xhigh`。在独立的空工作目录中新建初审会话，未传入协作对话 ID。传给评审者的材料为原命题、出处、完整证明、列编码的几何解释和三份 Lean 源码。CLI 返回独立评审 ID `55a521c7-1819-455c-9bd2-d83e6ee6303b`，与协作 ID 不同。

初审意见见 `gemini-review.json`。评审接受数学证明，确认块结构、两标记商和式（54），提出了两项中等意见和两项轻微意见。修订集中在证明第 4 节。

| 初审意见 | 核查与处理 |
|---|---|
| 展开实体矩形和局部列条件之间的正反构造 | 说明最右列之后覆盖同一高度的砖必须重新从偏移零开始。反向由 `Starts`、`Fits` 导出两个模偏移，定位唯一的起始列，再由 `Ends` 排除越界的残砖。 |
| 说明镜像对偏移的作用以及四角统计的穷尽性 | 给出宽 $w$ 的砖在左右镜像下偏移 $j\mapsto w-1-j$。注意异型接缝的同一竖线上可以有两个丁字点，因此精确陈述为两侧**共同**的水平分界高度至多一个。 |
| 商集和零系数的表述应与 Lean 代码一致 | 将表格中的对象写为“合法列串商集”，说明代码由 `length_raster` 推出正长度整除条件。手写证明另给面积论证。 |
| 将外部定义核对与实际编译证据归档 | 已核读原论文定义 2、5、7。`verification.txt` 保存工具链版本、三个文件逐一运行的输出、主定理公理依赖、全项目构建、单砖枚举和文件摘要。 |

两次送审的证明文本 SHA-256 分别为 `998008bc41641129491b53f3ceae09a2eef15d4c4689de6472106596311bff12`（v1）及 `a8961751129fbfbc777a0a76b8a42a68e14184c810c6da9555f5e82d25f5a9af`（v2）。`review-v1-to-v2.patch` 保留两份文本的完整差异，已在临时目录用 `git -c core.autocrlf=false apply --reverse --no-index` 从 v2 的副本逐字节还原 v1 并核对摘要。修订后的数学证明与完整实测日志按原独立评审 ID 送回复核。

**v2 复核结论。** 独立评审对话 `55a521c7-1819-455c-9bd2-d83e6ee6303b` 已返回有效复核，原始答复保存在 `gemini-review-v2.json`。评审逐项确认四条意见均已处理，接受定稿，认为 Lean 覆盖范围表述准确，未发现剩余实质漏洞。评审者阅读了源码和随附日志。原文定义比对、Lean 实际运行及文件摘要由 Codex 独立核对。完整证明见 `proof.md`，复现实测见 `verification.txt`。
