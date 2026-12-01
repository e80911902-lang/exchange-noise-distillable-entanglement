# Mathar 表 55 的查新与论文定位

核查日期为 2026 年 11 月 30 日。目标是 Richard J. Mathar 于 2013 年 11 月 24 日提交的 arXiv:1311.6135v1，§5.2 第 36–37 页表 55 的猜想 25–30，式（51）–（56）。原文把可旋转的、无标号的 $2\times3$ 砖铺满格板，将全板旋转或反射所得铺法合并，按恰有 $t$ 个四块砖角相遇的内点分类。核查时 arXiv 仅列 v1。[版本记录](https://arxiv.org/abs/1311.6135v1) · [原题与数表](https://arxiv.org/pdf/1311.6135#page=36)

**判断。** 单独证明猜想 28 的贡献很小。其系数是经典的四分之一平方数，并且原作者已经给出铺法的两种基本块。整篇短文值得写的内容，是一个保留交点数的几何双射。它同时证明六个猜想，确定整张表，并适用于一族不同长宽比的砖。截至上述日期，在下列公开来源中未找到明确给出表 55 这一对应或该一般砖族按交点数和对称性分类的完整解答。首次公开证明的归属仍未确定。按数学短札或预印本定位有依据，常规研究论文的创新幅度有限。即使六个式子都成立，审稿人也可能认为应用已有定理所需的这一步过短。

## 已有结果与本文的关系

| 待评估的主张 | 查得的先例与范围 |
|---|---|
| $5\times6m$ 铺法由两种块组成 | Mathar 已说明每块有两种上下排布，避免交点须交替，且保留方向时恰有 $t$ 个交点的铺法数为 $2\binom{m-1}{t}$，$m\ge1$。他在后续论文给出两条五步回路的转移图，并说明反射、旋转所得铺法按原有重数计。[2013 年 §5.1，第 31 页](https://arxiv.org/pdf/1311.6135#page=31) · [2014 年 §1、§3.4 图 10、式（31）](https://arxiv.org/pdf/1406.7788#page=11) |
| 定长、固定 1 的个数、将反读合并的二进制串计数 | 这是 Losanitsch 三角形 A034851。Amdeberhan、Can、Moll 的 2011 年论文在定理 2.8 给出二项式公式，预印本第 7 页式（2.13）给出行多项式。Cigler 定理 3.5 直接给出反读等价类的解释。[2011 年论文](https://doi.org/10.1137/110819925) · [定理及行多项式](https://arxiv.org/pdf/1106.4693#page=6) · [Cigler，第 10–11 页](https://arxiv.org/pdf/1711.03340#page=10) |
| 各列生成函数和恰有两个交点的数列 | Lang 于 2001 年 5 月 8 日已将该三角形的一般列生成函数录入 OEIS，Kong 于 2005 年记下反读双色串的解释。恰有两个标记的位置给出 A002620。转回本题时，$m$ 个块对应的串长为 $m-1$，无交点列须补空板，原文的长度变量满足 $x=z^6$。[A034851 官方条目原始记录](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A034/A034851.seq) · [A002620](https://oeis.org/A002620) |
| 对 $0<a<b$、$a\nmid b$，高 $a+b$ 时可铺当且仅当长度为 $\operatorname{lcm}(a,b)$ 的倍数 | 这条存在性结论直接由 de Bruijn–Klarner 判据推出。Bower、Michael 第 7 页推论 6 明确允许砖旋转。取高 $a+b$，$a,b$ 都不能整除这一边，故二者都须整除另一边。该判据本身只判定能否铺满。[推论 6 原文](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1n7/pdf/#page=7) |
| 一般尺寸下，单个标准块的两种排布 | Rémila 在 2005 年 §4.1.1、图 4 明列了两条横带上下交换的局部变换。令 $g=\gcd(a,b)$，代入互素的 $a/g,b/g$，再放大 $g$ 倍，就是本稿的整个标准块。他研究多边形铺法的局部变换和连通性。这个单块及其交换已有文献归属。[Rémila，论文 DOI](https://doi.org/10.1007/s00454-005-1173-3) |
| 条带铺法与相同方向接缝的反读类之间的双射 | 在每条接缝记下左右块是否同向。记号串和首块能重建铺法，更换首块相当于上下反射，左右反射使记号串反读。于是表中的正长度一行正好对应三角形的一整行。短文的定理 1 给出一般尺寸的结构及统计量的证明。[本文定理 1](../tilings.pdf#page=1) |

一般尺寸推广包括无穷多个互不相似的例子，如 $2\times b$、奇数 $b\ge3$。任一单位列必须恰有一段高 $a$、一段高 $b$，最大连续同型列段的两个横带同时封口。这个事实既给出标准块宽度，也保证交点只能出现在同型块的接缝。两个方向的全板反射都要计算，直接将保留方向的计数除以 4 会漏掉有额外对称性的铺法。

可直接核对与 Lang 公式的重合。令 $F_t(x)$ 为稿件的第 $t$ 列，$h=\lfloor(t+1)/2\rfloor$。去掉空板并除去第一块的变量后，第（4）式通分为

$$
\frac{F_t(x)-\mathbf1_{t=0}}{x}=
\frac{x^t}{(1-x)^{t+1}(1+x)^h}\,
\frac{(1+x)^h+(1-x)^h}{2}.
$$

最后一因子恰是 A034851 条目中只保留偶次项的二项式多项式。故整族列公式的优先文献可以逐项核实。[Lang 的公式原文](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A034/A034851.seq)

猜想 25 的正长度行和是 A005418。该条目另有将整串 0、1 互换及把串反读合并的解释，并已记录总数生成函数。可见总数这一特例所需的对称计数也有直接先例。[A005418 官方条目原始记录](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A005/A005418.seq)

## 检索范围与盲区

- 以原题名、arXiv 编号、表号、猜想编号和原式检索。再用等价问题检索，组合了 `rectangular hexomino`、`tatami violations`、`four tile meets`、`incongruent tilings`、`5 by 6n`、`reversal`、`Losanitsch`、`quarter-squares`，以及一般尺寸的 `strip of height a+b`、`rotatable rectangles`、`fault lines` 等术语。对照原文、后续论文、OEIS 条目及其所引论文，也查了 arXiv、Crossref 和 zbMATH Open。
- Semantic Scholar 的原作前向引用接口返回 3 条，为 Mathar 的转移矩阵论文、DeFord 的棋盘铺法论文及 Kimura–Higuchi 的蒙特卡洛论文。DeFord 定理 6.1 证明有对称商的铺法数列满足常系数递推，并未给出本表的交点细分。Kimura–Higuchi 研究单体与骨牌模型。这里的 3 指该次接口结果。[前向引用接口](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1311.6135/citations?fields=title,year,externalIds&limit=100) · [DeFord 原文](https://people.csail.mit.edu/ddeford/DeFord_Enumerating_Distinct.pdf) · [Kimura–Higuchi 原文](https://arxiv.org/abs/1509.05983)
- zbMATH Open 的题名检索 `ti:tatami` 当次返回 12 条，逐条查看题名并复核邻近工作。Ruskey–Woodcock 研究不允许四角相遇的 $1\times2$ 骨牌，Ueno 研究高 2、3、4 的房间。这些条件与本题的砖形及交点统计不同。[可复查的 zbMATH 检索](https://api.zbmath.org/v1/document/_search?search_string=ti%3Atatami&results_per_page=12) · [Ruskey–Woodcock](https://doi.org/10.37236/215) · [Ueno](https://doi.org/10.1051/itmconf/20257101012)
- 沿贯穿全板的直线砖缝术语，查到 Graham 1981 年第 125 页定理。该定理判定是否存在横竖方向均无贯穿线的铺法。高度 $a+b$ 只有一种由正整数个两种边长组成的表示，进入其排除情形。原文的存在性判据与本稿逐接缝、逐交点的对称轨道计数有不同的结论。[Graham 原文，第 125 页](https://mathweb.ucsd.edu/~ronspubs/81_01_fault_free_tilings.pdf#page=6)

公开索引可能漏收教材习题、未索引手稿，以及只用旧术语表述的等价定理。本次未做 MathSciNet、Web of Science 或 Scopus 的订阅库系统检索。论文摘要采用“给出双射并推出六个猜想”的可检验陈述。期刊对贡献幅度的判断和公开优先权仍是两件独立的事。

## 验证与复现

从论文目录 `math/losanitsch-strip-tilings/` 运行。命令把原始 PDF 保存到临时目录，供程序读取第 37 页。[原文 PDF](https://arxiv.org/pdf/1311.6135v1)

```powershell
$matharLake = Join-Path $env:USERPROFILE '.elan/bin/lake.exe'
$matharPdf = Join-Path $env:TEMP 'mathar-1311.6135v1.pdf'
curl.exe -fL 'https://arxiv.org/pdf/1311.6135v1' -o $matharPdf
Push-Location lean
& $matharLake build MathResearch.Mathar28.Columns
& $matharLake env lean MathResearch/MatharTable55.lean
& $matharLake build
Pop-Location
uv run --with sympy python -B verification/check_table55.py --algebra $matharPdf
```

Lean 4.36.0 通过了按任意 $t$ 的合法列串商与反读串商的显式等价 `orbitEquiv`。同一模块还验证了合法长度等价于 $6\mid n$、不相容长度对任意 $t$ 均无铺法、空列串唯一且有零个交点，以及 $t=2$ 的商与猜想 28 中的商等价。这五项的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。猜想 28 的系数及形式幂级数也已通过 Lean。平面砖块与列串的双向解释、几何四角点与列谓词的对应、两种反射生成全板对称群、一般 $a,b$ 的论证和其余生成函数的推导见正文。默认构建成功，共 2966 个任务，项目 Lean 源码扫描无 `sorry`、`admit`、附加公理声明、`unsafe` 或 `native_decide`。[全交点数 Lean 源码](../lean/MathResearch/MatharTable55.lean) · [猜想 28 的几何与形式化细节](conjecture-28/proof.md)

对原题，逐砖程序枚举了全部整数长度 $0\le n\le48$，按全板对称与交点数分组，所有组的计数均一致。对 $2\times5$、$3\times4$、$4\times6$、$3\times7$ 四种砖，同一程序枚举直到三个标准块的宽度（分别为 30、36、36、63），包括中间所有不能铺满的长度。程序另从原文第 37 页读取表格，18 个行和及 270 个已印分项均相符。SymPy 1.14.0 对二元生成函数分别取总和和前五列，将其与原文的六个有理式逐项相减并作精确约分，结果均为零。[复现程序](../verification/check_table55.py)

编译器输出、逐砖枚举结果与源文件 SHA-256 摘要保存在实测日志中。稿件由一个 LaTeX 文件组成，图用 TikZ 绘制。在 `source/` 中运行两遍 `pdflatex -halt-on-error tilings.tex` 即可生成带交叉引用的三页 PDF。[实测日志](../verification/verification.txt) · [LaTeX 源稿](../source/tilings.tex)

## 独立评审与修订

本次全表稿的评审使用 Gemini 4 Neon (XHigh)，模型 ID 为 `gemini-4-neon-xhigh`，新建对话的实际 ID 为 `9ae23b6e-e5bd-47a3-8ae1-5cd8d281bafa`。它与原猜想 28 的协作对话 `3d4c4cca-e6d8-4eba-a038-e4a10b033fe8` 及原单题评审 `55a521c7-1819-455c-9bd2-d83e6ee6303b` 均独立。首次启动后，命令行无法在无交互模式下打开本地材料，返回的正文为空。随后在同一新对话里直接提供稿件、四份源码、原始猜想和实测结果，取得有效的书面审读。文献原文查核、独立运行和查新判断由 Codex 作出。

初审接受定理 1、推论 2 和六式的数学证明，未找到反例。针对初审意见作了以下核查和修订。[初审原始答复](gemini-review.json)

| 意见 | 修订或核查结果 |
|---|---|
| 从平面几何到 Lean 的范围略写得过短 | 正文逐一说明零偏移在指定横带内起砖，四角谓词与几何交点相符，两种列变换生成全板对称群。保留这些环节的手证位置。 |
| 补足任意交点数时的不可铺长度、空板与原 $t=2$ 模块的衔接 | 新增 `legal_length_iff`、`no_board_of_not_dvd`、`zero_length_iff`、`twoMeetingEquiv`，逐一检查公理，并重新构建。 |
| 补严索引、接缝与形式幂级数推导 | 明定 $m\ge1$ 的行对应，给出 $6\nmid n$ 时的零项和 $F(z^6,y)$ 的解释，补明块内唯一水平缝及两种反射的作用。对固定零间隙总长的有限集合应用 Burnside 引理，显式列出猜想 25 的代入式。 |
| 旧结果的归属 | 稿件补列 Rémila 的单块交换及 OEIS 行和 A005418，保留能准确定位的 de Bruijn–Klarner 判据和现代反读计数定理。正文对数学结果的归属由原文核实。 |

首审源稿 SHA-256 为 `7d318c2aa518a479d76edbd33f7cea5e5dc28a7f51acd68db15e12bf3cda59b2`。复核稿为 `0e376c1754a9e316d7b7679fe97118f0cadf5ac02bf0636e5e30ac7c09c069c9`。归档的差异同时包含稿件和全交点数 Lean 模块，已从复核稿反向恢复首审的两个文件并逐字节核对。[两版差异](review-changes.patch)

**终稿复核。** 将修订交回同一独立会话。一次网络握手超时后，按原对话 ID 重送完整差异和实测摘要，CLI 返回有效答复。评审确认初审意见已经处理，接受终稿数学证明及机证范围说明，未发现剩余实质错误。它另行核对了单块弱翻转与本稿参数的关系，以及行和的起始下标。评审没有代为查新或联网核页。它的结论是一次模型审读，期刊的同行评议与公开优先权仍待独立判断。[终稿复核原始答复](gemini-review-final.json)
