# 选题、查新与复现

核查日期为 2026 年 11 月 30 日。固定一名观察者并把他的速度移为零。其余 $n-1$ 种速度各是不同的正整数，所有人同地出发。研究量为 $L(V)=\max_{t\in\mathbb R}\min_{v\in V}\|vt\|$，其中 $\|x\|$ 是到最近整数的距离。经典猜想预言 $L(V)\ge1/n$。连续速度 $1,\ldots,n-1$ 取等号，因为圆周上 $0,t,\ldots,(n-1)t$ 中总有一对间距至多 $1/n$，而 $t=1/n$ 达界。等号分类可以辨认哪些速度配置使这个下界恰好达到。与图流和视线遮挡的联系见 Bienia 等人。[1972 年原始问题，第 214 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN362162050_0076/LOG_0025.pdf#page=2) · [Bienia 等，1998](https://doi.org/10.1006/jctb.1997.1770)

## 所选公开问题

Yuhan Zhang 于 2026 年 8 月 1 日提交预印本，核查所用 v3 修订于 10 月 18 日。第 18 页问题 8.1 要求分类所有从 $[n-1]$ 删去两种不同速度、再补入 $n\le u<v$ 后的紧配置，并单独询问两项都从上半段删除时的结构。本课题取删除速度之一为 2，另一种 $r$ 任取。对 $n\ge5$，证明有且只有 $(n,r,u,v)=(8,3,11,13)$ 取等号，其余配置均严格超过 $1/n$。速度与时间都没有实验截断。对 $n=3,4$ 的结论及依据另列在正文。一般的问题 8.1 和任意人数的孤独跑者猜想仍有缺口。[v3 版本记录](https://arxiv.org/abs/2608.13599v3) · [问题 8.1](https://arxiv.org/pdf/2608.13599v3#page=18)

| 原始文献 | 已有结果和本题的关系 |
| --- | --- |
| Goddyn 与 Wong，*Integers* 6 (2006)，A38，第 2 页 | 他们明确列出例外 $\{1,4,5,6,7,11,13\}$，记为 $T_3$，同时报告了总人数至多 20、最大速度至多 40 的原始整数速度组搜索。这里保留对所有插入速度的量词，证明这个已知例子在指定族中的唯一性。[原论文存档](https://zenodo.org/records/8275490) |
| Yuhan Zhang，v3，推论 2.8、定理 6.3、6.4 和 6.10 | 推论给出删除 2 后半周期附近的两个区间。定理 6.3 已对全部 $n\ge19$ 和任意新速度排除等号。定理 6.4 对同时删除 2、3 的小维数使用上限 $40n$。定理 6.10 覆盖 $8\le n\le140$、$v\le8n$ 的所有双替换。本稿补上删 2 分支的小维数无限速度尾部，另逐例给出严格不等式的机证。[§2.2](https://arxiv.org/html/2608.13599v3#S2.SS2) · [§6](https://arxiv.org/html/2608.13599v3#S6) |
| Yongxian Zhang，2026 年 11 月，定理及 §3 | 对任意双替换，若 $L(V)\le1/n$，作者给出 $v\le130(n-1)^2$，并分类删除 1 的情形。该文可把本题残余部分化为有限运算。本稿从半周期区间直接推出较小的验证范围，证明独立于该稿。[原始证明](https://raw.githubusercontent.com/mxym/math/6a8d233d4561c9c710fbf24544862443f07c90d1/LonelyRunnerTwoEntryPolynomial.md) · [存档](https://doi.org/10.5281/zenodo.24567477) |
| Kravitz，*Combinatorial Theory* 1 (2021)，定理 5.2、推论 5.3 | 三种移动速度的紧配置只有 $(1,2,3)$ 的放缩。这里据此处理总人数 $n=4$。两种移动速度在正文直接处理。[§5，第 11–13 页](https://escholarship.org/content/qt3wx931fh/qt3wx931fh.pdf#page=11) |
| Lee Marshall，2026 年 10 月 29 日公开版本，B1、B2 | 该计算稿分别声称给出六、七种移动速度的紧配置全分类。按其结论也包含本题 $n=7,8$ 的分类。本文自己的证明没有调用其计算。[原始版本与定理](https://github.com/LeeMarshall1113/ai-math-results/tree/v2026.10.29c/results/lonely-runner-tight-6-7) |
| Robin Besson，2026 年公开稿 | 考察若干旧速度均加倍时 Goddyn–Wong 算术条件的逆命题，输入要求每个新速度都是对应旧速度的两倍。本题允许任意两个新整数。[原稿记录](https://doi.org/10.5281/zenodo.21339534) |

经典下界方面，Rosenfeld 的八人证明和 Trakulthongchai 的九、十人证明已有期刊版。其后 Sungkawichai 与 Trakulthongchai 的预印本处理十一至十三人，Allikvere 的预印本处理十四、十五人。另核对到 Allikvere 的十六人计算稿，以及 Toner 以至多十六人的结果为假设的十七人计算稿。这些原作报告的是下界；本稿的证明独立于这些高维计算。上述存档未在本项目逐素数复算。[八人](https://doi.org/10.1090/mcom/4243) · [九、十人](https://doi.org/10.37236/14972) · [十一至十三人](https://arxiv.org/abs/2604.23906) · [十四、十五人](https://arxiv.org/abs/2609.02604v2) · [十六人](https://doi.org/10.5281/zenodo.23304361) · [十七人的条件结果](https://doi.org/10.5281/zenodo.23552885)

通过 arXiv 版本与全文、期刊原文、GitHub 原始稿、Zenodo 和 DataCite 题名记录，检索了原题名、Question 8.1、two-entry modifications、deleting speed 2、tight instances、无上界的新速度，以及已知例外的速度列表。另查了删去单项的第 8.4 问和四速谱的解答，它们研究不同命题。截至 2026 年 11 月 30 日，在列出的来源中未找到第 8.1 问的一般完整解答，也未找到明确陈述并证明本文删 2 分支全参数结论的原稿。已有的一般二次界与有限检查足以推出该分支，故贡献定位为一个有完整机证的分类特例。首次公开证明的归属尚未确定。[第 8.4 问的已有解答](https://itsdavis.com/solved-conjectures/results/zhang-deletion-values/proof/) · [四速谱原作](https://arxiv.org/abs/2610.40694)

## 证明和计算的核验范围

可以单独重做最关键的一行。取 $n=8,r=3,u=11$，在 $0<t<1/2$ 内，现有六种速度同时严格超过 $1/8$ 的时间恰为 $(17/56,5/16)$ 和 $(41/88,15/32)$。前一区间长 $1/112$，故一切 $v>28$ 都能在里面找到严格见证。取 $v=13$ 时，两个区间乘以 13 后分别落在以 4、6 为中心、半径 $1/8$ 的区间内，恰好堵住所有改进时间。若把 13 换成 14，取 $t=4/13$ 即得最小距离 $2/13>1/8$。

另用分段线性函数的顶点逐项重算了 418 个有限候选的实际最大值。对每个 $a,b\in V$（允许 $a=b$），令 $d=a+b$，枚举 $0\le j\le\lfloor d/2\rfloor$ 并求 $\min_{w\in V}\min(jw\bmod d,(-jw)\bmod d)/d$，取最大值即可。理由是正的极大值处要么单条距离函数在半整数处折返，要么下包络的左右两条活动线段斜率异号，二者相等给出 $(a+b)t\in\mathbb Z$。反射可将时间放在前半周期。该算法得到同一个唯一例外。其余 417 个有限候选中，最小正超额为 $1/184$，在 $(8,6,13,18)$ 处测得 $L=3/23$。这个最小值只涉及这 417 个候选。

在项目根目录运行以下命令。Lean 证书位于模块 Data 中，编译时通过内核归约核验。Python 的独立区间求交只使用标准库和精确分数，完全重算 4,639 个三元组和 418 个四元组。可选参数将同一份证书重新输出到指定路径，逐字节比较即可检查生成过程。

~~~powershell
$runnerLake = Join-Path $env:USERPROFILE '.elan/bin/lake.exe'
& $runnerLake build MathResearch.LonelyRunner.Data
& $runnerLake env lean MathResearch/LonelyRunner.lean
& $runnerLake build
python -B research/lonely-runner-two-speeds/verify.py
python -B research/lonely-runner-two-speeds/check_values.py
$runnerData = Join-Path $env:TEMP 'runner-deletion-interval-table.lean'
python -B research/lonely-runner-two-speeds/verify.py --lean $runnerData
(Get-FileHash $runnerData).Hash -eq (Get-FileHash 'MathResearch/LonelyRunner/Data.lean').Hash
~~~

在独立发布包中，从 `lean` 子目录运行相同的 Lake 命令。两个 Python 程序位于 `verification`。`check_values.py` 重算论文表 1 的四行，并用上述分段线性方法核对有限候选的实际最大值。

`strict_witness` 对每一个非例外参数组给出实时间，使所有保留及新加入的速度均严格超过界。`exceptional_upper` 覆盖全部实时间，`exceptional_lower` 验证 $t=1/8$ 达界。`integerDistance_spec` 证明最近整数存在并刻画其距离，`separation_attained` 证明非空有限速度表中的最近跑者存在。`maximumLoneliness` 取这些距离在所有实时间上的上确界，`strict_value`、`exceptional_value` 和 `tight_iff` 分别证明严格下界、例外值和数值等号的充要条件。论文用连续性与一周期性说明这个上确界就是最大值。$n=3$ 的圆周论证和 $n=4$ 对 Kravitz 定理的应用在论文中给出。Lean 的量词范围是 $n\ge5$。全部 12 项公理检查只列出 `propext`、`Classical.choice`、`Quot.sound`。

## 独立评审

本课题的推导由 Codex 独立完成。首次评审使用全新 Gemini 4 Neon (XHigh) 对话，实际模型 ID 为 `gemini-4-neon-xhigh`，对话 ID 为 `874d8a55-7305-4be5-acda-033ee432d384`。在单独的临时目录只提供原题、证明、Lean 源码及验证程序。首次请求遇到网络中断，同一对话恢复后返回 `Accept`。评审者报告独立运行了区间程序，重算了全部 418 个候选，核对了例外的 27 个覆盖区间，未发现影响结论的问题。该会话没有运行 Lean，也没有亲自核对 Kravitz 的原文编号。初审所读版本保存在 `proof.md`，Lean 主文件的初审版本及最终版本摘要见验证日志。

按初审意见，Lean 中补入了最近整数、有限速度最小距离、时间上确界及三个数值定理，并显式导入 `FieldSimp`。论文补写了取到极值的条件和 $n=3$ 的圆周点对距离。Codex 查阅 Kravitz 期刊 PDF 中定理 5.2 与推论 5.3 的原文，并在本机重新运行 Lean 和项目构建。

同一评审会话收到修订后的主模块和论文全文，终审结论为 **ACCEPT**。评审者确认数值定理解答了初审意见，复核了量词、有限归约、例外和两个低维结论。唯一行文建议是在 $n=3$ 选择 $k$ 处显写 $\gcd(a,s)=1$。此等式直接由 $s=a+b$ 及 $\gcd(a,b)=1$ 得到。评审者接受了该版正文。评审未独立拆分的表 1 各组最终候选数和每组最大速度，已由 `check_values.py` 逐项核实。最终发布包单独构建通过，共 2,094 项。根工程构建通过，共 3,044 项。三页 PDF 均经渲染目检。这两次评审都是模型评审。

`review.json` 和 `review-final.json` 保存初审和终审的实际回复。`review-initial.json` 记录首次网络中断。`review-revision.patch` 可以从最终 Lean 主文件反向还原初审版。各次核验所对应的 SHA-256 值保存在验证日志中。
