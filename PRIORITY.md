# 查新、问题沿革及优先权边界

检索日期为 2026 年 12 月 12 日。核对了英文、中文关键词，论文原文、预印本版本、报告讲义、作者页、图枚举数据库和 GitHub 公开代码。下面的判断限于可取得的材料。内核检查回答的是定理是否由所列基础推出，不能确定发现日期、原创性或同行评审状态。

## 1. 原问题与这里解决的问题

[Jun Yan 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)封面和[报告列表](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/)均标明 Warwick Combinatorics Seminar，2023 年 5 月 19 日。第 4 页从连通目标图出发，第 31 页分别问四环和所有退化度为二的目标图的增长阶。这里的“所有”允许答案依赖于图。没有看到所有图增长阶相同的猜想。这是此次能定位的明确提问日期，讲义首次上传时间未核实。

[Wu 与 Yan，2023 年 9 月 11 日 v1](https://arxiv.org/pdf/2309.05606v1#page=2)的定义 1.3、问题 1.5、定理 1.7–1.9 覆盖一般图。固定图 $H$ 和正整数 $k$，找最小的 $N$，使对每个 $n\ge N$ 和每个总和为 $\binom n2$ 的非负整数 $k$ 元组，都存在一种按该配额给 $K_n$ 边着色且不含彩虹 $H$ 的实现。拷贝允许额外边。若没有这样的 $N$ 则取无穷大。退化度恰二的一般上下界从线性到 $k^{3/2}/\sqrt{\log k}$。最小度至少三的子图是他们线性结论的一个关键假设。该论文没有给出本文的划分分类。

|时间与原始资料|已有研究的范围|
|---|---|
|[Gyárfás 等，2019-03-11 v1，2019-07-26 v4](https://arxiv.org/abs/1903.04380)|三角形情形的颜色分布、可实现性及阈值问题。|
|[Feffer、Fu、Yan，2019-10-30 v1，2020-08-22 v2](https://arxiv.org/abs/1910.13623)|三角形情形的改进界和切分技术。|
|[Yan，2023-03-19 v1，2023-09-12 撤回](https://arxiv.org/abs/2303.10748)|关于三角形阶的单人稿。与合著版本有重合，未作独立重复计数。|
|[QingCaiA，2026-12-12，a07dede](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)|[定义、B 和不可分证明](https://github.com/QingCaiA/rainbow-degeneracy-two/blob/a07deded2c46a91e369bf4df8b7b286421236b9c/Rainbow/Nine.lean)、[线性充分性](https://github.com/QingCaiA/rainbow-degeneracy-two/blob/a07deded2c46a91e369bf4df8b7b286421236b9c/Rainbow/Obstruction.lean)和[三角形与 B 的分离](https://github.com/QingCaiA/rainbow-degeneracy-two/blob/a07deded2c46a91e369bf4df8b7b286421236b9c/Rainbow/Separation.lean)均已形式化。|

**九点最小性是后续结构问题。** 原项目在[中文说明](https://github.com/QingCaiA/rainbow-degeneracy-two/blob/a07deded2c46a91e369bf4df8b7b286421236b9c/README.zh-CN.md)中保留最小性疑问。经 GitHub API 和对应源码核验，该提交的提交者时间为 2026-12-12 14:16:44 UTC。它在核查时公开。提交时间不等同于首次公开时间。此次只对 `Split` 失效的最小阶作答。没有将该具体问题追溯为 2023 年作者已明确提出的命题。前期探索已经提出 A、B、C 和删边预测。本项目独立构建覆盖证书、精确短环分类和无穷族。

## 2. 其他术语下的邻近结果

|原始资料|可比之处与区别|
|---|---|
|[Balogh、Peres、Pete，2005-04-22 v3，定义 1.1](https://arxiv.org/pdf/math/0311125#page=2)|`k-fort` 对连通顶点集逐点限制外邻数。用 `2-fort` 检索左部各分量。还要同时要求两侧都是森林。|
|[Zaker，2011-03-06，第 2 节](https://arxiv.org/pdf/1103.1112#page=3)|`resistant subgraph` 中的内部度不等式在阈值三时给出与单侧外邻上限相关的检索形式。其研究关注动态垄断与激活。|
|[Esperet、Lemoine、Maffray，2014-10-03 v1，2015-03-13 v3](https://arxiv.org/abs/1410.0861)|从无圈着色得到均衡诱导森林划分。没有本题的左侧跨部度条件。|
|[Bonamy 等，2017-07-28](https://arxiv.org/abs/1707.09383)|近二分图的独立反馈顶点集要求一侧独立、另一侧成森林。跨部度没有本题的限制。|
|[Knauer、La、Valicov，2022-07-13 稿](https://www.ub.edu/comb/koljaknauer/fvsdeg.pdf)|退化度或树宽有界时的反馈顶点集大小。只限制删除后剩余的图不能确定被删一侧的内部结构与外邻数。|
|[Gomes、Sau，2019-05-08](https://arxiv.org/abs/1905.03134)；[Neopryatnaya、Verdenko、Voronov，2026-11-19](https://arxiv.org/abs/2611.26556)|`d-cut` 对两侧约束跨部度。后者对至多 $2n-2$ 条边的简单图给出双侧度至多二的非空割。该结论没有两侧无圈要求，不能据此排除本文三图。|
|[Axenovich、Martin，2020-06-25 v1](https://arxiv.org/abs/2006.14466)；[Eagling-Vose 等，2025-02-11 v1](https://arxiv.org/abs/2502.07769)|前者的 `split` 指拆分团的顶点。后者研究由禁子图规定输入类后割问题的复杂度。两者均与直接用有限禁图表刻画本文的谓词有区别。|

## 3. 逐项比较

1. **最小阶、三个同构类、删边极小性和 2-树唯一性。** B 的存在性、构造序和不可分性已有上游 Lean 证明。没有查到同时给出本文完整小阶排除、A 和 C 的作用及三类恰尽的早期结果。图本身可能已有编号或已在其他目的下出现。
2. **有限证明方法。** 补满图的构造属于 Henneberg-I 或 0-extension。Koutschan 于 2016-05-23 创建的 [OEIS A273468](https://oeis.org/A273468)收录无标号计数，Bickle 2026-02-03 的注记关联极大 2-退化图。七、八点的条目是 61、499，与本程序中间表的长度相符。另见 [Larsson 的 nauty 插件，2024-05-01 固定版本](https://github.com/martinkjlarsson/nauty-laman-plugin/tree/58ac60e31ef63a37682ec1df11d95b94d6b13ace)，`-H` 生成这种图。本文不主张发现该图族、首次枚举、首次使用同构消重或首次用剥离验证森林。覆盖结论不以这些外部计数为前提。
3. **短环精确条件。** 查过短圈禁限、无圈着色、顶点荫度和度数受限的诱导森林。限制某一侧的内部度、限制原图围长、对两边都限跨度等方向都需重新核对量词。未定位到同时给出三图的 $(4,3),(3,3),(5,3)$ 临界对和九点内整体分类的论文。
4. **环族、无统一截断和无有限禁图表。** B 提供初始图形和三角形强迫思路。本文使强迫沿任意中心环传播，给出全部严格删边的划分、任意真诱导子图的结论及 $k<m$ 或 $b<m$ 的充要条件。还检索了 `sun graph`、`triangular snake`、环边附加三角形、反链及极小障碍。未定位到处理同一性质并包含这些结果的更强分类。由无界极小障碍排除有限禁图表是通用推理，不单独主张方法新颖。
5. **形式化。** [LeanSMS，2026-08-31 固定版本](https://github.com/leansolving/leansms/tree/8fa708e4c8a00a8951dadc5c0f68863d057fcfab)提供图搜索的逻辑编码、对称性和 LRAT 检查。本文逐层核对嵌入和具体划分，无需 SAT 求解器。未检出同一分类的独立 Lean 工程。没有证明这是首次形式化。

## 4. 检索记录与限制

* 交叉使用 `rainbow H-free`、`prescribed colour distribution`、`degeneracy two`、`one-sided cut`、`two induced forests`、`bounded external degree`、`acyclic feedback vertex set`、`bootstrap percolation`、`resistant subgraph`、`2-fort`、`maximal 2-degenerate`、`Henneberg type I`、`forbidden subgraphs`、`vertex arboricity`、`Lean graph generation` 及中文的退化度二、跨部度、反馈点集、诱导森林、禁子图等。核对了 arXiv 文本、相关 PDF、Warwick 记录及公开代码说明。部分出版页或 DOI 落地页不可读，未据其摘要推断全文排除。
* [OpenAlex W4386655748](https://openalex.org/W4386655748) 的该预印本记录在查询时返回引用数零。[OpenCitations 对该 DOI 的查询](https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2309.05606)也返回空表。OpenAlex 扩展搜索、逐条被引过滤及 Semantic Scholar 遇到 HTTP 429。版本归并、数据库覆盖与收录时滞都会造成漏报，不能据此认定无人引用。
* GitHub 搜索包括仓库名、`induced forests` 与 `cut`、`Henneberg` 与 `2-degenerate`、`Rainbow.Graph.Split`、`nonsplit_threshold` 和 `DegeneracyTwo` 与 `Split` 的 Lean 代码组合。仓库名可命中上游，但代码搜索甚至没有返回已知的上游符号。核对上游使用了官方接口的公开版本及对应源码。搜索空结果是很弱的负证据。
* 未覆盖全部非英语出版物、付费数据库、未公开稿件和未索引代码。相关检索词也可能没有出现在标题或摘要中。没有要求外部同行评议。上述比较不构成世界首创、优先权认证或母题完整解决的声明。
