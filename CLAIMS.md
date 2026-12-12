# 定理与证明对应表

所有名称位于 `SplitNine` 下。`Rings` 是其子命名空间。行号链接指向源码。可在[完整日志](verification/check.txt)内按定理全名查找类型与传递公理。

## 接口和主要结论

|数学陈述|Lean 声明及位置|
|---|---|
|长度至少三的简单闭路，两侧诱导森林与左侧跨部度约束|[Circuit、HasCycle、Valid、Split](SplitNine/Base.lean#L14)|
|退化度**至多**二，检查每个非空诱导子图|[DegTwo](SplitNine/Base.lean#L29)|
|三张代表图的位编码和任意载体上的保邻接双射|[Adj、A、B、C、Iso、Matches](SplitNine/Base.lean#L34)|
|逐点父表对应位编码，B 沿用原例编号|[parentsA、nineParents、parentsC](SplitNine/Structure.lean#L90)，[A_iff_parents、B_iff_nine、C_iff_parents](SplitNine/Structure.lean#L120)|
|代表均对称、无环边、退化度至多二，各有 15 条边|[symA 至 edgesC](SplitNine/Structure.lean#L16)|
|三图度五点数为 2、3、1，两两不同构|[iso_degreeFive、degreeFive_ABC、nonisoAB、nonisoAC、nonisoBC](SplitNine/Structure.lean#L69)|
|任意编号的 2-树判别，排除两个诱导四环|[TwoTreeOrder、TwoTree、orderB](SplitNine/Structure.lean#L125)，[square_excludes_twoTree](SplitNine/Structure.lean#L163)，[twoTree_iff_B](SplitNine/Structure.lean#L209)|
|三图不满足判据及精确短环参数|[spectrumA、spectrumB、spectrumC、badA、badB、badC](SplitNine/Negative.lean#L458)|
|任意有限载体，至多九点的双向分类|[classification](SplitNine/Results.lean#L40)|
|至多八点必可分，所有不可分图至少九点，存在达到下界的 2-树|[through_eight、sharp_order](SplitNine/Results.lean#L48)，[attained](SplitNine/Results.lean#L100)|
|达到最小阶时唯一匹配、15 边、任意删一边可分、是 2-树当且仅当匹配 B|[nine_structure](SplitNine/Results.lean#L59)，[unique_match](SplitNine/Structure.lean#L234)|
|两侧禁环长度参数的完整分类，左 5 右 3 足够|[Truncated](SplitNine/Negative.lean#L17)，[truncated_classification、short_cycles_suffice](SplitNine/Results.lean#L70)|

## 覆盖和极小性

|推理环节|Lean 声明及位置|
|---|---|
|删边、删点和嵌入下拉|[truncated_pull、matches_truncated](SplitNine/Negative.lean#L65)，[bounded_split、split_pull](SplitNine/Cover.lean#L14)|
|位掩码和证书检查器|[peel、pairs、relabel、terminal](SplitNine/Checks.lean#L17)，[aligned_sound](SplitNine/Checks.lean#L56)|
|剥离验证推出可分|[cycle_neighbors](SplitNine/Peeling.lean#L10)，[positive_sound](SplitNine/Peeling.lean#L102)|
|给任意至多两个邻居补足一对，处理重编号和空载体|[Fits.reindex、pair_mem、extend_fits](SplitNine/Cover.lean#L33)，[link_sound、start、advance、advance_layer](SplitNine/Cover.lean#L114)|
|所有层的计算证书，全部末层分支的语义|[Data.T2 至 T7、Data.complete](SplitNine/Data.lean)，[terminal_sound、finish](SplitNine/Cover.lean#L180)，[covered](SplitNine/Results.lean#L29)|
|逐边删去，保持其余邻接，检查所有 45 个单边删除|[Drop、Critical、checkDrops_sound](SplitNine/Deletion.lean#L11)，[criticalA、criticalB、criticalC](SplitNine/Deletion.lean#L55)|
|非可分子图必须覆盖每条边和每个顶点，严格删边都可分|[rigid、critical_match、matches_critical、strict_subgraph](SplitNine/Deletion.lean#L64)|

## 任意阶结果

|数学陈述|Lean 声明及位置|
|---|---|
|环族的定义、简单性、阶数和退化度|[Rings.E](SplitNine/Rings.lean#L54)，[symmetric、loopless、size、degeneracy](SplitNine/Rings.lean#L80)，[exact_degeneracy](SplitNine/Rings.lean#L453)|
|左侧禁三角形就迫使中心同侧，得出不可分|[orbit、centre_circuit](SplitNine/Rings.lean#L137)，[force_next_of_triangles、obstruction](SplitNine/Rings.lean#L207)|
|消去辅助顶点，任意真生成子图可分，首个成员为 B，阶数无界|[forest](SplitNine/Rings.lean#L270)，[edge_minimal](SplitNine/Rings.lean#L430)，[three_matches_B、unbounded](SplitNine/Rings.lean#L473)|
|每个真诱导子图可分，不存在有限禁图表，允许混用普通和诱导子图|[Rings.proper、Occurs、Characterizes、no_finite_list](SplitNine/Forbidden.lean#L11)|
|环族的精确双参数公式，全类无固定有限环长上限|[through_centres、long_of_separated](SplitNine/RingSpectrum.lean#L19)，[spectrum、no_uniform_cutoff](SplitNine/RingSpectrum.lean#L81)|

## 验证和范围

* [Audit.lean](Audit.lean) 逐项输出公开定理类型及公理。[Replay.lean](Replay.lean) 另建只含外部依赖的环境，重放全部项目声明，并在重放结果上做公理闭包审计。
* [generate.py](generate.py) 提供确定性搜索。输入表的每个必要性质由 Lean 证明。表中是否存在重复代表不影响覆盖。生成器的运行次数、候选总数、自同构数及枚举时耗均不作为研究定理。
* 本项目没有引入彩虹配额阈值作为新结论。[上游定理](https://github.com/QingCaiA/rainbow-degeneracy-two/blob/a07deded2c46a91e369bf4df8b7b286421236b9c/Rainbow/Obstruction.lean)仅作为研究背景。
