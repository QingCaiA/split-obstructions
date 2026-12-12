# Smallest obstructions to a one-sided forest partition

**QingCaiA · 12 December 2026**

Research and formalization assisted by OpenAI Codex. [Lean statement index](CLAIMS.md) · [Sources and scope](PRIORITY.md)

## Abstract

We study a partition criterion arising from a sufficient condition for linear rainbow-avoidance thresholds. In simple graphs of degeneracy at most two, the minimum order of a failure is nine. There are precisely three failures of that order up to isomorphism. All are edge-critical, with fifteen edges, and just one is a 2-tree. We classify a two-parameter relaxation on the same range. A cycle with two successive triangular attachments per edge yields arbitrarily large minimal obstructions with an exact two-parameter formula. Neither a finite list of forbidden subgraphs, even allowing induced tests, nor a fixed pair of cycle length cutoffs suffices throughout the class.

## 1. The property

Let $G$ be a finite undirected simple graph on $X$. We allow the empty graph and disconnected graphs. Say $G$ **splits** if some $L\subseteq X$ satisfies all of the following, writing $R=X\setminus L$.

* Both $G[L]$ and $G[R]$ are forests.
* Every $x\in L$ has at most two neighbours in $R$.

Either side can be empty. A cycle is simple and has length at least three. Let $T_G(k,b)$ impose the same crossing restriction and forbid cycles of lengths at most $k$ in $G[L]$ and at most $b$ in $G[R]$, for $k,b\in\mathbb N$ including zero. A graph is 2-degenerate if every nonempty induced subgraph has a vertex of degree at most two. A 2-tree starts at an edge and adds vertices with exactly two earlier neighbours, adjacent to one another.

The split criterion and the nine-vertex example B originate in [the parent project](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c). Its threshold theorem gives the motivation. We do not address its converse or classify the growth rates in the [general question](https://arxiv.org/pdf/2309.05606v1#page=2).

## 2. The small graphs

**Theorem 1.** A 2-degenerate graph of order at most nine fails to split exactly when it is isomorphic to A, B or C below. Each has fifteen edges and splits after any edge deletion. Exactly B is a 2-tree.

![The three labelled graphs, with degree-five vertices highlighted](three.svg)

Start with edge $01$. Entry $uv$ in column $j$ specifies precisely the earlier neighbours $u,v$ of vertex $j$.

|Graph|2|3|4|5|6|7|8|
|---|---|---|---|---|---|---|---|
|A|01|01|01|02|12|34|34|
|B|01|01|12|20|03|14|25|
|C|01|01|02|12|23|45|45|

**Theorem 2.** On the same domain, $T_G(k,b)$ fails exactly if $b\ge3$ and at least one row below applies.

|Isomorphism type|Required $k$|Left witness at one less, valid for every $b$|
|---|---|---|
|A|$k\ge4$|0, 2, 3, 4, 6, 7|
|B|$k\ge3$|0, 1, 2, 3, 4, 5|
|C|$k\ge5$|0, 1, 4, 5, 6, 7|

In particular the existence of a split is equivalent here to $T_G(5,3)$. The equivalence compares existence statements.

### 2.1. Proof on the three graphs

The largest label in any nonempty subset has at most two neighbours in the subset. Direct counts give two, three and one vertices of degree five in A, B and C respectively. This invariant distinguishes the three. B has adjacent parents at each step and uses the labelling of the earlier example. A has an induced square on $3,7,4,8$ in cyclic order. C has one on $4,7,5,8$. In any proposed construction order the latest square vertex would have two nonadjacent earlier neighbours. See [Structure](SplitNine/Structure.lean).

For the upper side of the table of feasible partitions, check the displayed witnesses. Their right sets are independent. For $b<3$ put every vertex on the right. For the exclusion direction [Negative](SplitNine/Negative.lean) supplies three explicit decision trees. Each question asks whether a particular vertex belongs to $L$. At every leaf one of the following contradictions is verified from the graph and membership facts.

1. A specified left cycle has length at most the row threshold.
2. A specified triangle is on the right.
3. A specified left vertex has three distinct right neighbours.

These are finite proofs by cases with no invocation of a search oracle. Monotonicity of the cycle restrictions gives the full parameter range on each representative. For the deletion check we exhibit a valid split for every single-edge deletion of each graph using the positive certificates below.

### 2.2. Why the finite proof covers every input

An injection preserving edges allows a split of the host to be pulled back. A cycle would map to a cycle of the same length, and three distinct neighbours across the cut would remain distinct. This also works for $T(k,b)$.

Maintain a list of hosts at each stage $d$. The invariant states that every 2-degenerate input of order **at most** $d$ has an edge-preserving injection into some host on slots $0,\ldots,d-1$. All slots live in a common nine-element type. At $d=2$ use a single edge. For a nonempty input of order at most $d+1$, remove a vertex of degree at most two. Embed the remaining graph by the invariant. Enlarge the set of images of the removed vertex's neighbours to two distinct slots among the first $d$. There is room even when the input has fewer vertices than available slots. Put the removed vertex at $d$ and join it to those slots. The empty case has an immediate injection.

For each listed host and **every** pair $i<j<d$, the intermediate certificate points to a host of the next stage and verifies an injective, edge-preserving relabelling on all $d+1$ slots, or exact equality. For $d=8$ the certificate instead supplies a split or an injection into a representative. Thus no search claim concerning canonical labellings, automorphism groups, the number of isomorphism classes or the total number of inputs enters the proof. The invariant and the terminal step are in [Cover](SplitNine/Cover.lean), with [kernel-reduced data](SplitNine/Data.lean).

For a non-splitting input, an embedding into a representative must cover every edge. If either orientation of a host edge were missed, symmetry and a split of its deletion would give a pullback. Each host has no isolated vertex, so edge surjectivity forces vertex surjectivity. Injectivity then also reflects edges. This upgrades the embedding to an isomorphism, including for inputs with unused slots. [Deletion](SplitNine/Deletion.lean) proves this argument. The domain-wide conclusions of both theorems follow in [Results](SplitNine/Results.lean).

### 2.3. What the checker reads

A natural number encodes adjacency in bit $9i+j$. Equality and injection checks work on this relation. For a positive certificate the low nine bits specify $L$. The remaining data consist of successive groups of four hexadecimal digits, least significant first. Each group gives a vertex, one allowed same-side neighbour still present and two allowed right neighbours. The checker intersects the corresponding row with the remaining mask for the same-side test. It checks right neighbours of a left vertex against the **full** right side. Every vertex must be removed before acceptance.

If a monochromatic cycle existed, its first removed vertex would still have two distinct same-side neighbours. The [soundness proof](SplitNine/Peeling.lean) works on the mutual part of the encoded relation, so even symmetry of intermediate masks need not be assumed. For a deletion the checker toggles the two ordered bits of a present edge, and the proof verifies preservation of every remaining incidence. [Checks](SplitNine/Checks.lean) defines the Boolean operations. Python supplies data only.

## 3. An infinite family

**Theorem 3.** For $m\ge3$ let $R_m$ have three distinct vertices $x_i,p_i,r_i$ per index modulo $m$. For each $i$ take the edges

$$
x_i x_{i+1},\quad x_i p_i,\quad p_i x_{i+1},\quad x_i r_i,\quad p_i r_i.
$$

Then $R_m$ has order $3m$, degeneracy exactly two and no split. Every proper spanning subgraph and every proper induced subgraph splits. The initial member $R_3$ is B. Moreover

$$
T_{R_m}(k,b)\quad\Longleftrightarrow\quad k<m\ \lor\ b<m.
$$

**Forcing.** Remove the $r$ vertices, then the $p$ vertices, then the centre cycle for the degeneracy bound. The centre cycle supplies the lower bound. If $k\ge3$ and $x_i$ is left, both $x_i x_{i-1}p_{i-1}$ and $x_i p_i r_i$ require a right neighbour of $x_i$. These two neighbours differ, and neither can be $x_{i+1}$. Consequently $x_{i+1}$ must be left. Iteration around the cycle forces all centres to be on the same side. When $k,b\ge m$ this is impossible.

If $k<m$, put the centres and all $r$ vertices on the left. If $b<m$, put just the centres on the right. In either construction the side without centres is acyclic and any cycle on the other side uses all the centres. A left centre can have only $p_{i-1},p_i$ as right neighbours. A left $p_i$ can have only the two incident centres on the right, and $r_i$ has just two neighbours. This proves both directions of the formula. See [RingSpectrum](SplitNine/RingSpectrum.lean).

**Minimality.** In each row take all $r$ vertices left and use the indicated placement for the others.

|Missing edge|Left centres|Left $p$ vertices|
|---|---|---|
|$x_i x_{i+1}$|none|all|
|any edge of $x_i p_i r_i$|$x_i$|all|
|$p_i x_{i+1}$|$x_i,x_{i+1}$|all except $p_i,p_{i+1}$|

Here is the elimination argument in [Rings](SplitNine/Rings.lean). On a proposed cycle an $r_j$ would require both $x_j,p_j$ on that side. Continuing from $p_j$ would require either the complete private triangle or also $x_{j+1}$ on that side. The placements exclude both possibilities. Once the $r$ vertices are excluded, a $p_j$ on a cycle needs both centres, again excluded by the placements. A remaining cycle must use every centre and every central edge, which the table prevents. The crossing check for $p_j,r_j$ uses that every $r_j$ is left. In the second row the only possible right neighbours of the left centre are the two adjacent centres. In the last row the two possible pairs are $x_{i-1},p_i$ and $x_{i+2},p_{i+1}$, using the missing edge. Any further edge deletion preserves the same split. Removing a vertex can be treated by first isolating it, since every vertex has a neighbour.

**Theorem 4.** No finite forbidden-pattern list characterizes splitting on simple 2-degenerate graphs. A pattern may specify ordinary or induced subgraph occurrence, independently for each list entry. There is also no fixed pair of finite cycle cutoffs giving an equivalent test.

For a proposed list take a ring larger than the order of every entry. Failure would produce an occurrence. Its image lies in a proper induced subgraph, which is still 2-degenerate and still contains that occurrence, yet splits. This contradicts the characterization. For the cutoff assertion take $m$ larger than both cutoffs and apply Theorem 3. See [Forbidden](SplitNine/Forbidden.lean) and [RingSpectrum](SplitNine/RingSpectrum.lean).

## 4. Scope

The three graphs describe the first failures of this particular criterion. The ring construction does not purport to list every larger minimal obstruction. All results here concern vertex partitions. Threshold statements attributed to earlier work are not counted as results of this paper. [Priority review](PRIORITY.md) · [Licensing](NOTICE.md)
