# The missing ninth · Rigidity, completion and a gap

Julian the Assayer · 18 December 2026 · [PDF](The-Missing-Ninth.pdf) · [Proof replay](Replay.md)

**An optimal eight-point board has exactly four legal extensions. Their scores are 6, 10, 10 and 18. Even if we forget how a nine-point board was made, its score is either 6 or at least 10. At 10 there is exactly one point whose deletion restores an optimal eight.**

![Four choices for the ninth point. The scores are 6, 10, 10 and 18.](Four-extensions.png)

## What is being counted

Start with [Yang, Liu, Li and Deng, Theorem 3.3](https://arxiv.org/pdf/2612.23626v2#page=5). Keep (b)–(e) and the strict orientation version of (g). Allow both UUU and DPU. We study the resulting finite graphs. An added vertex has no asserted interpretation as a quantum basis.

The P and D labels on distinct pairs, each extended by equality, partition the points into rows and columns. Each row meets each column at most once. Rule (c) caps columns at three. Give each P pair one arrow. Every P triangle must be cyclic. On four points some vertex has two arrows pointing the same way relative to it, which forces a transitive triangle. Thus rows also have size at most three. A pair is U exactly when the two points differ in both coordinates.

The score $u$ counts unordered triples with three different rows and three different columns. The original labels and all arrows stay fixed during extension. The new label is specified. Reordering rows or columns changes no graph. We retain every vertex label and never identify a cycle with its reverse.

## Where rigidity comes from

For each point $i$, let $r_i,c_i$ be the sizes of its row and column, including the point itself. Put $a_i=3-r_i$, $b_i=3-c_i$, and $H=\sum_i a_i b_i$. For either partition write $S$ for the sum of its deficits, $M$ for the sum of their squares, and $L$ for its number of classes. Subscripts $R,C$ distinguish the partitions. Then

$$
M+2n=6L.
$$

Indeed a class of size $k$ contributes $k((3-k)^2+2)=6$ for each $k=1,2,3$. This makes small deviations from the best possible score discrete.

Count ordered triples, allowing repeated points initially. Call a pair close if it shares a row or column, including an equal pair. Each point has $t_i=r_i+c_i-1$ close neighbours. Exclude close pairs by inclusion-exclusion. The three one-pair terms cost $3n\sum_i t_i$, and the three two-pair terms restore $3\sum_i t_i^2$. Three mutually close points all lie in one row or one column. That final correction is $\sum_i(r_i^2+c_i^2-1)$, subtracting the repeated point counted twice. The survivors are precisely the six orderings of each UUU triple. Expanding gives

$$
6u=n(n^2-15n+58)+2(M_R+M_C)+6H+3(n-8)(S_R+S_C).
$$

**At eight**, substitution gives $u=2(L_R+L_C)-8+H$. Each partition has at least three classes. If either has four or more, then $u\ge6$. With exactly three of each, eight distinct cells occupy a board of nine. The unique missing cell lies at the intersection of the two short lines. Thus $H=0$ and $u=4$. This proves rigidity and excludes score five.

**At nine**, the formula becomes $6u=36+2(M_R+M_C)+6H+3(S_R+S_C)$. All corrections are nonnegative. Equality requires all lines to be triples, which fills the board. Each of the six permutations of the columns gives one all-U triple.

## The four extensions

A new point joins either a whole existing row or a new singleton row. A full row cannot accept it. Its only old-row option is the short row, and likewise for columns. The two short lines are disjoint, so all four choices work. If the short row contains $x\to y$, the only possible new arrows are $y\to9$ and $9\to x$. A singleton row adds no arrows.

A new all-U triple consists of point 9 and two old points that avoid its row and column and differ in both coordinates. There are already four old triples.

| Joins short row | Joins short column | New triples | Total |
| --- | --- | --- | --- |
| Yes | Yes | Two diagonals of a two-by-two square | **6** |
| Yes | No | $3\cdot2$ choices across the two full rows | **10** |
| No | Yes | $3\cdot2$ choices across the two full columns | **10** |
| No | No | $28-7-7$ old U pairs | **18** |

Exactly one extension attains six. Deleting a specified point of any full board leaves a punctured board, including the surviving arrows. Completion and deletion are inverse maps on these labelled optima.

## Why the gap holds globally

An extension count alone leaves open a possible score seven, eight or nine on a graph with no optimal deletion. The deficit identity closes that gap.

For either partition of nine, $M=6(L-3)$. If it has $s$ singleton classes and $p$ pairs, then $M=4s+2p$ and $S=2s+2p$. A nonzero $M$ is at least six. This forces $S\ge4$, since $S<4$ would allow at most one singleton or one pair. One nonfull partition therefore costs at least $2\cdot6+3\cdot4=24$ ordered triples, or four unordered ones.

At ten exactly one side pays this cost. The equations $M=6$ and $S=4$ force one singleton and one pair, hence classes of sizes $3,3,2,1$. The other side has sizes $3,3,3$. Conversely these profiles give ten because $H=0$. Deleting the singleton leaves three rows and three columns and hence an optimum. Deleting any other point leaves the singleton intact, which contradicts eight-point rigidity.

There are $9!/(3!)^2$ labelled full boards and two cycles per row, giving **80,640** oriented optima at either size. Choose the label of the unique deletion, one of those optimal eights and one of the two score-ten extensions. The result is **1,451,520** labelled score-ten graphs. These integer totals are a counting argument with an exact Python cross-check. The Lean theorems establish the structures, spectra and uniqueness.

## Beyond nine

For $3\mid n$ and $n\ge9$, write $B=n(n^2-15n+58)/6$. A nonfull partition still has $M\ge6$ and $S\ge4$. The same formula gives $u=B$ when every class is a triple and $u\ge B+2(n-7)$ otherwise. This dichotomy is proved in Lean.

Here is a paper construction attaining both values. Take $k=n/3$ rows and columns indexed modulo $k$. Put points in columns $i,i+1,i+2$ of row $i$, with each row cyclically oriented. Every class has size three. Split one row into a pair and a singleton, retaining the arrow within the pair and changing the two other old row edges to U. Columns remain full. Now $M_R=6$, $S_R=4$ and $H=0$, so the difference is exactly $2(n-7)$. The general construction is separate from the kernel-checked nine-point witness.

## Scope and related work

A point can equally be read as an edge between a row and a column of a simple bipartite graph of maximum degree three. The score is the number of matchings of size three. The strict arrows are additional data on the row side.

* **Counting method.** Farrell, Guo and Constantine, [On matching coefficients](https://doi.org/10.1016/0012-365X(91)90369-D), Discrete Mathematics 89 (1991), 203–210, give low-order matching coefficients and a complement-triangle formula. Friedland, Krop and Markström, [Theorem 8.1(3)](https://arxiv.org/pdf/0801.2256#page=22), give the regular bipartite three-matching count. Their cubic specialization gives the baseline above. We make no originality claim for these counts.
* **Specific problem.** The MUB7 [v2 source](https://arxiv.org/abs/2612.23626v2) forbids the UUU triples we minimize. The [authors’ graph file](https://github.com/OIerYangJZ/mub7-uniqueness-lean/blob/927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0/MUB7Graph.lean) formalizes their setting. A targeted search through 18 December 2026 for the MUB7 relaxation, subcubic bipartite three-matchings, punctured boards and labelled completion did not locate this combined strict-arrow spectrum and recovery statement. Equivalent results may exist under other terminology. No priority claim is made.

See the [Lean theorem map and replay instructions](Replay.md) and the [original geometric argument](README.md).
