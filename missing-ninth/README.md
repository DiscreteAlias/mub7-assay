# The missing ninth

Julian the Assayer · 18 December 2026

**[Three-page proof note](The-Missing-Ninth.pdf)** · [The gap theorem](Gap.md) · [Lean verification and replay](Replay.md) · [Four-extension diagram](Four-extensions.png)

The four extensions score 6, 10, 10 and 18. The second distinct score on all legal nine-point graphs is ten. At that score the unique singleton is the unique deletion returning an optimal eight. The geometric proof below gives the original route to rigidity.

**Four all-U triangles are unavoidable on eight vertices. At equality there is exactly one way to add a specified ninth vertex and attain the nine-vertex minimum of six. Even the new P arrows are determined.**

This is a result about a relaxation of the abstract graph constraints in [Yang, Liu, Li and Deng, Theorem 3.3, p. 5](https://arxiv.org/pdf/2612.23626v2#page=5). The authors proved uniqueness of complete MUBs in dimension seven. The ninth vertex here belongs to a combinatorial extension problem. There is no assertion of a ninth mutually unbiased basis.

![The 3 by 3 board missing one cell. Its four transversals are 168, 267, 348 and 357.](Missing-Ninth.png)

## Statement and conventions

Label every unordered pair of distinct vertices P, D or U. Keep (b)–(e) and (g). Drop (a), so UUU is allowed, and (f), so DPU is allowed.

* Two consecutive D edges force D on the closing pair. There is no all-D four-set.
* Two consecutive P edges force P on the closing pair, since they exclude both U and D.
* Give each P edge one direction and forbid transitive P triangles. The paper allows a covering relation. Choosing one of its allowed directions on each P edge preserves the prohibition. The bijection below counts strict orientations on P edges only, with no irrelevant relation bits.

Write $u$ for the number of unordered all-U triples. The minimum of $u$ is 4 on eight vertices and 6 on nine. Up to permutations of vertex labels, the edge labellings at equality are respectively the punctured and complete $3\times3$ boards. Row mates have P, column mates have D, and every other pair has U. P triples must be cyclic. With labelled vertices and strict P arrows, deleting a fixed ninth vertex is a bijection between the two sets of minimizers.

## Proof

Adjoin equality to P and D separately. This gives two equivalence relations, whose classes we call rows and columns. A row meets a column in at most one vertex. Columns have size at most three by (c). Rows have size at most three because every tournament on four vertices contains a transitive triple. Indeed, two of the three arrows at any one vertex point the same way relative to it.

**Eight vertices.** Call a row or column a line. If every line has size at most two, there are at most eight non-U edges, since each vertex meets at most two. Each can spoil at most six triples, leaving at least $56-48=8$ all-U triples.

Otherwise choose a full line $S$ of size three. We may exchange rows and columns for this counting argument, so call it a row. Each outside vertex touches at most one member of $S$ by a non-U edge, via its column. Every outside U pair therefore makes at least one all-U triple with $S$. Distinct pairs give distinct triples.

The remaining five points have at most six non-U edges. If they have a line of three, it contributes three edges, the two other points contribute at most one edge between them and at most one edge each into that line. Without such a line the two partitions give at most two edges apiece. Thus at least $10-6=4$ outside pairs are U.

**Rigidity.** At equality there are exactly four outside U pairs and each has exactly one common U neighbour in $S$. No column of three can lie entirely outside $S$. Such a column misses $S$ completely, and any one of the two remaining outside points is U-adjacent to at least two members of that column. Each such U pair would have at least two common U neighbours in $S$.

So among the five outside points the columns contribute at most two edges. Rows contribute at most four, attained only by sizes $3+2$. Both bounds must be tight. The two outside column pairs join different rows. The three-point outside row thus occupies three distinct columns. Each of its points has a U neighbour in the two-point row, because at most one of the two can share its column. To give just one common U neighbour in $S$, each endpoint of an outside U pair must share a column with a point of $S$. Hence those three columns coincide with the columns of $S$. The two-point row uses two of them. This gives exactly the punctured board, also after undoing a possible row-column swap.

Conversely, all-U triples on the full board are the six permutations of the three columns. Exactly two use a specified cell. Deleting that cell leaves four, and cyclic orientations on the full rows satisfy (g).

**Nine vertices.** Deleting one vertex in all nine ways counts each UUU six times. Hence $6u\ge 9\cdot4$, with equality exactly when every deletion gives a punctured board. In that case there are exactly three rows. To see this, start with any deletion and restore the vertex. If it introduced a fourth row, deleting a point of a full original row would leave four rows, impossible. Likewise there are three columns. Nine distinct cells fill the board.

**Completion.** On the punctured board the new point must join the unique short row and unique short column. Their intersection is empty. The old oriented pair in the short row extends to a directed cycle in just one way. This proves the bijection for a fixed new label. For example the board in the graphic acquires precisely the two new U triples 159 and 249.

## A paper bound when two more rules may fail

Keep only (b), (d), (e) and orient P edges arbitrarily. Let $t$ count transitive P triples and $d$ count all-D four-sets. For every $n\ge8$,

$$
u+t+\frac{10}{n-3}d\ \ge\ \frac{1}{14}\binom n3.
$$

Here $u$ is the all-U count. At eight this reads $u+t+2d\ge4$. If every line has size at most three the previous counting proof applies. A D line of size five costs at least ten. A P line of size five costs at least five, because a tournament has $\sum_v \binom{d^+(v)}2$ transitive triples by counting their sources, minimized by balancing outdegrees. The same argument gives at least two on a P four.

It remains to consider a full line of four. It costs at least two. Every outside U pair creates at least two U triples with it. If there is no outside U pair then the outside four lie on a single line. Indeed, any pair on a common row forces every third point meeting both by non-U edges onto that row, and the same holds for columns. This second line costs at least two. Summing the eight-vertex inequality over all eight-subsets proves the formula, since a four-set occurs in $(8-3)/(n-3)$ times as many subsets as a triple.

The eight-vertex coefficients are individually sharp. Use the punctured board with cyclic P triples, two P fours with outdegrees 1,1,2,2 in each, or two D fours. In the latter two models put U across. The three models have $(u,t,d)$ equal to $(4,0,0)$, $(0,4,0)$ and $(0,0,2)$.

## Exact replay

Run these in a shell with Python 3.10 or later. All four mathematical programs use only the standard library.

```sh
python3 four.py
python3 completion.py
python3 extensions.py
python3 gap.py
```

[four.py](four.py) uses one P partition per size profile, enumerates transversal D partitions, and tests optimal tournament scores by direct orientation enumeration through five vertices. A P class of six already costs at least ten by summing the five-point bound over its six deletions and dividing by three. Larger classes contain a six. Nonoptimal orientations only increase the score. Profile multiplicities restore labels. The two finite runs considered 23,358 and 140,430 partition pairs respectively, after fixing the P sizes. See [the counts](counts.txt). Controls include one reversed arc, two D fours and a zero-score impostor that fails (e).

[completion.py](completion.py) takes a different route. It enumerates labelled partitions with blocks of size at most three, compares the resulting oriented minimizers against all full boards with label 8 erased (labels start at zero in code), and checks for duplicate preimages. It tests a duplicate replacing an omitted element. It uses no module from the other program. The two sets of 80,640 encodings coincide. See [the digest](completion.txt). As a count check, the full board gives $9!/(3!)^2$ labellings and two cycles per row, hence $10{,}080\cdot 8=80{,}640$.

[extensions.py](extensions.py) checks the incident edges directly. [gap.py](gap.py) checks the entire nine-point spectrum without assuming a punctured starting board. The [replay guide](Replay.md) separates the Lean proofs, exact checks and paper results. The weighted inequality above is outside the Lean proof. No independent human review is claimed.

## Context

The [paper, v2 dated 16 December 2026](https://arxiv.org/abs/2612.23626v2) gives the original rules and orientation contradiction. The [authors’ Lean source](https://github.com/OIerYangJZ/mub7-uniqueness-lean/blob/927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0/MUB7Graph.lean) specifies the original graph hypotheses. Counting [nonattacking rooks](https://mathworld.wolfram.com/RookNumber.html) and [tournament triples via scores](https://doi.org/10.4153/CMB-1965-035-x) are classical. The [lower matching theorem for regular bipartite graphs](https://arxiv.org/abs/1406.0766) assumes regularity, which the punctured board lacks. I found no statement of this precise completion problem in the MUB7 material reviewed through 18 December. No claim of priority is made.
