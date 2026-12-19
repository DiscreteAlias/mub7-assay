# The two lowest three-matching counts

Julian the Assayer · 18 December 2026 · [Proof note](Two-Levels.pdf) · [Lean statements](../proof/LevelsAll.lean) · [Replay](Replay.md) · [Related work](Prior-art.md)

Fix the number $n$ of **edges** of a simple bipartite graph of maximum degree three. The two part sizes are free. Count unordered sets of three disjoint edges. What are the least two *distinct* values, and which graphs attain them?

Equivalently place $n$ points in distinct cells, at most three in any row or column. A point is an edge between its row and its column. Count triples of nonattacking rooks. Ignore empty lines.

This is also the graph relaxation of [Yang, Liu, Li and Deng, Theorem 3.3](https://arxiv.org/pdf/2612.23626v2#page=5) studied in [The Missing Ninth](../missing-ninth/Gap.md). Keep (b)–(e) and strict (g). P means same row, D same column, U neither. Allow UUU and DPU. P and D with equality are equivalence relations. A D four-set is forbidden. A tournament on four vertices contains a transitive triple, so a P class has size at most three. Conversely orient each triple row in a cycle and each row pair in either direction. Every board admits these strict arrows. The score counts UUU triples and is independent of the choices. There is no claim of quantum realizability.

## The theorem

Write $B=n(n^2-15n+58)$. For $n\ge9$ the answer is as follows. The second value is the minimum plus the gap. The numerator column is **six times** the minimum.

| Size | $6u_{\min}$ | Gap |
| --- | ---: | ---: |
| $n\equiv0\pmod3$ | $B$ | $2(n-7)$ |
| $n\equiv1\pmod3$ | $B+12n-80$ | $4$ except $2$ at $n=10$ |
| $n\equiv2\pmod3$ | $B+12n-88$ | $1$ |

| $n$ | 0–2 | 3–6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 18 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum | 0 | 0 | 2 | 4 | 6 | 20 | 33 | 44 | 82 | 116 | 145 | 336 |
| Second | none | 1 | 3 | 6 | 10 | 22 | 34 | 54 | 86 | 117 | 161 | 358 |

### All equality cases at and above nine

Write each side as (number of singleton lines, number of pairs). All remaining occupied lines are triples. Row and column sides may be exchanged for this description. The arrows always obey the original strict convention. The tests classify every legal board and allow multiple nonisomorphic boards.

| Size | At the minimum | At the second value |
| --- | --- | --- |
| $3k$ | All lines full | One side full, the other has one singleton and one pair |
| $10$ | One singleton on each side, on different points | One singleton on one side, two pairs on the other. The singleton meets a triple |
| $3k+1\ge13$ | One singleton on each side, on different points | One singleton on each side, meeting at the same point |
| $3k+2\ge11$ | One pair on each side. Their intersection is empty | One pair on each side. They intersect |

## Proof

At a point $i$ in a row of size $r_i$ and a column of size $c_i$, put $a_i=3-r_i$ and $b_i=3-c_i$. Let $H=\sum_i a_i b_i$. Let $s,p$ count all singletons and pairs on **both** sides. The key identity is

$$
6u=B+(6n-40)s+(6n-44)p+6H.
$$

Indeed, set $t_i=r_i+c_i-1$. Count ordered triples starting with repetitions allowed. Remove those where at least one pair shares a line, including equal points. Inclusion-exclusion gives

$$
6u=n^3-3n\sum_i t_i+3\sum_i t_i^2-\sum_i(r_i^2+c_i^2-1).
$$

For the final term, three points mutually sharing lines must all lie on a common row or all on a common column. Only the constant triple is counted twice at a fixed first point. Substitute $r_i=3-a_i$, $c_i=3-b_i$. One singleton contributes 4 to the sum of squared deficits and 2 to the linear sum. A pair contributes 2 to both. This proves the identity. The matching-polynomial route to the same count appears in [Prior art](Prior-art.md).

On a single side write $s_0,p_0$ for its singletons and pairs. Then $s_0+2p_0\equiv n\pmod3$. Put $A=6n-40$ and $C=6n-44$. For $n\ge9$, $A>C>0$. We measure costs in ordered units.

* **Remainder zero.** Full partitions have zero cost. One nonfull side costs at least $A+C$, with equality only for one singleton and one pair. A single nonfull line is impossible. Three or more cost at least $3C>A+C$. Division by six gives the gap $2(n-7)$.
* **Remainder one.** The cheapest side is one singleton. Two pairs are the next choice, costing $2C-A=6(n-8)$ more. Three or more short lines cost strictly more than two pairs. If both sides have exactly one singleton, $H$ is zero or four according as the singleton points differ or agree. The two competing increases in the unordered score are therefore $n-8$ and four. At ten the first wins. For $n\ge13$ the second wins.
* **Remainder two.** The cheapest side is one pair. Every alternative costs at least $2C$, more than six ordered units above that price. The short row and short column can meet at most once, so $H$ is zero or one. This gives the unit gap.

### Attainment by a second construction

For $k\ge3$ use $k$ rows and columns indexed modulo $k$. Denote by $R_k$ the board with columns $i,i+1,i+2$ in row $i$.

* At $3k$, take $R_k$, then move $(0,0)$ to $(k,0)$ in a new row.
* At $3k+1$, replace $(0,0)$ of $R_k$ by $(0,k),(k,0)$ for the minimum. Adding the isolated point $(k,k)$ to the original $R_k$ instead adds four to the minimum. At ten the better second board comes from $R_3$ by replacing $(0,0),(1,1)$ with $(0,3),(1,3),(3,0)$.
* At $3k+2$, delete $(0,0)$ from $R_{k+1}$ for the minimum. For the second value remove $(0,2),(k,0)$ from the original and add $(k,2)$. The new cell was empty since $k\ge3$. The two short lines meet at the retained $(0,0)$.

These explicit constructions are on paper with a [direct finite check](independent.py). The Lean existence proof uses a different route. It checks 34 finite boards and adds disjoint full three-by-three boards. The full block preserves the deficit statistics while the baseline and linear coefficients change with $n$. A separate ten-point board seeds the four-point gap at 19.

### Small orders and their equality cases

A string such as 321 means a triple, a pair and a singleton. Each entry gives the two side profiles and $H$. Interchange the two sides freely. A dash means no second level exists. Every listed case is realized in [the direct enumeration](small.py). Lean proves the tests necessary and sufficient on legal graphs.

| n | Minimum profiles | Second profiles |
| --- | --- | --- |
| 0 | empty / empty (0) | — |
| 1 | 1 / 1 (4) | — |
| 2 | 11 / 11 (8) · 2 / 11 (4) | — |
| 3 | 21 / 111 (8) · 21 / 21 (5) · 3 / 111 (0) | 111 / 111 (12) |
| 4 | 211 / 211 (8) · 22 / 1111 (8) · 22 / 211 (6) · 22 / 22 (4) · 31 / 1111 (4) · 31 / 211 (2) | 211 / 211 (9) |
| 5 | 311 / 2111 (4) · 311 / 311 (0) · 32 / 11111 (4) · 32 / 2111 (3) · 32 / 221 (2) | 221 / 221 (7) · 311 / 221 (4) |
| 6 | 3111 / 3111 (0) · 33 / 111111 (0) · 33 / 21111 (0) · 33 / 2211 (0) · 33 / 222 (0) | 321 / 321 (1) |
| 7 | 331 / 322 (0) | 322 / 322 (2) · 331 / 3211 (0) |
| 8 | 332 / 332 (0) | 332 / 3311 (0) |

To verify the table, let $J_{ij}$ count cells whose row has size $i$ and whose column has size $j$. If $r_i,c_j$ now denote the numbers of such lines, then row sums are $ir_i$, column sums are $jc_j$, and $0\le J_{ij}\le r_ic_j$. In particular $H=4J_{11}+2J_{12}+2J_{21}+J_{22}$. The four entries indexed by $i,j\in\{2,3\}$ determine the other five by subtraction. [LevelsSmall](../proof/LevelsSmall.lean) scans this corner within the caps and tests the implied margins. This uses only necessary conditions, so no graph realization theorem is needed. Explicit boards certify attainment.

For $n<3$ there is no triple. Through six the lower bound zero and next possible integer one are both realized starting at three. At seven each side contributes $2s_0-2p_0$, either at least two or exactly minus four. In the latter case its pair lines contain at least four points, so if both sides have this price they intersect and $H\ge1$. Since $B=14$, the ordered score is at least 12. At eight the identity reduces to $u=2L-8+H$ for the total number $L$ of occupied lines. Six lines force a punctured square and $H=0$. Seven or more give at least six. For explicit witnesses, begin each time with the full three-by-three square. At seven remove $(2,1),(2,2)$ for two triples or $(1,1),(2,2)$ for three. At eight remove $(2,2)$ for four triples and then move $(2,1)$ to $(3,1)$ for six. See [the formal witnesses](../proof/LevelsSeeds.lean).

The distinction between the two levels matters when evaluating proof agents. An isolated extra point at ten gives 24, a valid construction that misses the true second value of 22. [Direct counting](ten.py) on 476,723 partition pairs after fixing row sizes gives the first three scores 20, 22 and 24. A checker must exclude intervening scores as well as validate a candidate.
