# Prior art and scope

Review date 18 December 2026. [Statement and proof](README.md) · [Executable cross-check](independent.py) · [Lean results](../proof/LevelsAll.lean)

## What the search was testing

Fix the **edge count** of a simple bipartite graph. Impose a maximum degree of three on both parts. Allow the part sizes to vary and ignore isolated vertices. Determine the first two distinct attainable counts of three-edge matchings and characterize the graphs at either level. Relevant equivalents are three nonattacking rooks on a board, the third matching coefficient up to sign, and independent triples in the line graph.

**Assessment.** The basic counting formula and its value on cubic bipartite graphs are established results. I did not locate a source stating the combined optimization over all three residues, including the exceptional second value at ten and the equality tests. The optimization is a short consequence of a classical formula once the right variables are used. Priority remains open.

## Original context

J. Yang, Y. Liu, Y. Li and X.-H. Deng, [Uniqueness of complete sets of mutually unbiased bases in dimension seven](https://arxiv.org/abs/2612.23626v2), [Theorem 3.3, p. 5](https://arxiv.org/pdf/2612.23626v2#page=5). The record checked had v1 on 15 December and v2 on 16 December 2026. I found no later version or correction changing those rules in the sources searched.

* Rule (a) excludes UUU and (f) excludes DPU. Both are relaxed here. Rules (b)–(e) remain, with symmetry and one arrow per P edge satisfying the triangle constraint of (g). The paper uses a covering relation in (g). Choosing one permitted direction and discarding unrelated arrows preserves the prohibition. This choice does not affect UUU.
* Each original point becomes an edge from its P class to its D class. The resulting graph is simple. Its maximum degree is three by (c) and the triangle constraint. Conversely a board carries a strict cyclic orientation on every three-point row. This identifies the scores in the two models. The formal object is the oriented relation model in [NinthBase](../proof/NinthBase.lean).
* The authors’ graph lemma and the original [five-rule assay](../README.md) count a different configuration. The current result extends [The Missing Ninth](../missing-ninth/Gap.md) within its relaxation. It does not improve the quantum uniqueness theorem or assert that a board comes from bases.

## The counting method is classical

E. J. Farrell, J. M. Guo and G. M. Constantine, [On matching coefficients](https://doi.org/10.1016/0012-365X(91)90369-D), *Discrete Mathematics* 89 (1991), 203–210, give low matching coefficients. The publisher record and abstract were checked for this earlier reference. The explicit formula used here was checked against K. C. Das, A. Ghalavand and A. R. Ashrafi, [On the Number of k-Matchings in Graphs](https://arxiv.org/pdf/2107.04322#page=10), Theorem 2.8, which cites earlier work.

Let $M_1=\sum_v d_v^2$, $F=\sum_v d_v^3$ and $M_2=\sum_{xy\in E} d_xd_y$. The triangle-free specialization in our notation is

$$
6u=n^3+3n^2+4n-(3n+6)M_1+2F+6M_2.
$$

If $s,p$ count vertices of degree one and two on both sides together and $H=\sum_{xy\in E}(3-d_x)(3-d_y)$, then

$$
M_1=6n-2s-2p,\qquad F=18n-8s-10p,\qquad M_2=9n-6s-6p+H.
$$

Substitution gives exactly the deficit formula in [the proof](README.md). The Lean proof derives the count from ordered triples. The independent program evaluates the published expression directly. This is a change of derivation and implementation, with the same underlying identity.

S. Friedland, E. Krop and K. Markström, [On the Number of Matchings in Regular Graphs](https://arxiv.org/pdf/0801.2256#page=22), Theorem 8.1(3), already imply the common value $n(n^2-15n+58)/6$ for every cubic bipartite graph with $n$ edges. Their parameter for the size of one part is $n/3$ in this notation. The additional question even in residue zero is how far the cheapest nonregular competitor lies above that value.

## Closest extremal results

| Source | What is fixed and how it differs |
| --- | --- |
| L. Keough and A. J. Radcliffe, [Graphs with the Fewest Matchings](https://arxiv.org/pdf/1310.1879#page=2), Theorems 1.6 and 1.8 | They minimize matching counts at fixed vertex and edge totals, with the two part sizes prescribed in the bipartite case. Their bipartite lexicographic minimizer may exceed our degree cap. With ten edges in a four-by-four board it fills an entire line of length four. Applying that theorem alone allows illegal competitors. |
| P. Csikvári, [Lower matching conjecture, and a new proof of Schrijver's and Gurvits's theorems](https://arxiv.org/abs/1406.0766) | Regular bipartite graphs and lower bounds. The short lines that decide the two nonzero residues are excluded by regularity. |
| M. Lelarge, [Counting matchings in irregular bipartite graphs and random lifts](https://arxiv.org/pdf/1507.04739#page=4), Theorem 3 | Lower bounds using a fractional matching optimization for a given bipartite graph. These do not state the first and next distinct counts at fixed edge total under the two degree caps. |
| É. Czabarka, A. Dutle, P. L. Erdős and I. Miklós, [On Realizations of a Joint Degree Matrix](https://arxiv.org/pdf/1302.3548#page=7), Theorem 9 | Background on realizing joint degree matrices for ordinary graphs. Here the parts stay distinguished. Our proof uses only necessary cell capacities and margins. Attainment uses explicit boards, so no sufficiency theorem for a degree matrix is imported. |

## Search coverage and limits

I checked the primary arXiv record and text of Theorem 3.3, looked for corrections and superseding versions, then searched independently for the method and the extremal instance. Public web and arXiv full-text searches included variants of the following terms.

* Method — “matching coefficients”, “3-matchings”, “Zagreb indices”, “triangle-free”, “regular bipartite graphs”, “joint degree matrix”.
* Instance — “fewest matchings”, “minimum number of k-matchings”, “maximum degree”, “subcubic”, “fixed number of edges”, “disjoint edges”, “second smallest”, “rook placements”, “independent triples” and “line graph”. I also checked combinations with the original paper identifier and problem-oriented search results.

Work indexed under a different polynomial, a stronger general theorem or an unpublished solution could subsume this. A direct priority check should compare the degree cap, fixed edge count, the question about the next **distinct** count and the equality quantifiers separately. No claim of first discovery or first formalization is made.
