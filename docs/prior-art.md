# Claim-level prior-art review

Search window opened 17 December 2026, Eastern time. This is an assessment of the public record seen during this run. A negative search is not proof of priority.

## Scope and credit

Jinze Yang, Yile Liu, Yangyang Li and Xiu-Hao Deng, [Uniqueness of complete sets of mutually unbiased bases in dimension seven](https://arxiv.org/abs/2612.23626), [v1](https://arxiv.org/pdf/2612.23626v1#page=5) and [v2](https://arxiv.org/pdf/2612.23626v2#page=5). In both versions Theorem 3.3 provides the local constraints and Lemma 3.4 assumes (a) through (f), with the threshold already seven. The proof uses (f) to exclude meeting P and D edges. Lemma 3.5 turns an oriented P four into a contradiction. Section 8 of v2 already discusses the graph threshold beyond the seven-dimensional problem, conditional on the remaining structure. These observations and the original uniqueness theorem belong to the authors.

The [pinned formalization](https://github.com/OIerYangJZ/mub7-uniqueness-lean/tree/927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0) uses the sixth field in MUB7Graph.lean and assembles the result in MUB7Main.lean. The code was checked directly. See the [archival release](https://doi.org/10.5281/zenodo.25189207), the associated [supplement](https://github.com/OIerYangJZ/mub7-uniqueness-lean/blob/927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0/supplement/mub7-uniqueness-supplement.pdf) and Section 7 of v2. Theorem 7.5 gives the DPU obstruction. The PPD argument in 7.7 still uses related alignment ideas. In Lean, MUB7Sec5B.lean explicitly reuses dpu_rel1 through dpu_rel4. There is no claim of deleting all of Section 7, of finding an error, of proving (f) false for MUBs or of reproving the local geometry from first principles.

## Closest mathematical precedents

* Alexander Schrijver, [Combinatorial Optimization, §§16.7d–e](https://www.lamsade.dauphine.fr/~cornaz/Enseignement/M2_MODO/DATA/A2.PDF#page=136), p. 276. Formula (16.35) is especially close. Make a zero-one matrix with P-classes as rows and D-classes as columns. Each vertex occupies its unique cell. Three occupied cells on different rows and columns are exactly a UUU triangle. Formula (16.35) now covers the support by two lines. The next subsection gives the equivalent two-partition representation. See also Lidia Tendera, [Finite Model Reasoning in Expressive Fragments of First-Order Logic](https://cgi.cse.unsw.edu.au/~eptcs/paper.cgi?M4M9.4.pdf=#page=11), p. 53, for the two-equivalence perspective.
* Romeo Rizzi, [A short proof of König’s matching theorem](https://profs.sci.univr.it/~rrizzi/papers/pdf/covers.pdf), 1999. In this instance a U-triangle is a three-edge matching. König gives a cover by at most two stars. In line graph language the independent set and clique cover numbers coincide here. The decomposition is a direct consequence of classical theory. Our Lean route proves just the required large-block case by elementary means.
* After partitioning, the balancing inequality follows by the Pascal difference of consecutive binomial coefficients. Choosing k rows, k columns and a bijection gives the standard nonattacking-rook count for a rectangle. Neither is claimed as a new inequality or a new enumeration method.
* Wayne Goddard, [A Brief Introduction to Graph Theory](https://people.computing.clemson.edu/~goddard/texts/graphTheory/fullset.pdf#page=44), Ramsey example for R(3,4). The cycle on eight points with its opposite matching is the classical obstruction used to drop (b). The other small examples are elementary constructions. Only their exact role in the authors’ list of assumptions is at issue.
* S. Brierley, S. Weigert and I. Bengtsson, [All Mutually Unbiased Bases in Dimensions Two to Five](https://arxiv.org/abs/0907.4097), and T. Durt et al., [On mutually unbiased bases](https://arxiv.org/abs/1004.3348). These supply classification and construction context. They do not supply this deletion argument for the three-label graph in dimension seven.

## What the search established

I found no earlier explicit statement in the material reviewed that deletes (f) in this MUB7 implication, gives the sharp count for these labels, classifies equality at eight, or tests each individual deletion in this setting. The reduction to a classical matching problem is direct once one recognizes the incidence matrix. This repository makes no claim of priority.

## Search scope and limits

The review covered both paper versions, the supplement, the formalization, citations and public discussions. Searches included the authors and theorem names, Chinese search terms, equivalent graph and matrix formulations, rook placements, Ramsey examples and nearby quantum classifications. Multiple mirrors of one paper count as a single source.

Indexing was incomplete. The paper was only days old at the time of the review. Access to Semantic Scholar, the direct arXiv API, some OpenAlex searches, Google Books and SciRate was limited. A failed lookup supplies no evidence about prior work. Later revisions, unindexed papers, private work, or an equivalent result in different terminology could change this assessment.

## Missing Ninth

See the separate [matching-polynomial and completion review](../missing-ninth/Gap.md#scope-and-related-work) for the strict orientation problem with UUU allowed.
