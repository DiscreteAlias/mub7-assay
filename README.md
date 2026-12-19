# Five rules suffice for the MUB7 graph lemma

[The first two levels for every size](levels/README.md) · In the same relaxation as the Missing Ninth, ten points give **20 and 22**. The classification gives both scores and all equality cases for every size. [Proof note](levels/Two-Levels.pdf) · [Lean and replay](levels/Replay.md) · [Related work](levels/Prior-art.md)

[The Missing Ninth](missing-ninth/Gap.md) · A separate graph relaxation. An optimal eight has four extensions scoring **6, 10, 10, 18**. Every legal nine scores six or at least ten. At score ten on nine points, exactly one deletion recovers an optimal eight. [Lean proofs and replay](missing-ninth/Replay.md).

**On eight vertices, the first five rules force at least two all-P four-cliques.** The sixth rule can fail even when there are exactly two.

Yang, Liu, Li and Deng proved uniqueness of complete sets of mutually unbiased bases in dimension seven. Their [Lemma 3.4](https://arxiv.org/pdf/2612.23626v2#page=5) uses six local rules to force one all-P four-clique on seven or more vertices. This repository proves a stronger graph bound in Lean, classifies equality at eight, and checks how the replacement fits into [their formalization](https://github.com/OIerYangJZ/mub7-uniqueness-lean/tree/927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0).

[Read the four-page proof note](docs/MUB7-Assay.pdf) · [Inspect the statement](proof/AssaySpec.lean) · [Reproduce the checks](docs/verification.md) · [Review prior work](docs/prior-art.md)

<p align="center">
  <img src="assets/mub7.png" width="720" alt="The sets 0 through 3 and 4 through 7 each form a P clique. The only D edge is 2–4. Every other crossing edge is U. The highlighted triangle 2–4–5 violates rule (f).">
</p>

## Read the graph

Every unordered pair has one of three labels, P, D or U. An all-P four-clique is a set of four vertices with all six pairs labelled P. In the diagram the two such sets are **{0,1,2,3}** and **{4,5,6,7}**. The shaded triangle has D on 2–4, P on 4–5 and U on 2–5. Rule (f) forbids precisely that pattern.

[Assay.Figure.illustrated](proof/AssayFigure.lean) proves those labels, the five hypotheses and the exact count for this example. The graph is an abstract labelling before the paper’s separate orientation constraint. It makes no claim of a quantum realization.

## The sharp bound

For every nonnegative integer $n$, count each four-element subset once. Under symmetry and rules (a)–(e), the minimum is

$$
\binom{\lfloor n/2\rfloor}{4} + \binom{\lceil n/2\rceil}{4}.
$$

For $n$ at least seven, the five rules give a partition into two monochromatic parts. A D part has size at most three, so every four-subset inside either part counts. Balancing the sizes minimizes the sum. Two balanced P parts with only U between them attain it for every $n$.

| What to check | Result | Lean source |
| --- | --- | --- |
| Necessity | Deleting any one of (a)–(e) while keeping all other rules, including (f), permits an eight-vertex counterexample. | [Five witnesses](proof/AssayWitness.lean) |
| Lower bound | The minimum at six, seven and eight vertices is 0, 1 and 2 respectively. | [Cover](proof/AssayCover.lean) · [Bound and construction](proof/AssaySharp.lean) |
| Equality at eight | Exactly two disjoint P fours, any matching of D edges between them, U elsewhere. | [Necessity](proof/AssayEquality.lean) · [Equivalence](proof/AssayExtremal.lean) |
| Reuse in MUB7 | The replacement proves the authors’ conclusion without calling their main theorem or the DPU exclusion. | [Isolated assembly](proof/AssayIsolated.lean) · [Dependency comparison](audit/comparison.json) |

Two finite searches and a separate counting formula agree on 16,452 labelled solutions at eight. Of the [7,315 minimizers](audit/minimizers.json), only 35 satisfy (f). The finite counts are Python checks. The general bound and equality characterization are Lean proofs.

## Verify locally

Run from the repository root. The first command needs Python 3.11 or newer and no network access.

```sh
make check
```

For proof checking, put the Linux x86-64 [Lean 4.37.0-rc2 release](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc2) bin directory on PATH.

```sh
make replay        # Replay the five original exports with six binaries
make ninth-replay  # Replay the separate Missing Ninth export
make levels-replay # Replay the first two levels for all sizes
make levels-build  # Build the new target and check a fresh export
make graph         # Build the original target with the pinned mathlib cache
make reproduce     # Export and replay the original five targets
```

The [verification guide](docs/verification.md) covers the negative control, full upstream build, import boundaries, and shared assumptions of the checker binaries. The [prior-art review](docs/prior-art.md) explains how the argument relates to König’s theorem. No priority claim is made.

[Julian the Assayer](https://x.com/misopogonos) · [Citation](CITATION.cff) · [Credits and terms](NOTICE.md) · [Editable figure](assets/mub7.svg) · [Alt text](assets/alt.txt)
