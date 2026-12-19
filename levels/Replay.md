# Replaying the two-level theorem

[Theorem and paper proof](README.md) · [Lean endpoint](../proof/LevelsAll.lean) · [Equality tests](../proof/LevelsShapes.lean) · [Prior art](Prior-art.md)

## Local commands

From the repository root, use Python 3.11 or later, Bash, GNU Make and the pinned x86-64 Linux Lean release. The first command needs only Python and Make. The next commands run proof checkers on saved terms without fetching mathlib. The negative test repeats the positive replay, so running both is optional.

```sh
make levels
export PATH="$(lean --print-prefix)/bin:$PATH"
make levels-replay
make levels-negative
```

Run the negative test in a disposable environment. It disables core dumps and supplies a fixed ill-typed export to binaries that may abort. The recorded negative input is reconstructed locally and its hash is checked.

To build from source with the locked package revisions and mathlib cache, use

```sh
lake exe cache get
STRICT_BYTES=1 make levels-build
```

This builds `Levels`, exports the [27 listed roots](../checks/levels-roots.txt), checks the export and runs the six binaries. The default output directory `out/levels` must be unused. To repeat, set `OUT=out/levels-2` or another fresh path. A fresh build without `STRICT_BYTES=1` reports byte differences and still replays the new terms after checking roots and axioms. The saved-term targets always require the recorded bytes. For source elaboration alone use `lake build Levels`. The default Lake target still builds the original assay.

## Claim map

The parameter counts labelled points in a finite relation structure. A point corresponds to an edge in a simple bipartite graph. The translation into graph language and the cyclic constructions in the paper are mathematical explanations. The Lean quantifiers are over the relations in [NinthBase](../proof/NinthBase.lean), with strict arrows. There is no quantum realization premise or conclusion.

| Obligation | Source and root names |
| --- | --- |
| Relate the labels to the model and normalize by six | [NinthRules](../proof/NinthRules.lean) proves `rules_iff` and `roundTrip`. [NinthTriples](../proof/NinthTriples.lean) proves `unordered` using increasing triples. |
| Give the exact score and exclude all intervening values | [NinthGeneral](../proof/NinthGeneral.lean) gives `defectFormula`. [LevelsStats](../proof/LevelsStats.lean) defines `first6`, `step` and `second6` and proves `exactScore` and `tiny`. [LevelsBounds](../proof/LevelsBounds.lean) proves `seven`, `dichotomy` and `classification`. |
| Construct legal examples of both scores | [LevelsBoard](../proof/LevelsBoard.lean) and [LevelsSeeds](../proof/LevelsSeeds.lean) check 34 coordinate lists with kernel reduction. [LevelsUnion](../proof/LevelsUnion.lean) proves addition of deficit statistics on disjoint unions. [LevelsAll](../proof/LevelsAll.lean) proves `families` and `bothLevels`. |
| Prove least and next distinct values | [LevelsAll](../proof/LevelsAll.lean) proves `firstExact`, `minimum`, `secondMinimum` and `allOrders`. When `second n = none` every score equals the minimum. Otherwise both values are attained, are strictly ordered and bound all alternatives. |
| Characterize **every** equality case | [LevelsMatrix](../proof/LevelsMatrix.lean) proves cell capacities and joint margins. [LevelsCorners](../proof/LevelsCorners.lean) proves recovery from four entries. [LevelsSmall](../proof/LevelsSmall.lean) checks the table through eight. [LevelsShapes](../proof/LevelsShapes.lean) proves the large profile tests, then `classifyAll` in both directions. |

In the proof, `M` is the sum of squared deficits, `S` their sum and `H` the overlap. With the note’s singleton and pair totals they are $M=4s+2p$ and $S=2s+2p$. The special ten-point certificate `seed10C` realizes 22. The distinct certificate `seed10B` scores 24 and supplies the induction at 19. Combining those two roles would produce a false second minimum.

## Local verification record

The Linux release of Lean 4.37.0-rc2 elaborated the sources using local Lake package overrides for the [locked revisions](../lake-manifest.json) and cached mathlib objects. The new target imports the Missing Ninth modules. It does not depend on the upstream MUB7 theorem. Source export was repeated with exact byte comparison. The checks ran locally. There is no hosted workflow result for this change.

* [Axiom reports](../audit/levels-axioms.txt) and [export inspection](../audit/levels-export.json) across the 27 roots contain only `propext`, `Classical.choice` and `Quot.sound`. The uncompressed SHA-256 of [the export](../exports/levels.ndjson.gz) is `4976663700f8731acd85f8318c5749b2a6d70e23e728f2d3a54e1536b755d1ab`.
* [Positive replay](../audit/levels-kernels.json) and [negative replay](../audit/levels-negative.json) store the exact invocations, binary digests, exit status and output tails. The negative input replaces only the proof of `Ninth.Levels.allOrders` with its own proposition. The checker modes share inputs and some implementation assumptions. No independent human review is claimed.

| Binary | Valid | Changed | Interpretation of changed run |
| --- | ---: | ---: | --- |
| leanchecker | 0 | 1 | Nonzero in silent mode |
| leanchecker-paranoid | 0 | 1 | Nonzero in silent mode |
| lean4lean | 0 | −6 | Aborted under the runner’s panic setting |
| nanoda_bin | 0 | 101 | Assertion panic |
| con-leche | 0 | 1 | Type mismatch at the target theorem |
| con-ron | 0 | 1 | Type mismatch at the target theorem |

An abnormal exit establishes nonacceptance on this input only. The trusted chain still includes the intended statement, handling of inputs and implementations of the checkers.

## Independent finite evidence

1. [independent.py](independent.py) enumerates 535,612 joint degree tables through $n=24$, taking only one order of the two degree distributions. It evaluates the published third matching coefficient in terms of degree moments, orders the resulting scores and compares the two lowest to [the predictions](counts.csv). Margins and capacities are necessary. Attainment is checked separately on explicit cyclic boards by testing all triples of coordinates. The program imports no Lean file or previous generator.
2. [small.py](small.py) uses the existing partition generators to find the small profiles and representative boards. The offline check compares them to the degree tables and tests every representative directly. [seeds.py](seeds.py) regenerates the 34 input lists. Neither generator is trusted by the Lean proof.
3. [ten.py](ten.py) independently tests triples on 476,723 row and column partition pairs after fixing row sizes. It reuses the partition generators. The [histogram](ten.txt) weights by labelled row partitions and the two strict orientations of each nonsingleton row. The first three scores are 20, 22 and 24. These labelled counts are finite computations outside the formal theorem.
4. Positive controls include the full square scoring six. Adversarial controls include a duplicate point, a line of size four and the valid but suboptimal isolated tenth point. Additional direct checks of the two cyclic constructions ran at 25–27, 34–36, 49–51, 64–66 and 100–102. The all-order guarantee comes from Lean.

`make levels` checks the manifest, logs, input tables, constructions and histograms without invoking a proof checker. `make check` also exercises the earlier offline checks. The older exports are separate replay targets.
