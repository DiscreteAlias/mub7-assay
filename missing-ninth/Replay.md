# Replaying the Missing Ninth

The [short proof](Gap.md) and [graph definitions](../proof/NinthBase.lean) specify the scope. This target imports a small part of mathlib and no upstream MUB7 theorem. The [earlier five-rule result](../README.md) has a separate proof target and different hypotheses.

## Commands

Run from the repository root with Python 3.11 or newer. The first command uses only the standard library. For the rest, use Bash and the pinned Linux x86-64 Lean release. The replay of saved terms needs no mathlib checkout.

```sh
make ninth
export PATH="$(lean --print-prefix)/bin:$PATH"
make ninth-replay
make ninth-negative
```

The last target repeats the positive six-binary replay, then changes one proof in a temporary copy. It disables core dumps. Some checkers abort or panic on malformed terms. Run in a disposable environment. The checks neither contact a remote prover nor submit jobs.

For a fresh export from source, install the locked dependencies and mathlib cache. Each run uses a new output directory. The default is `out/ninth`. Set `OUT` to a different unused directory to repeat.

```sh
lake exe cache get
make ninth-build
```

This runs `lake build Ninth`, exports the [28 named roots](../checks/ninth-roots.txt), inspects names and axioms, compares the digest, and checks the fresh terms. Set `STRICT_BYTES=1` to require the recorded digest even for a fresh build. Default fresh builds report a discrepancy and still replay. Saved-export targets always require matching bytes. For a source-only check use `lake build Ninth`.

## What Lean proves

All names below use the namespace `Ninth`. An extension means a legal graph on `Option V` whose restriction along `some` equals the original graph in all three relations. The fixed label is `none`. Equivalence of graphs up to relabelling would be too weak for this statement.

| Question | Source and roots |
| --- | --- |
| Are the pair rules equivalent to the board representation? | [rules_iff, uLabel, roundTrip](../proof/NinthRules.lean) use a symmetric three-colour labelling and strict arrows. Diagonal colours play no role. |
| Is the normalization correct? | [unordered](../proof/NinthTriples.lean) relates the ordered count to the cardinality of the increasing UUU triples under any linear order. |
| Why are the scores constrained? | [score_identity](../proof/NinthCount.lean), [mass_eq](../proof/NinthLines.lean), [defectFormula](../proof/NinthGeneral.lean) |
| What does equality force? | [minimumEight, minimumNine, rigidityEight, rigidityNine, puncturedBoard, fullBoard](../proof/NinthRigidity.lean) |
| Are extensions legal and exhaustive? | [attachLegal](../proof/NinthAttach.lean), [classify](../proof/NinthClassification.lean), [spectrum, extensionScore, uniqueCompletion, sharpGap](../proof/NinthGap.lean) |
| Can we go both ways? | [eraseOpt, deletionBijection](../proof/NinthDelete.lean) and the [explicit finite witness](../proof/NinthExample.lean) |
| Could some nine-point graph escape the extension argument? | [globalGap, runnerUp](../proof/NinthGlobal.lean) assume only legality and order nine. |
| Which deletion works at ten? | [gapEight, eraseTen](../proof/NinthSecond.lean) and [recoverAt, uniqueRecovery](../proof/NinthRecovery.lean) |
| Does the bound scale? | [multipleGap](../proof/NinthGeneral.lean) gives the dichotomy for every multiple of three at least nine. The explicit family attaining it for general size is a paper construction. |

## Local evidence

Lean 4.37.0-rc2 elaborated the [target](../proof/Ninth.lean) with local copies of the [locked revisions](../lake-manifest.json) and cached mathlib objects. Lake used local package overrides. A second source export had the same SHA-256. This is a local record. The new workflow has no hosted run recorded here.

* [Axiom reports](../audit/ninth-axioms.txt) and [inspected export](../audit/ninth-export.json) contain only `propext`, `Classical.choice` and `Quot.sound` across the roots. The [saved proof terms](../exports/ninth.ndjson.gz) are compressed with gzip.
* [Six positive checks](../audit/ninth-kernels.json) accepted the same export. They share inputs and some implementation assumptions. These are checker runs, with no claim of independent human review.
* [Negative control](../audit/ninth-negative.json) replaces the proof term of `Ninth.uniqueCompletion` with its own type. All six were nonzero. Both Lean checker modes returned 1. Both con checkers reported a type mismatch at the changed theorem. Lean4Lean aborted and Nanoda panicked. An abnormal exit establishes nonacceptance on this input only.
* [extensions.py](extensions.py) tests $8\cdot4^8=524{,}288$ direct assignments to the new edges over all strict orientations of one fixed punctured board. It assumes the starting board. It also tests flipping either new P arrow in the optimum. Each preserves the UUU count and fails the cyclic orientation rule. See [output](extensions.txt).
* [gap.py](gap.py) reuses only the partition generators and guard from [four.py](four.py). It counts triples directly on 83,934 partition pairs after fixing row sizes, weighting by labelled row partitions and strict orientations. The full [histogram](gap.txt) includes nonoptimal scores. This check does not assume an optimal deletion. [completion.py](completion.py) separately compares actual labelled sets at equality.
* The new [diagram generator](../checks/ninth_figure.py) counts triples on the four displayed coordinate lists. The offline check compares the SVG bytes. The PNG is pinned by digest. Render with Inkscape using Cormorant Garamond, DM Sans and DM Mono. See the [SVG](Four-extensions.svg) and [alt text](Four-extensions-alt.txt).

The weighted inequality allowing transitive P triples and D four-sets in the [earlier note](README.md) is outside this Lean target. So are the labelled integer totals, the quantum realization question and uniqueness for arbitrary extra bits of a covering relation.
