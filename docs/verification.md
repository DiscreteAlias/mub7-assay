# Verifying the five-rule result

For the separate Missing Ninth theorems, use the [theorem map and commands](../missing-ninth/Replay.md).

Choose the level of evidence you want to inspect. Each step below works from the repository root. Use a disposable Linux environment for Lean builds and checker runs. The Python scripts need Python 3.11 or newer with assertions enabled. No third-party Python packages are required.

| Command | What runs | Inputs |
| --- | --- | --- |
| `make check` | Both projects, file hashes, finite enumeration, control tests, saved dependency analysis, SVG geometry, consistency of saved checker reports | Python, offline |
| `make replay` | Original five-rule offline checks plus six checker binaries on the five original exports | Pinned Lean release, Bash, gzip, cmp |
| `make negative` | The same positive runs, followed by one deliberately malformed export | Same as replay |
| `make graph` | Fetch the mathlib cache and elaborate the graph sources with Lake | Elan or pinned Lean, Git, network and disk space |
| `make reproduce` | Build, compare the figure matrix, generate new exports from the Lake build and replay them | Same as graph plus the checker binaries |
| `make full` | Fresh pinned upstream checkout, memory-saving split, graph and analytic proofs, both assemblies and a new dependency walk | Git, Elan, C toolchain, network and substantial memory and disk |
| `make original` | The same comparison with the unmodified upstream Petrescu file | Higher peak memory |

On systems without Make, the commands are in the [Makefile](../Makefile). For example, `python3 -B checks/verify.py` runs the original offline checks. Use `python3 -B checks/ninth.py` for the Missing Ninth. The [workflow](../.github/workflows/verify.yml) runs those checks on pull requests. Pushes to main and manual runs also replay the saved proofs using the SHA-256 pinned release. Hosted CI is separate from the local records.

## 1. Establish the statement

Start with the authors’ [graph file](../proof/MUB7Graph.lean) and [AssaySpec](../proof/AssaySpec.lean). Both use the authors’ label type and target. Symmetry is retained. Diagonals play no role. The graph proof has no premise about the existence of a quantum realization or an orientation.

| Rule | Effect |
| --- | --- |
| (a) | Forbid a U triangle. |
| (b) | Two incident D edges force D on the third pair. |
| (c) | Forbid a D four-clique. |
| (d), (e) | Two incident P edges forbid U and D on the third pair, forcing P. |
| (f) | Forbid a triangle with one edge of each label. Omitted from the new implication. |

The [record of source hashes](../audit/sources.json) identifies the original theorem statement file, upstream commit, build inputs, and compiled sources. The hash of AssaySpec was recorded before proving the main graph bound. The equivalence at eight, witness suite and diagram were later additions. Digests identify bytes and provide no independent timestamp or proof of authorship.

## 2. Check the counts and drawing

[triangles.py](../finite/triangles.py) searches edge labels directly. [partitions.py](../finite/partitions.py) uses the two equivalence relations. [replay.py](../finite/replay.py) compares their outputs for six through eight vertices, and checks a formula for seven and eight. [minimizers.py](../finite/minimizers.py) compares the actual sets of labelled minimizers produced by the direct search and the matching construction.

There are 35 unordered ways to divide eight labelled vertices into groups of four. A matching of size $k$ is specified by choosing $k$ endpoints on each side and a bijection between them. Each such choice gives a distinct minimizer. A nonempty matching always creates a DPU triangle.

| D edges | 0 | 1 | 2 | 3 | 4 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Labelled minimizers | 35 | 560 | 2,520 | 3,360 | 840 | 7,315 |

[AssayFigure](../proof/AssayFigure.lean) proves the pictured example by applying the equality theorem, then exhibits a DPU triangle at vertices 2, 4, 5. Its [printed matrix](../audit/figure-check.txt) connects the Lean definition to the [editable SVG](../assets/mub7.svg). [figure.py](../checks/figure.py) checks all 28 labels, line endpoints, styles, and vertex numbers. It also independently evaluates the rules and counts the P fours. The PNG has a fixed digest and dimensions. Lean checks the graph, while the drawing and raster rendering are separate steps.

The graphic uses Cormorant Garamond, DM Sans and DM Mono. With those fonts installed, render the SVG with `inkscape assets/mub7.svg --export-filename=preview.png`. Rendering can vary by font or Inkscape version. For posting, use [the packaged PNG](../assets/mub7.png) and [alt text](../assets/alt.txt).

## 3. Check proof terms

Use the [official Linux x86-64 distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc2) specified in [lean-toolchain](../lean-toolchain). Add its bin directory to PATH. The version, commit and archive digest are in [sources.json](../audit/sources.json). The export checks do not require mathlib downloads.

| Export | Roots and coverage |
| --- | --- |
| [graph](../audit/graph-export.json) | Cover, forcing implication, sharp count, attainment, and the adapted orientation contradiction |
| [witness](../audit/witness-export.json) | Five single-rule deletions, an example violating (f), and the six-vertex boundary |
| [equality](../audit/equality-export.json) | Two balanced P classes at equality, and the matching restriction |
| [extremal](../audit/extremal-export.json) | Necessary and sufficient conditions, and a minimizer violating (f) |
| [figure](../audit/figure-export.json) | The exact graph and triangle drawn here |

The five gzip files in [exports](../exports) contain Lean proof terms in NDJSON form. Their reports identify the SHA-256 of each **uncompressed** stream. The [manifest](../SHA256SUMS) hashes the compressed files and the other recorded inputs. [export.py](../checks/export.py) checks required names, permits only `propext`, `Classical.choice` and `Quot.sound` as axiom declarations, and screens for forbidden dependencies. [AssayGraphCheck](../proof/AssayGraphCheck.lean) independently spells out the graph signatures.

The [runner](../checks/replay.py) invokes leanchecker, leanchecker-paranoid, lean4lean, nanoda_bin, con-leche and con-ron directly. All six accepted all five valid inputs. The tools consume the same proof terms. Several share implementation lineage. The records establish successful checks by six binaries, with no claim of six independent proofs, a Lake sandbox pass, or independent human review.

The optional [negative control](../audit/negative-kernels.json) replaces the proof of `Assay.minimum` with its own proposition and verifies the resulting file digest before testing it. All six returned nonzero. Lean4Lean aborted while reporting an error and Nanoda failed an assertion. Those two results show non-acceptance only. The corrupted stream is generated in a temporary directory, with core dumps disabled.

## 4. Rebuild from source

The default Lake target contains the graph proof and figure. It uses the byte-identical MUB7Graph file from [commit 927e6c4](https://github.com/OIerYangJZ/mub7-uniqueness-lean/tree/927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0) and the upstream dependency revisions. Lake may warn about the upstream file’s legacy import of Mathlib.

The release exports come from the default graph build. Run `make reproduce` to write fresh exports into a new directory named `out`. Set `OUT=out-second` for a later run. The runner reports byte differences and still checks proof names, allowed axioms and kernel acceptance. Set `STRICT_BYTES=1` to require matching digests too. Different elaboration settings can rename generated helpers. For example, building with `-DElab.async=false` can change a generated `_proof_1_1` to `_proof_1`.

The [upstream rebuild](../checks/rebuild.sh) accepts a mode and optionally a new destination. Run `bash checks/rebuild.sh graph` for just the upstream graph route. Full and original modes also check the analytic proof. They leave results in `rebuild-MODE/out` by default. Each starts by checking the upstream source hashes and dependency revisions. A full run splits the finite table in Quint.valid_table into five kernel-checked cases, combines them by finite case analysis, and splits the remaining Petrescu source at the Quint and Six namespace boundaries. Some helpers become visible across modules. See [split_table.py](../checks/split_table.py) and [divide.py](../checks/divide.py).

The recorded graph build used local copies of the locked dependencies and precompiled mathlib cache. The recorded full run used pinned source archives, that cache and direct Lean commands with the split. The unmodified monolithic source exceeded available memory. The [original hosted run](https://github.com/DiscreteAlias/mub7-assay/actions/runs/50421238442) covered the original offline checks and five saved exports. It did not run a full upstream rebuild or these later Missing Ninth checks.

## 5. Inspect the uniqueness argument

[AssayBridge](../proof/AssayBridge.lean) imports the original main theorem for comparison. [AssayIsolated](../proof/AssayIsolated.lean) aborts if that theorem, the original top-level DPU wrapper, or the replacement bridge is already present. Each assembly was replayed relative to its imports by the default and paranoid Lean checkers. The five standalone exports cover graph arguments only. The analytic modules are checked separately by Lean.

[AssayAudit](../proof/AssayAudit.lean) traverses types and proof bodies, including opaque values. The [saved walk](../audit/dependencies.txt) includes counts, local names and axioms. The [comparison](../audit/comparison.json) can be regenerated with `python3 -B checks/dependencies.py audit/dependencies.txt`.

| Reachable from the final theorem | Original | Five-rule replacement |
| --- | ---: | ---: |
| Distinct declarations, including libraries | 80,205 | 80,219 |
| Original main theorem, graph lemma and DPU exclusion | Yes | No |
| Sec5A.dpu_core and dpu_petData | Yes | No |
| Sec5A.dpu_rel1 through dpu_rel4, via PPD | Yes | Yes |
| P-orientation argument | Yes | Yes |

The improvement is a weaker hypothesis set and a sharp lower bound. Declaration counts include generated constants and shared library code. They do not imply a reduction in overall proof size or runtime. The [literature review](prior-art.md) separates the graph refinement from the authors’ uniqueness theorem.
