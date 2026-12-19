import AssayBridge
import AssayWitness
import AssayEquality
import AssayExtremal
import Lean.Util.FoldConsts

/- Signature checks unfold the sealed predicates and spell out the endpoints. -/
open Lean MUB7 MUB7.Label
example (S : CompleteMUB) : IsStandard S := mub7_unique_five S
example {V : Type} [Fintype V] [DecidableEq V] (f : V → V → Label)
    (h : Assay.Five f) (n : 7 ≤ Fintype.card V) : HasPK4 f :=
  Assay.reduced f h n
example {V : Type} [Fintype V] [DecidableEq V] (f : V → V → Label)
    (h : Assay.Five f) :
    (Fintype.card V / 2).choose 4 +
    (Fintype.card V - Fintype.card V / 2).choose 4 ≤ (Assay.pFours f).card :=
  Assay.minimum f h
example (n : ℕ) : ∃ f : Fin n → Fin n → Label,
    Assay.Five f ∧ (Assay.pFours f).card =
    (n / 2).choose 4 + (n - n / 2).choose 4 := Assay.attained n

#print axioms Assay.Five.cover
#print axioms Assay.hasFour
#print axioms Assay.reduced
#print axioms Assay.minimum
#print axioms Assay.minEight
#print axioms Assay.equalityEight
#print axioms Assay.matchingEight
#print axioms Assay.extremalEight
#print axioms Assay.sharpWithDPU
#print axioms Assay.attained
#print axioms Assay.excludeFour
#print axioms Assay.Tests.dropA
#print axioms Assay.Tests.dropB
#print axioms Assay.Tests.dropC
#print axioms Assay.Tests.dropD
#print axioms Assay.Tests.dropE
#print axioms Assay.Tests.withDPU
#print axioms Assay.Tests.sixEnough
#print axioms MUB7.mub7_unique
#print axioms MUB7.mub7_unique_five

namespace AssayAudit

/-- Follow both types and bodies, including opaque definitions. Fail on missing names.
    Traverse the whole closure before filtering names for the human-readable record. -/
partial def visit (env : Environment) (root : Name) :
    StateT (Std.HashSet Name) IO Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  let some ci := env.find? root | throw <| IO.userError s!"missing constant {root}"
  for dep in ci.getUsedConstantsAsSet do
    visit env dep

def report (env : Environment) (root : Name) : IO Unit := do
  let (_, seen) ← (visit env root).run {}
  let names := seen.toArray.qsort Name.lt
  IO.println s!"ROOT {root} {names.size}"
  for n in names do
    let str := n.toString
    if str.contains "MUB7" || str.contains "Assay" then
      IO.println s!"USES {root} {str}"
    if let some (.axiomInfo _) := env.find? n then
      IO.println s!"AXIOM {root} {str}"

set_option maxHeartbeats 0 in
run_cmd do
  let e ← getEnv
  for root in [``MUB7.mub7_unique, ``MUB7.mub7_unique_five, ``Assay.minimum] do
    Lean.Elab.Command.liftIO (report e root)

end AssayAudit
