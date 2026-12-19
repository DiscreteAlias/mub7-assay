import AssayExtremal

/- The illustrated graph uses vertices 0..7. Only one crossing edge is D. -/
namespace Assay.Figure
open MUB7 MUB7.Label

def edge (i j : Fin 8) : Label :=
  if i.val / 4 = j.val / 4 then P
  else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then D
  else U

/-- The picture attains the minimum and exhibits the specific violation 2–4–5. -/
theorem illustrated :
    Five edge ∧ (pFours edge).card = 2 ∧ ¬ Tests.noDPU edge ∧
    edge 2 4 = D ∧ edge 4 5 = P ∧ edge 2 5 = U := by
  have sharp : Five edge ∧ (pFours edge).card = 2 := by
    apply (extremalEight edge).mpr
    refine ⟨?_, ?_, {0, 1, 2, 3}, by decide, ?_⟩
    · decide +kernel
    · unfold IsMatching
      decide +kernel
    · unfold Rows
      decide +kernel
  refine ⟨sharp.1, sharp.2, ?_, rfl, rfl, rfl⟩
  intro h
  exact h 2 4 5 (by decide) (by decide) (by decide) rfl rfl rfl

/-- The 28 unordered labels, written as a symmetric matrix. Used to test the SVG against the definition. -/
def rows : List String :=
  (List.finRange 8).map fun i =>
    String.ofList ((List.finRange 8).map fun j =>
      if i = j then '.' else
        match edge i j with
        | P => 'P'
        | D => 'D'
        | U => 'U')

#eval rows
#print axioms Assay.Figure.illustrated
end Assay.Figure
