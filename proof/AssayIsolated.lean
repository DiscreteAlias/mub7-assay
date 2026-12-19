import AssayOrientation
import MUB7Label
import MUB7Tri
import MUB7DeepFinal
import MUB7Sec5A
import MUB7Sec5B
import MUB7Sec5C

/- Import isolation control. Adapted from MUB7Main.lean, copyright 2026
   OIerYangJZ, MIT. This module cannot use the authors' main theorem, their
   top-level DPU wrapper, or our bridge. The section files remain in scope. -/
open Lean
run_cmd do
  let env ← getEnv
  for n in [`MUB7.mub7_unique, `MUB7.no_DPU, `MUB7.mub7_unique_five] do
    if env.contains n then throwError "unexpected prior declaration {n}"

namespace MUB7
theorem mub7_unique_isolated (S : CompleteMUB) : IsStandard S := by
  by_contra hS
  have h : Assay.Five (label S) :=
    { symm := label_symm S
      noUUU := by
        intro a b c ab bc ac u v w
        exact no_U_triangle S ab bc ac.symm u v (by rw [label_symm]; exact w)
      D_trans := by
        intro a b c ab bc ac u v
        exact (deep_trans S ab bc ac (D_isDeep S hS ab u) (D_isDeep S hS bc v)).label_eq_D S ac
      D_noK4 := by
        intro a b c d ab ac ad bc bd cd u v w _ _ _
        exact deep_no_three S ab ac ad bc bd cd (D_isDeep S hS ab u)
          (D_isDeep S hS ac v) (D_isDeep S hS ad w)
      noPPU := fun _ _ _ ab bc ac => no_PPU' S hS ab bc ac
      noPPD := fun _ _ _ ab bc ac => no_PPD' S hS ab bc ac }
  obtain ⟨o, htot, hnt⟩ := P_orientation' S hS
  exact Assay.excludeFour h o htot hnt (Assay.hasFour h (by simp))

#print axioms MUB7.mub7_unique_isolated
end MUB7
