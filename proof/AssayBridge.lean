import MUB7Main
import AssayOrientation

/- Adapted from MUB7Main.lean, copyright 2026 OIerYangJZ (MIT).
   We keep the upstream modules in scope to compare dependencies. The proof
   below neither calls the original theorem nor supplies condition (f). -/
namespace MUB7

theorem mub7_unique_five (S : CompleteMUB) : IsStandard S := by
  by_contra hS
  have h : Assay.Five (label S) :=
    { symm := label_symm S
      noUUU := fun _ _ _ hab hbc hac => no_UUU S hS hab hbc hac
      D_trans := fun _ _ _ hab hbc hac => D_trans S hS hab hbc hac
      D_noK4 := fun _ _ _ _ h1 h2 h3 h4 h5 h6 => D_no_K4 S hS h1 h2 h3 h4 h5 h6
      noPPU := fun _ _ _ hab hbc hac => no_PPU S hS hab hbc hac
      noPPD := fun _ _ _ hab hbc hac => no_PPD S hS hab hbc hac }
  obtain ⟨o, htot, hnt⟩ := P_orientation S hS
  exact Assay.excludeFour h o htot hnt (Assay.hasFour h (by simp))

end MUB7
