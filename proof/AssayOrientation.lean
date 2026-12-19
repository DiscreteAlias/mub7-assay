import AssaySharp

/- Adapted from MUB7Graph.lean, theorem EdgeHyp.not_hasPK4_of_orientation,
   copyright 2026 OIerYangJZ, distributed under the attached MIT license.
   Only the symmetry field is used by this argument. -/
namespace Assay
open MUB7 MUB7.Label
variable {V : Type*} {lab : V → V → Label}

lemma Five.symm_eq (h : Five lab) {a b : V} {l : Label} (hl : lab a b = l) :
    lab b a = l := (h.symm b a).trans hl

theorem excludeFour (h : Five lab) (o : V → V → Prop)
    (htot : ∀ a b, a ≠ b → lab a b = P → o a b ∨ o b a)
    (hnt : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c = P →
      o a b → o b c → o a c → False) :
    ¬ HasPK4 lab := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, pab, pac, pad, pbc, pbd, pcd⟩
  -- two outgoing edges
  have tout : ∀ y z, a ≠ y → a ≠ z → y ≠ z → lab a y = P → lab a z = P → lab y z = P →
      o a y → o a z → False := by
    intro y z hay haz hyz pay paz pyz oay oaz
    rcases htot y z hyz pyz with oyz | ozy
    · exact hnt a y z hay hyz haz pay pyz paz oay oyz oaz
    · exact hnt a z y haz (Ne.symm hyz) hay paz (h.symm_eq pyz) pay oaz ozy oay
  -- two incoming edges
  have tin : ∀ y z, a ≠ y → a ≠ z → y ≠ z → lab a y = P → lab a z = P → lab y z = P →
      o y a → o z a → False := by
    intro y z hay haz hyz pay paz pyz oya oza
    rcases htot y z hyz pyz with oyz | ozy
    · exact hnt y z a hyz (Ne.symm haz) (Ne.symm hay) pyz (h.symm_eq paz) (h.symm_eq pay)
        oyz oza oya
    · exact hnt z y a (Ne.symm hyz) (Ne.symm hay) (Ne.symm haz) (h.symm_eq pyz)
        (h.symm_eq pay) (h.symm_eq paz) ozy oya oza
  -- two of the three edges at vertex `a` have the same direction
  rcases htot a b hab pab with h1 | h1 <;> rcases htot a c hac pac with h2 | h2 <;>
    rcases htot a d had pad with h3 | h3 <;>
    first
    | exact tout b c hab hac hbc pab pac pbc h1 h2
    | exact tout b d hab had hbd pab pad pbd h1 h3
    | exact tout c d hac had hcd pac pad pcd h2 h3
    | exact tin b c hab hac hbc pab pac pbc h1 h2
    | exact tin b d hab had hbd pab pad pbd h1 h3
    | exact tin c d hac had hcd pac pad pcd h2 h3

end Assay
