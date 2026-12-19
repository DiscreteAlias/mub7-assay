import AssayWitness
import AssayEquality

namespace Assay
open MUB7 MUB7.Label Finset
variable {f : Fin 8 → Fin 8 → Label}

/-- At most one off-diagonal D-neighbour per vertex. -/
def IsMatching (g : Fin 8 → Fin 8 → Label) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → g x y = D → g x z = D → y = z

theorem fromRows (sym : ∀ i j, f i j = f j i) (matching : IsMatching f)
    {s : Finset (Fin 8)} (r : Rows f s) : Five f where
  symm := sym
  noUUU := by
    intro x y z xy yz xz a b c
    have sep : ∀ {i j}, i ≠ j → f i j = U → ¬ (i ∈ s ↔ j ∈ s) := by
      intro i j ij u e
      have p := (r i j ij).mpr e
      rw [u] at p
      cases p
    have d := sep xy a
    have e := sep yz b
    have g := sep xz c
    by_cases i : x ∈ s <;> by_cases j : y ∈ s <;> by_cases k : z ∈ s <;> simp_all
  D_trans := by
    intro x y z xy yz xz a b
    exact (xz (matching y x z xy.symm yz ((sym _ _).trans a) b)).elim
  D_noK4 := by
    intro a b c d ab ac _ bc _ _ p q
    exact (bc (matching a b c ab ac p q)).elim
  noPPU := by
    intro x y z xy yz xz a b
    have p := (r x z xz).mpr (((r x y xy).mp a).trans ((r y z yz).mp b))
    rw [p]
    decide
  noPPD := by
    intro x y z xy yz xz a b
    have p := (r x z xz).mpr (((r x y xy).mp a).trans ((r y z yz).mp b))
    rw [p]
    decide

/-- No local rules are assumed on either side of this equivalence.
    The three conditions on the right encode exactly the minimizers. -/
theorem extremalEight (g : Fin 8 → Fin 8 → Label) :
    (Five g ∧ (pFours g).card = 2) ↔
    (∀ i j, g i j = g j i) ∧ IsMatching g ∧ ∃ s, s.card = 4 ∧ Rows g s := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨s,hs,r⟩ := (equalityEight h).mp k
    exact ⟨h.symm,fun _ _ _ => matchingEight h r,s,hs,r⟩
  · rintro ⟨sym,m,s,hs,r⟩
    have h := fromRows sym m r
    exact ⟨h,(equalityEight h).mpr ⟨s,hs,r⟩⟩

/-- The forbidden triangle can occur even at equality. -/
theorem sharpWithDPU : ∃ g : Fin 8 → Fin 8 → Label,
    Five g ∧ (pFours g).card = 2 ∧ ¬ Tests.noDPU g := by
  refine ⟨Tests.twoRows,Tests.withDPU.1,?_,Tests.withDPU.2⟩
  apply (equalityEight Tests.withDPU.1).mpr
  refine ⟨{0,1,2,3},by decide,?_⟩
  unfold Rows
  decide +kernel

end Assay
