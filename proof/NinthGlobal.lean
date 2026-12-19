module

public import NinthRigidity

@[expose] public section

/-! A global gap, without assuming the existence of an optimal deletion.
A singleton contributes four to the mass and two to the sum of defects.
Each endpoint of a two-point class contributes one to both. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] {r : Rel V} {g : Graph V}

def singles (r : Rel V) : Finset V := univ.filter fun i => (line r i).card = 1

/-- Four classes of sizes 3,3,2,1. The two points on short lines form one pair. -/
def Fractured (r : Rel V) : Prop :=
  (lines r).card = 4 ∧ (singles r).card = 1 ∧ (short r).card = 2

def Triples (r : Rel V) : Prop := ∀ i, (line r i).card = 3

theorem Bound.profile (h : Bound r) :
    mass r = 4 * ((singles r).card : ℤ) + ((short r).card : ℤ) ∧
    (∑ i, defect r i) = 2 * ((singles r).card : ℤ) + ((short r).card : ℤ) := by
  unfold mass singles short
  constructor <;> rw [← sum_boole, ← sum_boole, mul_sum, ← sum_add_distrib] <;>
    refine sum_congr rfl fun i _ => ?_ <;>
    have lo := line_pos h.equiv i <;>
    have hi := h.cap i <;>
    have hc : (line r i).card = 1 ∨ (line r i).card = 2 ∨ (line r i).card = 3 := by omega
  all_goals rcases hc with a | a | a <;> norm_num [defect,a]

private def penalty (r : Rel V) := 2 * mass r + 3 * ∑ i, defect r i

private theorem tr_zero (q : Triples r) : penalty r = 0 := by
  unfold Triples at q
  norm_num [penalty, mass, defect, q]

private theorem prices (h : Bound r) (n : Fintype.card V = 9) :
    (penalty r = 0 ∨ 24 ≤ penalty r) ∧
    (penalty r = 0 ↔ Triples r) ∧ (penalty r = 24 ↔ Fractured r) := by
  have hm := h.mass_eq
  obtain ⟨s,t⟩ := h.profile
  unfold penalty
  refine ⟨by omega, ⟨fun _ => mass_zero (by omega), tr_zero⟩, ?_⟩
  unfold Fractured
  omega

/-- There are no scores strictly between six and ten, on *any* legal nine-set. -/
theorem globalGap (h : Legal g) (n : Fintype.card V = 9) :
    HasCount g 6 ∨ 6 * 10 ≤ ordered g := by
  obtain ⟨a,b,_⟩ := prices h.rb n
  obtain ⟨c,d,_⟩ := prices h.cb n
  by_cases f : penalty g.row = 0 ∧ penalty g.col = 0
  · exact .inl ((rigidityNine h n).mpr ⟨b.mp f.1,d.mp f.2⟩)
  right
  have := h.nonneg
  rw [identityNine h n]
  unfold penalty at *
  omega

/-- Equality in the second bound forces one split triple on exactly one side. -/
theorem runnerUp (h : Legal g) (n : Fintype.card V = 9) :
    HasCount g 10 ↔
    (Fractured g.row ∧ Triples g.col) ∨ (Triples g.row ∧ Fractured g.col) := by
  obtain ⟨a,b,e⟩ := prices h.rb n
  obtain ⟨c,d,f⟩ := prices h.cb n
  have split : ordered g = 36 + penalty g.row + penalty g.col + 6 * overlapCost g := by
    rw [identityNine h n]
    unfold penalty
    ring
  have no_overlap : Triples g.row ∨ Triples g.col → overlapCost g = 0 := by
    rintro (t | t) <;> unfold Triples at t <;> norm_num [overlapCost, defect, t]
  have := h.nonneg
  unfold HasCount
  constructor
  · intro opt
    by_cases z : penalty g.row = 0 ∧ penalty g.col = 0
    · have := no_overlap (.inl (b.mp z.1))
      omega
    rw [← b, ← d, ← e, ← f]
    omega
  · intro p
    have := no_overlap (p.elim (fun u => .inr u.2) (fun u => .inl u.1))
    rw [← b, ← d, ← e, ← f] at p
    omega

end Ninth
