module

public import NinthGlobal

@[expose] public section

/-! The same gap argument at all multiples of three, starting at nine.
The baseline and difference below are in ordered units. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] {g : Graph V}

def baseline (n : ℤ) := n * (n^2 - 15*n + 58)

private theorem expandCost (n r c : ℤ) :
    contribution n r c = (n^2 - 15*n + 58) + 2*(3-r)^2 + 2*(3-c)^2 +
      6*((3-r)*(3-c)) + 3*(n-8)*((3-r)+(3-c)) := by
  unfold contribution
  ring

theorem defectFormula (h : Legal g) {n : ℕ} (hn : Fintype.card V = n) :
    ordered g = baseline n + 2*(mass g.row + mass g.col) + 6*overlapCost g +
      3*((n:ℤ)-8)*((∑ i, defect g.row i) + ∑ i, defect g.col i) := by
  rw [score_identity h]
  simp only [hn,expandCost,sum_add_distrib, ← mul_sum, sum_const,card_univ,
    nsmul_eq_mul, mass, defect, overlapCost, baseline]
  ring

private theorem side {r : Rel V} (b : Bound r) (m : 3 ∣ Fintype.card V) :
    Triples r ∨ (6 ≤ mass r ∧ 4 ≤ ∑ i, defect r i) := by
  obtain ⟨k,hk⟩ := m
  obtain ⟨s,t⟩ := b.profile
  have := b.mass_eq
  by_cases z : mass r = 0
  · exact .inl (mass_zero z)
  · right
    omega

theorem multipleGap (h : Legal g) {n : ℕ} (hn : Fintype.card V = n)
    (large : 9 ≤ n) (m : 3 ∣ n) :
    (Full g ∧ ordered g = baseline n) ∨
    baseline n + 12*((n:ℤ)-7) ≤ ordered g := by
  have div : 3 ∣ Fintype.card V := hn.symm ▸ m
  by_cases q : Full g
  · left
    refine ⟨q, ?_⟩
    rw [defectFormula h hn]
    norm_num [mass,overlapCost,defect,q.rows,q.cols]
  right
  have := mass_nonneg g.row
  have := mass_nonneg g.col
  have := sum_nonneg (s := univ) (fun i _ => h.rb.nonneg i)
  have := sum_nonneg (s := univ) (fun i _ => h.cb.nonneg i)
  have tot : 6 ≤ mass g.row + mass g.col ∧
      4 ≤ (∑ i, defect g.row i) + ∑ i, defect g.col i := by
    rcases side h.rb div with r|r
    · rcases side h.cb div with c|c
      · exact (q ⟨r,c⟩).elim
      · omega
    · omega
  have p := mul_le_mul_of_nonneg_left tot.2 (show 0 ≤ 3*((n:ℤ)-8) by omega)
  have := h.nonneg
  rw [defectFormula h hn]
  omega

end Ninth
