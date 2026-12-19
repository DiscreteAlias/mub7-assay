module

public import LevelsStats

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Ninth.Levels

/-! Lower bounds, exclusion intervals, and equality for large orders. -/
variable {V : Type} [Fintype V] {g : Graph V} {n : ℕ}

private theorem price7 {r : Rel V} (b : Bound r) (hn : Fintype.card V = 7) :
    (2 * mass r - 3 * weight r = -4 ∧ 4 ≤ (short r).card) ∨
      2 * mass r - 3 * weight r ≥ 2 := by
  have := b.mass_eq
  have a := card_le_univ (short r)
  obtain ⟨x,y⟩ := b.profile
  unfold weight
  omega

theorem seven (h : Legal g) (hn : Fintype.card V = 7) : 12 ≤ ordered g := by
  have a := price7 h.rb hn
  have b := price7 h.cb hn
  have k := h.nonneg
  have low : 4 ≤ (short g.row).card → 4 ≤ (short g.col).card → overlapCost g ≠ 0 := by
    intro r c z
    have hz := (sum_eq_zero_iff_of_nonneg
      (f := fun i => defect g.row i * defect g.col i)
      (fun i _ => mul_nonneg (h.rb.nonneg i) (h.cb.nonneg i))).mp z
    have dj : Disjoint (short g.row) (short g.col) := by
      refine disjoint_left.mpr fun i p q => ?_
      have := hz i (mem_univ i)
      norm_num [defect,mem_short.mp p,mem_short.mp q] at this
    have u := card_le_univ (short g.row ∪ short g.col)
    rw [card_union_of_disjoint dj] at u
    omega
  rw [exactScore h hn]
  norm_num [eval6,baseline,M,S,H]
  omega

def bestShape (g : Graph V) (n : ℕ) : Prop :=
  if n % 3 = 0 then Profile g 0 0 0 else
  if n % 3 = 1 then Profile g 8 4 0 else Profile g 4 4 0

def nextShape (g : Graph V) (n : ℕ) : Prop :=
  if n % 3 = 0 then Profile g 6 4 0 else
  if n % 3 = 1 then (if n = 10 then Profile g 8 6 0 else Profile g 8 4 4)
  else Profile g 4 4 1

private theorem zeroClass (h : Legal g) (hn : Fintype.card V = n) (large : 9 ≤ n)
    (z : n % 3 = 0) (le : ordered g ≤ second6 n) :
    Profile g 0 0 0 ∨ Profile g 6 4 0 := by
  have hr := (minSide h.rb hn).1 z
  have hc := (minSide h.cb hn).1 z
  have := monoSide h.rb
  have := monoSide h.cb
  have base : second6 n = baseline n + 12*((n:ℤ)-7) := by
    simp only [second6,first6,step,show ¬n ≤ 6 by omega,show n ≠ 7 by omega,
      show ¬ n < 3 by omega,show ¬(n = 8 ∨ n = 10) by omega,show ¬ n < 9 by omega,
      z,ite_false,ite_true]
    ring
  rw [base,exactScore h hn] at le
  have hh : 0 ≤ H g := h.nonneg
  by_cases both : mass g.row = 0 ∧ mass g.col = 0
  · left
    have hz : H g = 0 := by
      norm_num [H,overlapCost,defect,mass_zero both.1]
    unfold Profile M S
    omega
  have totals : 6 ≤ M g ∧ 4 ≤ S g := by unfold M S; omega
  have gap := mul_le_mul_of_nonneg_right
    (show (3:ℤ) ≤ 3*((n:ℤ)-8) by omega) (show (0:ℤ) ≤ S g - 4 by omega)
  right
  unfold eval6 at le
  unfold Profile
  refine ⟨?_,?_,?_⟩ <;> linarith only [totals.1,totals.2,hh,gap,le]

private theorem oneClass (h : Legal g) (hn : Fintype.card V = n) (large : 9 ≤ n)
    (z : n % 3 = 1) (le : ordered g ≤ second6 n) :
    Profile g 8 4 0 ∨ (if n = 10 then Profile g 8 6 0 else Profile g 8 4 4) := by
  have hr := (minSide h.rb hn).2.1 z
  have hc := (minSide h.cb hn).2.1 z
  have := monoSide h.rb
  have := monoSide h.cb
  have := h.rb.mass_eq
  have := h.cb.mass_eq
  have totals : 8 ≤ M g ∧ (S g = 4 ∨ 6 ≤ S g) ∧ M g ≤ 2 * S g := by unfold M S; omega
  have hh : 0 ≤ H g := h.nonneg
  have np : S g = 4 → 4 ∣ H g := fun _ => noPair h (by omega)
  rw [exactScore h hn] at le
  by_cases ten : n = 10
  · rw [ten] at le ⊢
    norm_num [second6,first6,step,eval6] at le
    simp only [ite_true,Profile]
    omega
  have since : 13 ≤ n := by omega
  have base : second6 n = eval6 n 8 4 0 + 24 := by
    simp [second6,first6,step,show ¬n ≤ 6 by omega,show n ≠ 7 by omega,
      show ¬ n < 3 by omega,show n ≠ 8 by omega,ten,show ¬ n < 9 by omega,z]
  rw [base] at le
  unfold eval6 at le
  have gap := mul_le_mul_of_nonneg_right
    (show (15:ℤ) ≤ 3*((n:ℤ)-8) by omega) (show (0:ℤ) ≤ S g - 4 by omega)
  have lim : 2 * (M g - 8) + 15*(S g - 4) + 6*H g ≤ 24 := by linarith only [gap,le]
  simp only [ten,ite_false,Profile]
  omega

private theorem twoClass (h : Legal g) (hn : Fintype.card V = n) (large : 9 ≤ n)
    (z : n % 3 = 2) (le : ordered g ≤ second6 n) :
    Profile g 4 4 0 ∨ Profile g 4 4 1 := by
  have hr := (minSide h.rb hn).2.2 z
  have hc := (minSide h.cb hn).2.2 z
  have := h.rb.mass_eq
  have := h.cb.mass_eq
  have totals : (M g = 4 ∨ 10 ≤ M g) ∧ 4 ≤ S g := by unfold M S; omega
  have hh : 0 ≤ H g := h.nonneg
  have since : 11 ≤ n := by omega
  have base : second6 n = eval6 n 4 4 0 + 6 := by
    simp [second6,first6,step,show ¬n ≤ 6 by omega,show n ≠ 7 by omega,
      show ¬ n < 3 by omega,show n ≠ 8 by omega,show n ≠ 10 by omega,
      show ¬ n < 9 by omega,z]
  rw [base,exactScore h hn] at le
  unfold eval6 at le
  have gap := mul_le_mul_of_nonneg_right
    (show (9:ℤ) ≤ 3*((n:ℤ)-8) by omega) (show (0:ℤ) ≤ S g - 4 by omega)
  have lim : 2 * (M g - 4) + 9*(S g - 4) + 6*H g ≤ 6 := by linarith only [gap,le]
  unfold Profile
  omega


theorem lowShapes (h : Legal g) (hn : Fintype.card V = n) (large : 9 ≤ n)
    (le : ordered g ≤ second6 n) : bestShape g n ∨ nextShape g n := by
  unfold bestShape nextShape
  split
  · exact zeroClass h hn large (by assumption) le
  · split
    · exact oneClass h hn large (by assumption) le
    · exact twoClass h hn large (by omega) le

theorem bestValue (h : Legal g) (hn : Fintype.card V = n) (large : 9 ≤ n)
    (b : bestShape g n) : ordered g = first6 n := by
  rw [exactScore h hn]
  unfold first6 bestShape at *
  simp only [show ¬n ≤ 6 by omega,show n ≠ 7 by omega,ite_false]
  unfold Profile at b
  split_ifs at b ⊢ <;> obtain ⟨x,y,z⟩ := b <;> simp [x,y,z,eval6]

theorem nextValue (h : Legal g) (hn : Fintype.card V = n) (large : 9 ≤ n)
    (b : nextShape g n) : ordered g = second6 n := by
  rw [exactScore h hn]
  unfold second6 first6 step
  simp only [show ¬n ≤ 6 by omega,show n ≠ 7 by omega,show ¬ n < 3 by omega,
    show n ≠ 8 by omega,show ¬ n < 9 by omega,false_or,ite_false]
  unfold nextShape Profile at b
  by_cases ten : n = 10
  · rw [ten] at b ⊢
    norm_num at b
    obtain ⟨a,c,d⟩ := b
    norm_num [a,c,d,eval6,baseline]
  simp only [ten,ite_false] at b ⊢
  split_ifs at b ⊢ <;> obtain ⟨x,y,z⟩ := b <;> rw [x,y,z] <;> unfold eval6 <;> ring

theorem positive (hn : 3 ≤ n) : 0 < step n := by
  unfold step
  split_ifs <;> omega

theorem classification (h : Legal g) (hn : Fintype.card V = n) (large : 9 ≤ n) :
    (ordered g = first6 n ↔ bestShape g n) ∧
    (ordered g = second6 n ↔ nextShape g n) := by
  have p := positive (n := n) (by omega)
  have diff : first6 n < second6 n := by unfold second6; omega
  refine ⟨⟨?_,bestValue h hn large⟩,⟨?_,nextValue h hn large⟩⟩
  · intro e
    exact (lowShapes h hn large (by omega)).resolve_right fun q =>
      diff.ne (e.symm.trans (nextValue h hn large q))
  · intro e
    exact (lowShapes h hn large e.le).resolve_left fun q =>
      diff.ne ((bestValue h hn large q).symm.trans e)

/-- Every legal graph is on the first level or above the open gap. -/
theorem dichotomy (h : Legal g) (hn : Fintype.card V = n) :
    ordered g = first6 n ∨ second6 n ≤ ordered g := by
  by_cases hi : 9 ≤ n
  · by_cases a : ordered g ≤ second6 n
    · exact (lowShapes h hn hi a).imp (bestValue h hn hi)
        (fun v => (nextValue h hn hi v).ge)
    · exact .inr (by omega)
  obtain ⟨k,e⟩ := integral h
  unfold HasCount at e
  by_cases r : n ≤ 6
  · have le : second6 n ≤ 6 := by
      unfold second6 step first6
      rw [ite_eq_left r]
      split_ifs <;> omega
    have u : first6 n = 0 := by simp [first6,r]
    omega
  by_cases t : n = 7
  · have h7 := seven h (hn.trans t)
    rw [t]
    norm_num [second6,first6,step]
    omega
  have t8 : n = 8 := by omega
  have h8 := gapEight h (hn.trans t8)
  rw [t8]
  norm_num [second6,first6,step,eval6,baseline,HasCount] at h8 ⊢
  exact h8

end Ninth.Levels
