module

public import NinthBase

@[expose] public section

/-! Count ordered U triangles by inclusion-exclusion, then collect the
contribution of each point. The last overlap is a row or a column. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] {g : Graph V}

private theorem both (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b]

private theorem either (p q : Prop) : bit (p ∨ q) = bit p + bit q - bit (p ∧ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b]

def near (g : Graph V) (x y : V) := g.row x y ∨ g.col x y

omit [Fintype V] in
private theorem away (g : Graph V) (x y : V) : bit (U g x y) = 1 - bit (near g x y) := by
  by_cases a : g.row x y <;> by_cases b : g.col x y <;> simp [U,near,bit,a,b]

private theorem common (h : Legal g) (x y : V) :
    (g.row x y ∧ g.col x y) ↔ x = y :=
  ⟨fun ⟨a,b⟩ => h.apart a b, fun e => e ▸ ⟨h.rows.refl _, h.cols.refl _⟩⟩

private theorem reverse_near (h : Legal g) (x y : V) :
    near g x y = near g y x := by
  apply propext
  exact ⟨Or.imp h.rows.symm h.cols.symm, Or.imp h.rows.symm h.cols.symm⟩

private theorem same_line (h : Legal g) (x y z : V) :
    (near g x y ∧ near g y z ∧ near g z x) ↔
    (g.row x y ∧ g.row x z) ∨ (g.col x y ∧ g.col x z) := by
  constructor
  · rintro ⟨a|a,b|b,c|c⟩
    · exact .inl ⟨a, h.rows.symm c⟩
    · exact .inl ⟨a, h.rows.trans a b⟩
    · exact .inl ⟨a, h.rows.symm c⟩
    · exact .inr ⟨h.cols.symm (h.cols.trans b c), h.cols.symm c⟩
    · exact .inl ⟨h.rows.symm (h.rows.trans b c), h.rows.symm c⟩
    · exact .inr ⟨a, h.cols.symm c⟩
    · exact .inr ⟨a, h.cols.trans a b⟩
    · exact .inr ⟨a, h.cols.symm c⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨.inl a,.inl (h.rows.trans (h.rows.symm a) b),.inl (h.rows.symm b)⟩
    · exact ⟨.inr a,.inr (h.cols.trans (h.cols.symm a) b),.inr (h.cols.symm b)⟩

private theorem triangle (h : Legal g) (x y z : V) :
    bit (near g x y) * bit (near g y z) * bit (near g z x) =
    bit (g.row x y) * bit (g.row x z) + bit (g.col x y) * bit (g.col x z)
      - bit (x=y) * bit (x=z) := by
  rw [mul_assoc, ← both, ← both, same_line h, either, ← both, ← both, ← both]
  have : ((g.row x y ∧ g.row x z) ∧ (g.col x y ∧ g.col x z)) ↔
      (x=y ∧ x=z) := by
    rw [← common h x y, ← common h x z]
    exact and_and_and_comm
  rw [this]

private def wedge (g : Graph V) (x y z : V) :=
  bit (near g x y) * bit (near g x z) - bit (near g x y)

private def overlap (g : Graph V) (x y z : V) :=
  bit (g.row x y) * bit (g.row x z) + bit (g.col x y) * bit (g.col x z)
    - bit (x=y) * bit (x=z)

private theorem expand (h : Legal g) (x y z : V) :
    bit (U g x y) * bit (U g y z) * bit (U g z x) =
    1 + wedge g x y z + wedge g y z x + wedge g z x y - overlap g x y z := by
  unfold overlap wedge
  rw [away, away, away, ← triangle h, reverse_near h x z, reverse_near h y x,
    reverse_near h z y]
  ring

private theorem rotate (f : V → V → V → ℤ) :
    (∑ x, ∑ y, ∑ z, f y z x) = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

private theorem sumBit (r : Rel V) (x : V) :
    (∑ y, bit (r x y)) = ((line r x).card : ℤ) := by
  exact sum_boole (r x) univ

private theorem sumDiag (x : V) : (line Eq x).card = 1 := by
  have hs : line Eq x = {x} := by ext y; rw [mem_line, mem_singleton]; exact eq_comm
  rw [hs, card_singleton]

private theorem sumNear (h : Legal g) (x : V) :
    (∑ y, bit (near g x y)) =
      ((line g.row x).card : ℤ) + (line g.col x).card - 1 := by
  simp only [near, either, common h, sum_sub_distrib, sum_add_distrib, sumBit, sumDiag, Int.natCast_one]

def contribution (n r c : ℤ) : ℤ :=
  n^2 + 3*((r+c-1)^2 - (r+c-1)*n) - (r^2+c^2-1)

private theorem pair_sum (f : V → ℤ) :
    (∑ y, ∑ z, f y * f z) = (∑ y, f y)^2 := by
  rw [sq, sum_mul]
  simp only [mul_sum]

private theorem local_count (h : Legal g) (x : V) :
    (∑ _y : V, ∑ _z : V, (1 : ℤ)) + 3 * (∑ y, ∑ z, wedge g x y z)
      - (∑ y, ∑ z, overlap g x y z) =
    contribution (Fintype.card V) (line g.row x).card (line g.col x).card := by
  unfold wedge overlap contribution
  simp only [sum_add_distrib, sum_sub_distrib, pair_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sumNear h, sumBit, sumDiag, Int.natCast_one]
  ring

theorem score_identity (h : Legal g) :
    ordered g = ∑ i, contribution (Fintype.card V) (line g.row i).card (line g.col i).card := by
  unfold ordered
  simp only [expand h, sum_add_distrib, sum_sub_distrib]
  rw [← rotate (fun i j k => wedge g k i j), rotate (wedge g)]
  simp_rw [← local_count h]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

end Ninth
