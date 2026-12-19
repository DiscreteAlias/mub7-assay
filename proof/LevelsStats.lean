module

public import NinthGeneral
public import NinthRecovery
public import NinthTriples

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Ninth.Levels

/-! Scores in ordered units. Dividing by six counts unordered triples.
"Second" means the next distinct attainable score. -/
variable {V : Type} [Fintype V] {g : Graph V}

def weight (r : Rel V) : ℤ := ∑ i, defect r i
def M (g : Graph V) : ℤ := mass g.row + mass g.col
def S (g : Graph V) : ℤ := weight g.row + weight g.col
def H (g : Graph V) : ℤ := overlapCost g

def Profile (g : Graph V) (m s a : ℤ) : Prop := M g = m ∧ S g = s ∧ H g = a

def eval6 (n : ℕ) (m s a : ℤ) := baseline n + 2*m + 3*((n:ℤ)-8)*s + 6*a

def first6 (n : ℕ) : ℤ :=
  if n ≤ 6 then 0 else if n = 7 then 12 else
  if n % 3 = 0 then baseline n else
  if n % 3 = 1 then eval6 n 8 4 0 else eval6 n 4 4 0

def step (n : ℕ) : ℤ :=
  if n < 3 then 0 else if n = 8 ∨ n = 10 then 2 else
  if n < 9 then 1 else if n % 3 = 0 then 2*((n:ℤ)-7)
  else if n % 3 = 1 then 4 else 1

def second6 (n : ℕ) := first6 n + 6 * step n

theorem exactScore (h : Legal g) {n : ℕ} (hn : Fintype.card V = n) :
    ordered g = eval6 n (M g) (S g) (H g) := by
  rw [defectFormula h hn]
  unfold eval6 M S H weight
  ring

theorem integral (h : Legal g) : ∃ k : ℕ, HasCount g k := by
  let e := (Fintype.equivFin V).symm
  exact ⟨_, (pullCount h e).symm.trans (unordered (pullLegal h e))⟩

theorem tiny (h : Legal g) (n : Fintype.card V ≤ 2) : ordered g = 0 := by
  let e := (Fintype.equivFin V).symm
  have empty : triangles (pull e g) = ∅ := by
    ext ⟨i,j,k⟩
    simp only [triangles,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    rintro ⟨a,b,_⟩
    omega
  rw [← pullCount h e]
  have ht := unordered (pullLegal h e)
  simpa [HasCount,empty] using ht

theorem monoSide {r : Rel V} (b : Bound r) :
    0 ≤ mass r ∧ 0 ≤ weight r ∧ mass r ≤ 2 * weight r ∧
    weight r ≤ mass r ∧ mass r - weight r = 2 * ((singles r).card : ℤ) := by
  obtain ⟨f,k⟩ := b.profile
  unfold weight
  omega

theorem minSide {r : Rel V} (b : Bound r) {n : ℕ} (hn : Fintype.card V = n) :
    (n % 3 = 0 → (mass r = 0 ∨ (6 ≤ mass r ∧ 4 ≤ weight r))) ∧
    (n % 3 = 1 → (4 ≤ mass r ∧ 2 ≤ weight r)) ∧
    (n % 3 = 2 → (2 ≤ mass r ∧ 2 ≤ weight r)) := by
  have hm := b.mass_eq
  obtain ⟨f,k⟩ := b.profile
  unfold weight
  omega

theorem noPair (h : Legal g) (e : M g = 2 * S g) : 4 ∣ H g := by
  obtain ⟨a,b⟩ := h.rb.profile
  obtain ⟨c,d⟩ := h.cb.profile
  unfold M S weight at e
  have side {r : Rel V} (v : Bound r) (z : (short r).card = 0) (i : V) :
      2 ∣ defect r i := by
    have m : (line r i).card ≠ 2 := fun p => by
      have k := mem_short.mpr p
      rw [card_eq_zero.mp z] at k
      exact notMem_empty _ k
    have := v.cap i
    have := line_pos v.equiv i
    unfold defect
    omega
  unfold H overlapCost
  apply dvd_sum
  intro i _
  exact show (2:ℤ)*2 ∣ _ from mul_dvd_mul (side h.rb (by omega) i) (side h.cb (by omega) i)

end Ninth.Levels
