module

public import NinthCount

@[expose] public section

/-! A full line contributes no defect. A pair contributes one from each
end and a singleton contributes four. Summing by lines gives an exact identity. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] {r : Rel V}

def lines (r : Rel V) : Finset (Finset V) := univ.image (line r)
def short (r : Rel V) : Finset V := univ.filter fun i => (line r i).card = 2
def defect (r : Rel V) (i : V) : ℤ := 3 - ((line r i).card : ℤ)
def mass (r : Rel V) : ℤ := ∑ i, (defect r i)^2

@[simp] theorem mem_short {x : V} : x ∈ short r ↔ (line r x).card = 2 := by
  simp [short]

theorem line_mem (r : Rel V) (x : V) : line r x ∈ lines r :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

theorem related_of_same (e : Equivalence r) {x y : V} (h : line r x = line r y) :
    r x y := by
  rw [← mem_line (r := r), h, mem_line]
  exact e.refl _

structure Bound (r : Rel V) : Prop where
  equiv : Equivalence r
  cap : ∀ i, (line r i).card ≤ 3

variable {g : Graph V}

theorem Legal.rb (h : Legal g) : Bound g.row := ⟨h.rows,h.rowCap⟩
theorem Legal.cb (h : Legal g) : Bound g.col := ⟨h.cols,h.colCap⟩

theorem Bound.nonneg (h : Bound r) (x : V) : 0 ≤ defect r x := by
  have := h.cap x
  unfold defect
  omega

theorem Bound.mass_eq (h : Bound r) :
    mass r + 2 * (Fintype.card V : ℤ) = 6 * ((lines r).card : ℤ) := by
  have f : ∀ x ∈ (univ : Finset V), line r x ∈ lines r := fun x _ => line_mem r x
  calc
    _ = ∑ i : V, ((defect r i)^2 + 2) := by
      simp only [sum_add_distrib, mass, sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ s ∈ lines r, ∑ i ∈ univ.filter (fun i => line r i = s),
          ((defect r i)^2 + 2) := (sum_fiberwise_of_maps_to f _).symm
    _ = ∑ _s ∈ lines r, (6 : ℤ) := by
      refine sum_congr rfl ?_
      intro s hs
      obtain ⟨x, _, rfl⟩ := mem_image.mp hs
      have hf : univ.filter (fun i => line r i = line r x) = line r x := by
        ext i
        simp only [mem_filter,mem_univ,true_and,mem_line]
        exact ⟨fun a => h.equiv.symm (related_of_same h.equiv a),
          fun a => line_eq h.equiv (h.equiv.symm a)⟩
      rw [hf]
      calc
        _ = ∑ _i ∈ line r x, ((defect r x)^2 + 2) := by
          refine sum_congr rfl fun i hi => ?_
          unfold defect
          rw [line_eq h.equiv (mem_line.mp hi : r x i)]
        _ = 6 := by
          rw [sum_const,nsmul_eq_mul]
          have lo := line_pos h.equiv x
          have hi := h.cap x
          unfold defect
          have : (line r x).card = 1 ∨ (line r x).card = 2 ∨ (line r x).card = 3 := by omega
          rcases this with a | a | a <;> norm_num [a]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem mass_nonneg (r : Rel V) : 0 ≤ mass r :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem Bound.min_mass (h : Bound r) (n : Fintype.card V = 8) : 2 ≤ mass r := by
  have := h.mass_eq
  have := mass_nonneg r
  omega

structure Split (r : Rel V) : Prop extends Bound r where
  count : (lines r).card = 3
  pair : (short r).card = 2
  lower : ∀ i, 2 ≤ (line r i).card

theorem Bound.split (h : Bound r) (n : Fintype.card V = 8) (m : mass r = 2) :
    Split r := by
  have hcard := h.mass_eq
  have low (i : V) : 2 ≤ (line r i).card := by
    have hh : (defect r i)^2 ≤ mass r :=
      single_le_sum (f := fun j => (defect r j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    by_contra hl
    have hc : (line r i).card = 1 := by have := line_pos h.equiv i; omega
    norm_num [defect, hc, m] at hh
  refine ⟨h, by omega, ?_, low⟩
  have hm : mass r = ((short r).card : ℤ) := by
    unfold short mass
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    have hc : (line r i).card = 2 ∨ (line r i).card = 3 := by
      have := low i
      have := h.cap i
      omega
    rcases hc with hc | hc <;> norm_num [defect, hc]
  omega

theorem Split.same (h : Split r) {i : V} (hi : i ∈ short r) :
    line r i = short r := by
  refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
  · rw [mem_short, ← line_eq h.equiv (mem_line.mp hj : r i j)]
    exact mem_short.mp hi
  · rw [h.pair, mem_short.mp hi]

theorem Split.related (h : Split r) {i j : V} (a : i ∈ short r) (b : j ∈ short r) :
    r i j := by
  rw [← mem_line (r := r), h.same a]
  exact b

theorem Split.closed (h : Split r) {i j : V} (a : i ∈ short r) (b : r i j) :
    j ∈ short r := by
  rw [← h.same a, mem_line]
  exact b

theorem Split.full (h : Split r) {i : V} (a : i ∉ short r) : (line r i).card = 3 := by
  have := h.lower i
  have := h.cap i
  rw [mem_short] at a
  omega

theorem Split.member (h : Split r) : short r ∈ lines r := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (short r).card by rw [h.pair]; decide)
  rw [← h.same hi]
  exact line_mem _ _

theorem Split.sumDef (h : Split r) : ∑ i, defect r i = 2 := by
  have he : (∑ i, defect r i) = ((short r).card : ℤ) := by
    unfold short
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : i ∈ short r
    · norm_num [defect, mem_short.mp e]
    · norm_num [defect, h.full e]
  rw [he,h.pair]
  norm_num

end Ninth
