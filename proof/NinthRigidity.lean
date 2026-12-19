module

public import NinthLines

@[expose] public section

/-! The lower bounds, equality cases, and incidence geometry on arbitrary
finite vertex types. The coordinates are the two equivalence classes
containing a vertex. No choice of row or column names is baked in. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth

variable {V : Type} [Fintype V] {g : Graph V}

def overlapCost (g : Graph V) : ℤ :=
  ∑ i, defect g.row i * defect g.col i

theorem Legal.nonneg (h : Legal g) : 0 ≤ overlapCost g :=
  sum_nonneg fun i _ => mul_nonneg (h.rb.nonneg i) (h.cb.nonneg i)

private theorem atEight (r c : ℕ) :
    contribution 8 r c = 2 + 2 * (3-(r:ℤ))^2 + 2 * (3-(c:ℤ))^2 +
    6 * ((3-(r:ℤ))*(3-(c:ℤ))) := by unfold contribution; ring

private theorem atNine (r c : ℕ) :
    contribution 9 r c = 4 + 2 * (3-(r:ℤ))^2 + 2 * (3-(c:ℤ))^2 +
    6 * ((3-(r:ℤ))*(3-(c:ℤ))) + 3 * (3-(r:ℤ)) + 3 * (3-(c:ℤ)) := by
  unfold contribution
  ring

theorem identityEight (h : Legal g) (n : Fintype.card V = 8) :
    ordered g = 16 + 2 * mass g.row + 2 * mass g.col + 6 * overlapCost g := by
  rw [score_identity h]
  simp only [n, Nat.cast_ofNat, atEight, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, mass, defect, overlapCost]
  ring

theorem identityNine (h : Legal g) (n : Fintype.card V = 9) :
    ordered g = 36 + 2 * mass g.row + 2 * mass g.col + 6 * overlapCost g
      + 3 * (∑ i, defect g.row i) + 3 * (∑ i, defect g.col i) := by
  rw [score_identity h]
  simp only [n, Nat.cast_ofNat, atNine, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, mass, defect, overlapCost]
  ring

/-- Two partitions of sizes 3,3,2. The two short classes are disjoint. -/
structure Punctured (g : Graph V) : Prop where
  rows : Split g.row
  cols : Split g.col
  hole : Disjoint (short g.row) (short g.col)

/-- Every row and every column is a triple. -/
structure Full (g : Graph V) : Prop where
  rows : ∀ i, (line g.row i).card = 3
  cols : ∀ i, (line g.col i).card = 3

theorem minimumEight (h : Legal g) (n : Fintype.card V = 8) : 6 * 4 ≤ ordered g := by
  have := h.rb.min_mass n
  have := h.cb.min_mass n
  have := h.nonneg
  rw [identityEight h n]
  omega

theorem rigidityEight (h : Legal g) (n : Fintype.card V = 8) :
    HasCount g 4 ↔ Punctured g := by
  have id8 := identityEight h n
  have hr := h.rb.min_mass n
  have hc := h.cb.min_mass n
  have ho := h.nonneg
  unfold HasCount
  constructor
  · intro e
    have eq : overlapCost g = 0 := by omega
    have hz := (sum_eq_zero_iff_of_nonneg
      (f := fun i => defect g.row i * defect g.col i)
      (fun i _ => mul_nonneg (h.rb.nonneg i) (h.cb.nonneg i))).mp eq
    refine ⟨h.rb.split n (by omega), h.cb.split n (by omega), disjoint_left.mpr ?_⟩
    intro x hx hy
    have := hz x (mem_univ x)
    norm_num [defect, mem_short.mp hx, mem_short.mp hy] at this
  · intro q
    have a := h.rb.mass_eq
    have b := h.cb.mass_eq
    have := q.rows.count
    have := q.cols.count
    have hz : overlapCost g = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ short g.row
      · have hh := q.cols.full (disjoint_left.mp q.hole hi)
        norm_num [defect, hh]
      · norm_num [defect, q.rows.full hi]
    omega

theorem mass_zero {r : Rel V} (h : mass r = 0) (i : V) :
    (line r i).card = 3 := by
  have := (sum_eq_zero_iff_of_nonneg (f := fun x => (defect r x)^2)
    (fun _ _ => sq_nonneg _)).mp h i (mem_univ i)
  have hi : defect r i = 0 := by nlinarith
  unfold defect at hi
  omega

theorem minimumNine (h : Legal g) (n : Fintype.card V = 9) : 6 * 6 ≤ ordered g := by
  have := h.nonneg
  have := mass_nonneg g.row
  have := mass_nonneg g.col
  have := sum_nonneg (s := univ) (fun i _ => h.rb.nonneg i)
  have := sum_nonneg (s := univ) (fun i _ => h.cb.nonneg i)
  rw [identityNine h n]
  omega

theorem rigidityNine (h : Legal g) (n : Fintype.card V = 9) :
    HasCount g 6 ↔ Full g := by
  have := h.nonneg
  have := mass_nonneg g.row
  have := mass_nonneg g.col
  have := sum_nonneg (s := univ) (fun i _ => h.rb.nonneg i)
  have := sum_nonneg (s := univ) (fun i _ => h.cb.nonneg i)
  have := identityNine h n
  unfold HasCount
  constructor
  · intro hu
    exact ⟨mass_zero (by omega),mass_zero (by omega)⟩
  · intro q
    rw [score_identity h]
    norm_num [n, q.rows, q.cols, contribution]

def positions (g : Graph V) := univ.image fun i => (line g.row i, line g.col i)
def rectangle (g : Graph V) := lines g.row ×ˢ lines g.col

theorem Legal.coordinates (h : Legal g) :
    (positions g).card = Fintype.card V ∧ positions g ⊆ rectangle g := by
  constructor
  · rw [positions, ← card_univ, card_image_iff]
    intro x _ y _ e
    exact h.apart (related_of_same h.rows (congrArg Prod.fst e))
      (related_of_same h.cols (congrArg Prod.snd e))
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨line_mem _ _,line_mem _ _⟩

theorem puncturedBoard (h : Legal g) (n : Fintype.card V = 8) (opt : HasCount g 4) :
    (lines g.row).card = 3 ∧ (lines g.col).card = 3 ∧
    positions g = (rectangle g).erase (short g.row, short g.col) := by
  have q := (rigidityEight h n).mp opt
  have hp : (short g.row, short g.col) ∈ rectangle g :=
    mem_product.mpr ⟨q.rows.member,q.cols.member⟩
  refine ⟨q.rows.count, q.cols.count, eq_of_subset_of_card_le ?_ ?_⟩
  · intro p e
    refine mem_erase.mpr ⟨?_, h.coordinates.2 e⟩
    rintro rfl
    obtain ⟨i,_,he⟩ := mem_image.mp e
    have a : line g.row i = short g.row := congrArg Prod.fst he
    have b : line g.col i = short g.col := congrArg Prod.snd he
    exact disjoint_left.mp q.hole (a ▸ mem_line.mpr (h.rows.refl i) : i ∈ short g.row)
      (b ▸ mem_line.mpr (h.cols.refl i) : i ∈ short g.col)
  · rw [card_erase_of_mem hp, rectangle, card_product, q.rows.count, q.cols.count,
        h.coordinates.1, n]

theorem fullBoard (h : Legal g) (n : Fintype.card V = 9) (opt : HasCount g 6) :
    (lines g.row).card = 3 ∧ (lines g.col).card = 3 ∧ positions g = rectangle g := by
  have q := (rigidityNine h n).mp opt
  have a := h.rb.mass_eq
  have b := h.cb.mass_eq
  have hm : mass g.row = 0 := by norm_num [mass,defect,q.rows]
  have hn : mass g.col = 0 := by norm_num [mass,defect,q.cols]
  have hr : (lines g.row).card = 3 := by omega
  have hc : (lines g.col).card = 3 := by omega
  refine ⟨hr,hc,eq_of_subset_of_card_le h.coordinates.2 ?_⟩
  rw [rectangle,card_product,hr,hc,h.coordinates.1,n]

end Ninth
