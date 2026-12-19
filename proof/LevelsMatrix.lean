module

public import LevelsStats

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Ninth.Levels

/-! Compress any legal board into its joint row and column size counts.
The nine entries satisfy the margins and the simple-graph capacities. -/
variable {V : Type} [Fintype V] {g : Graph V} {r : Rel V}

def blocks (r : Rel V) (k : ℕ) := (lines r).filter fun l => l.card = k
def num (r : Rel V) (k : ℕ) := (blocks r k).card
def atSize (r : Rel V) (k : ℕ) := univ.filter fun i => (line r i).card = k
def cells (r c : Rel V) (i j : ℕ) := (atSize r i ∩ atSize c j).card

@[simp] theorem inSize {k : ℕ} {i : V} : i ∈ atSize r k ↔ (line r i).card = k := by
  simp [atSize]

theorem npts (b : Bound r) (k : ℕ) : (atSize r k).card = k * num r k := by
  have mem : ∀ i ∈ atSize r k, line r i ∈ blocks r k :=
    fun i hi => mem_filter.mpr ⟨line_mem _ _,inSize.mp hi⟩
  have count : (∑ i ∈ atSize r k, (1:ℕ)) = ∑ _s ∈ blocks r k, k := by
    rw [← sum_fiberwise_of_maps_to mem]
    refine sum_congr rfl ?_
    intro s hs
    obtain ⟨hs,hk⟩ := mem_filter.mp hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    have he : (atSize r k).filter (fun i => line r i = line r x) = line r x := by
      ext i
      simp only [mem_filter,inSize,mem_line]
      constructor
      · exact fun p => b.equiv.symm (related_of_same b.equiv p.2)
      intro hy
      have he := line_eq b.equiv (b.equiv.symm hy)
      exact ⟨by rw [he,hk],he⟩
    simp [he,hk]
  simpa [num, mul_comm] using count

theorem parts (b : Bound r) (s : Finset V) : s.card =
    (s ∩ atSize r 1).card + (s ∩ atSize r 2).card + (s ∩ atSize r 3).card := by
  have eq : s = ((s ∩ atSize r 1) ∪ (s ∩ atSize r 2)) ∪ (s ∩ atSize r 3) := by
    ext i
    have := line_pos b.equiv i
    have := b.cap i
    simp only [mem_union,mem_inter,inSize]
    by_cases e : i ∈ s <;> simp [e]
    omega
  have ab : Disjoint (s ∩ atSize r 1) (s ∩ atSize r 2) := by
    simp only [disjoint_left,mem_inter,inSize]
    grind
  have ac : Disjoint ((s ∩ atSize r 1) ∪ (s ∩ atSize r 2)) (s ∩ atSize r 3) := by
    simp only [disjoint_left,mem_union,mem_inter,inSize]
    grind
  exact (congrArg Finset.card eq).trans (by rw [card_union_of_disjoint ac,card_union_of_disjoint ab])

theorem margins (b : Bound r) : Fintype.card V =
    num r 1 + 2*num r 2 + 3*num r 3 := by
  simpa only [card_univ,univ_inter,npts b,one_mul] using parts b univ

theorem sideStats (b : Bound r) : mass r = 4 * (num r 1 : ℤ) + 2 * (num r 2 : ℤ) ∧
    weight r = 2 * (num r 1 : ℤ) + 2 * (num r 2 : ℤ) := by
  have h1 : (singles r).card = 1 * num r 1 := npts b 1
  have h2 : (short r).card = 2 * num r 2 := npts b 2
  simpa only [weight,h1,h2,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,one_mul] using b.profile

theorem capacity (h : Legal g) (i j : ℕ) :
    cells g.row g.col i j ≤ num g.row i * num g.col j := by
  unfold cells num
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (line g.row x,line g.col x))
  · intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨line_mem _ _,inSize.mp a⟩,
      mem_filter.mpr ⟨line_mem _ _,inSize.mp b⟩⟩
  · intro x _ y _ e
    exact h.apart (related_of_same h.rows (congrArg Prod.fst e))
      (related_of_same h.cols (congrArg Prod.snd e))

theorem joint (h : Legal g) : H g =
    4 * (cells g.row g.col 1 1 : ℤ) + 2 * (cells g.row g.col 1 2 : ℤ) +
    2 * (cells g.row g.col 2 1 : ℤ) + (cells g.row g.col 2 2 : ℤ) := by
  have val (i j : ℕ) : (cells g.row g.col i j : ℤ) =
      ∑ x, if (line g.row x).card = i ∧ (line g.col x).card = j then (1:ℤ) else 0 := by
    rw [sum_boole]
    unfold cells
    congr 2
    ext
    simp
  unfold H overlapCost
  simp only [val,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have opts {t : Rel V} (b : Bound t) : (line t i).card = 1 ∨
      (line t i).card = 2 ∨ (line t i).card = 3 := by
    have := line_pos b.equiv i
    have := b.cap i
    omega
  rcases opts h.rb with x|x|x <;> rcases opts h.cb with y|y|y <;> norm_num [defect,x,y]

end Ninth.Levels
