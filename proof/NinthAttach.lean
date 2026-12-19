module

public import NinthRigidity

@[expose] public section

/-! Construct legal extensions on Option V. The point none is new.
The two bits specify whether to join the old short row and column. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth

variable {V : Type}

/-- Restrict a graph by deleting the distinguished vertex. -/
def trim (r : Rel (Option V)) : Rel V := fun i j => r (some i) (some j)
def erase (G : Graph (Option V)) : Graph V :=
  ⟨trim G.row, trim G.col, trim G.arrow⟩

def extendLine (r : Rel V) (s : Finset V) : Rel (Option V)
  | none, none => True
  | none, some j => j ∈ s
  | some i, none => i ∈ s
  | some i, some j => r i j

def out (a : Rel V) (i : V) := ∃ j, a i j

def extendArrow (a : Rel V) (s : Finset V) : Rel (Option V)
  | none, none => False
  | none, some j => j ∈ s ∧ out a j
  | some i, none => i ∈ s ∧ ¬out a i
  | some i, some j => a i j

variable [Fintype V] {r : Rel V} {g : Graph V}

def Extension (g : Graph V) (G : Graph (Option V)) : Prop :=
  Legal G ∧ erase G = g

def joins (R : Rel (Option V)) : Finset V :=
  univ.filter fun i => R none (some i)

@[simp] theorem mem_joins {i : V} {R : Rel (Option V)} :
    i ∈ joins R ↔ R none (some i) := by simp [joins]

def pick (r : Rel V) (b : Bool) := if b then short r else ∅

def attach (g : Graph V) (p d : Bool) : Graph (Option V) :=
  ⟨extendLine g.row (pick g.row p), extendLine g.col (pick g.col d),
   extendArrow g.arrow (pick g.row p)⟩

private theorem to_sum {W : Type} [Fintype W] (p : W → Prop) :
    (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
  simpa only [Nat.cast_id] using (sum_boole (R := ℕ) p univ).symm

theorem count_none (R : Rel (Option V)) (h : Equivalence R) :
    (line R none).card = 1 + (joins R).card := by
  unfold line joins
  rw [to_sum, to_sum, Fintype.sum_option]
  simp [h.refl]

theorem count_some (R : Rel (Option V)) (h : Equivalence R) (i : V) :
    (line R (some i)).card =
      (line (trim R) i).card + if i ∈ joins R then 1 else 0 := by
  unfold line
  rw [to_sum, to_sum, Fintype.sum_option, add_comm]
  have e : R (some i) none ↔ R none (some i) := ⟨h.symm, h.symm⟩
  simp only [mem_joins, e, trim]
  rfl

@[simp] theorem joined (r : Rel V) (s : Finset V) : joins (extendLine r s) = s := by
  ext i
  simp [extendLine]

theorem pick_sub (r : Rel V) (b : Bool) : pick r b ⊆ short r := by
  cases b <;> simp [pick]

private theorem pick_closed (h : Split r) (b : Bool) {i j : V}
    (a : i ∈ pick r b) (c : r i j) : j ∈ pick r b := by
  cases b
  · simp [pick] at a
  · exact h.closed a c

theorem lift_equiv (h : Split r) (b : Bool) : Equivalence (extendLine r (pick r b)) := by
  constructor
  · rintro (_|x)
    · exact True.intro
    · exact h.equiv.refl x
  · rintro (_|x) (_|y) he
    · exact he
    · exact he
    · exact he
    · exact h.equiv.symm he
  · rintro (_|x) (_|y) (_|z) a c
    · trivial
    · exact c
    · exact True.intro
    · exact pick_closed h b a c
    · exact a
    · exact h.related (pick_sub _ _ a) (pick_sub _ _ c)
    · exact pick_closed h b c (h.equiv.symm a)
    · exact h.equiv.trans a c

theorem lift_bound (h : Split r) (b : Bool) : Bound (extendLine r (pick r b)) := by
  have he := lift_equiv h b
  refine ⟨he, ?_⟩
  rintro (_|x)
  · rw [count_none _ he, joined]
    have hh := card_le_card (pick_sub r b)
    rw [h.pair] at hh
    omega
  · rw [count_some _ he, joined]
    change (line r x).card + _ ≤ 3
    split
    · next hx => rw [mem_short.mp (pick_sub _ _ hx)]
    · simpa using h.cap x

/-- A point in a short row cannot have both an old incoming and outgoing edge. -/
theorem no_through (h : Legal g) {x y : V} (hy : y ∈ short g.row)
    (a : g.arrow x y) : ¬ out g.arrow y := by
  rintro ⟨z,b⟩
  have hs : ((line g.row y).erase y).card ≤ 1 := by
    rw [card_erase_of_mem (mem_line.mpr (h.rows.refl _)), mem_short.mp hy]
  have hx : x ≠ y := by rintro rfl; exact h.arrows.strict a a
  have hz : z ≠ y := by rintro rfl; exact h.arrows.strict b b
  have he := card_le_one.mp hs x (mem_erase.mpr
    ⟨hx, mem_line.mpr (h.rows.symm (h.arrows.along a))⟩)
    z (mem_erase.mpr ⟨hz, mem_line.mpr (h.arrows.along b)⟩)
  subst z
  exact h.arrows.strict a b

theorem lift_arrows (h : Legal g) (b : Bool) :
    Oriented (extendLine g.row (pick g.row b)) (extendArrow g.arrow (pick g.row b)) := by
  constructor
  · rintro (_|x) (_|y) a
    · exact True.intro
    · exact a.1
    · exact a.1
    · exact h.arrows.along a
  · rintro (_|x) (_|y) a c
    · exact a
    · exact c.2 a.2
    · exact a.2 c.2
    · exact h.arrows.strict a c
  · rintro (_|x) (_|y) a ne
    · exact (ne rfl).elim
    · by_cases e : out g.arrow y
      · exact .inl ⟨a,e⟩
      · exact .inr ⟨a,e⟩
    · by_cases e : out g.arrow x
      · exact .inr ⟨a,e⟩
      · exact .inl ⟨a,e⟩
    · exact h.arrows.total a (fun e => ne (congrArg some e))
  · rintro (_|x) (_|y) (_|z) a c d
    · exact a
    · exact a
    · exact d
    · exact no_through h (pick_sub _ _ d.1) c d.2
    · exact c
    · exact a.2 ⟨z,d⟩
    · exact d.2 ⟨y,a⟩
    · exact h.arrows.cyclic a c d

theorem attachLegal (h : Legal g) (q : Punctured g) (p d : Bool) :
    Extension g (attach g p d) := by
  refine ⟨⟨lift_equiv q.rows p, lift_equiv q.cols d, ?_, (lift_bound q.cols d).cap,
    lift_arrows h p⟩, rfl⟩
  rintro (_|x) (_|y) a b
  · rfl
  · exact (disjoint_left.mp q.hole (pick_sub _ _ a) (pick_sub _ _ b)).elim
  · exact (disjoint_left.mp q.hole (pick_sub _ _ a) (pick_sub _ _ b)).elim
  · exact congrArg some (h.apart a b)

end Ninth
