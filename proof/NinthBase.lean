module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Graph relaxation of Yang, Liu, Li and Deng, arXiv:2612.23626v2, Theorem 3.3.
Keep (b)-(e) and the strict orientation version of (g). Drop (a) and (f).
Rows are reflexive P, columns reflexive D. Their only overlap is equality.
There are no extra bits for arrows on non-P pairs or for loops.
-/

open Finset
open scoped Classical

noncomputable section
namespace Ninth

variable {V : Type}

abbrev Rel (V : Type) := V → V → Prop

structure Graph (V : Type) where
  row : Rel V
  col : Rel V
  arrow : Rel V

def line [Fintype V] (r : Rel V) (x : V) : Finset V := univ.filter (r x)

def U (g : Graph V) (x y : V) : Prop := ¬g.row x y ∧ ¬g.col x y

/-- Exactly one direction on each distinct P pair and only cyclic P triangles. -/
structure Oriented (r a : Rel V) : Prop where
  along : ∀ {x y}, a x y → r x y
  strict : ∀ {x y}, a x y → ¬ a y x
  total : ∀ {x y}, r x y → x ≠ y → a x y ∨ a y x
  cyclic : ∀ {x y z}, a x y → a y z → ¬ a x z

variable [Fintype V]

structure Legal (g : Graph V) : Prop where
  rows : Equivalence g.row
  cols : Equivalence g.col
  apart : ∀ {x y}, g.row x y → g.col x y → x = y
  colCap : ∀ x, (line g.col x).card ≤ 3
  arrows : Oriented g.row g.arrow

@[simp] theorem mem_line {r : Rel V} {x y : V} : y ∈ line r x ↔ r x y := by
  simp [line]

theorem line_eq {r : Rel V} (e : Equivalence r) {x y : V} (h : r x y) :
    line r x = line r y := by
  ext z
  simp only [mem_line]
  exact ⟨e.trans (e.symm h), e.trans h⟩

theorem line_pos {r : Rel V} (e : Equivalence r) (x : V) :
    1 ≤ (line r x).card :=
  card_pos.mpr ⟨x, mem_line.mpr (e.refl x)⟩

omit [Fintype V] in
theorem Oriented.out_unique {r a : Rel V} (o : Oriented r a) (e : Equivalence r)
    {x y z : V} (h : a x y) (k : a x z) : y = z := by
  by_contra ne
  rcases o.total (e.trans (e.symm (o.along h)) (o.along k)) ne with f | f
  · exact o.cyclic h f k
  · exact o.cyclic k f h

omit [Fintype V] in
theorem Oriented.in_unique {r a : Rel V} (o : Oriented r a) (e : Equivalence r)
    {x y z : V} (h : a y x) (k : a z x) : y = z := by
  by_contra ne
  rcases o.total (e.trans (o.along h) (e.symm (o.along k))) ne with f | f
  · exact o.cyclic f k h
  · exact o.cyclic f h k

theorem Legal.rowCap {g : Graph V} (h : Legal g) (x : V) :
    (line g.row x).card ≤ 3 := by
  let s := univ.filter (g.arrow x)
  let t := univ.filter (fun y => g.arrow y x)
  have hs : s.card ≤ 1 := card_le_one.mpr fun _ hy _ hz =>
    h.arrows.out_unique h.rows (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have ht : t.card ≤ 1 := card_le_one.mpr fun _ hy _ hz =>
    h.arrows.in_unique h.rows (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have sub : line g.row x ⊆ insert x (s ∪ t) := by
    intro y hy
    by_cases he : x = y
    · exact mem_insert.mpr (.inl he.symm)
    exact mem_insert.mpr (.inr (mem_union.mpr ((h.arrows.total (mem_line.mp hy) he).imp
      (fun a => mem_filter.mpr ⟨mem_univ _, a⟩) (fun a => mem_filter.mpr ⟨mem_univ _, a⟩))))
  have h1 := card_le_card sub
  have h2 := card_insert_le x (s ∪ t)
  have h3 := card_union_le s t
  omega

/-- A scalar condition. No numbering or ordering of V is needed. -/
def bit (p : Prop) : ℤ := if p then 1 else 0

/-- Ordered count. Each unordered UUU triangle contributes exactly six terms. -/
def ordered (g : Graph V) : ℤ :=
  ∑ i : V, ∑ j : V, ∑ k : V, bit (U g i j) * bit (U g j k) * bit (U g k i)

def HasCount (g : Graph V) (m : ℕ) : Prop := ordered g = 6 * (m : ℤ)

end Ninth
