module

public import LevelsStats

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Ninth.Levels

/-! Certificates use arbitrary finite vertex types. Disjoint unions concatenate
both partitions. New cross pairs are U, so the three defect statistics add. -/
inductive Witness (n : ℕ) (m s a : ℤ) : Prop where
  | ofGraph {V : Type} [Fintype V] (g : Graph V) (size : Fintype.card V = n)
    (valid : Legal g) (stats : Profile g m s a)

variable {V W : Type} [Fintype V] [Fintype W]

def join (r : Rel V) (t : Rel W) : Rel (V ⊕ W)
  | .inl i, .inl j => r i j
  | .inr i, .inr j => t i j
  | _, _ => False

def overlay (g : Graph V) (f : Graph W) : Graph (V ⊕ W) :=
  ⟨join g.row f.row, join g.col f.col, join g.arrow f.arrow⟩

omit [Fintype V] [Fintype W] in
theorem eqJoin {r : Rel V} {t : Rel W} (e : Equivalence r) (b : Equivalence t) :
    Equivalence (join r t) := by
  constructor
  · rintro (i|j)
    · exact e.refl i
    · exact b.refl j
  · rintro (i|i) (j|j) <;> simp only [join] <;> first | exact e.symm | exact b.symm | tauto
  · rintro (i|i) (j|j) (k|k) <;> simp only [join] <;>
      first | exact e.trans | exact b.trans | tauto

@[simp] theorem sizeL (r : Rel V) (t : Rel W) (i : V) :
    (line (join r t) (.inl i)).card = (line r i).card := by
  unfold line
  rw [card_filter,card_filter,Fintype.sum_sum_type]
  simp [join]
  exact (card_filter _ _).symm

@[simp] theorem sizeR (r : Rel V) (t : Rel W) (i : W) :
    (line (join r t) (.inr i)).card = (line t i).card := by
  unfold line
  rw [card_filter,card_filter,Fintype.sum_sum_type]
  simp [join]
  exact (card_filter _ _).symm

theorem overlayLegal {g : Graph V} {f : Graph W} (h : Legal g) (b : Legal f) :
    Legal (overlay g f) := by
  refine ⟨eqJoin h.rows b.rows,eqJoin h.cols b.cols,?_,?_,⟨?_,?_,?_,?_⟩⟩
  · rintro (i|i) (j|j) <;> simp only [overlay,join,Sum.inl.injEq,Sum.inr.injEq] <;>
      first | exact h.apart | exact b.apart | tauto
  · rintro (i|i) <;> simp only [overlay,sizeL,sizeR] <;> first | exact h.colCap _ | exact b.colCap _
  · rintro (i|i) (j|j) <;> simp only [overlay,join] <;>
      first | exact h.arrows.along | exact b.arrows.along | tauto
  · rintro (i|i) (j|j) <;> simp only [overlay,join] <;>
      first | exact h.arrows.strict | exact b.arrows.strict | tauto
  · rintro (i|i) (j|j) <;> simp only [overlay,join,ne_eq,Sum.inl.injEq,Sum.inr.injEq] <;>
      first | exact h.arrows.total | exact b.arrows.total | tauto
  · rintro (i|i) (j|j) (k|k) <;> simp only [overlay,join] <;>
      first | exact h.arrows.cyclic | exact b.arrows.cyclic | tauto

theorem Witness.plus {n k : ℕ} {m s a d e f : ℤ}
    (x : Witness n m s a) (y : Witness k d e f) : Witness (n+k) (m+d) (s+e) (a+f) := by
  obtain ⟨g,r,h,p⟩ := x
  obtain ⟨z,t,b,q⟩ := y
  refine .ofGraph (overlay g z) (by rw [Fintype.card_sum,r,t]) (overlayLegal h b) ?_
  obtain ⟨rfl,rfl,rfl⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := q
  unfold Profile
  simp only [M,S,H,weight,mass,overlapCost,defect,overlay,Fintype.sum_sum_type,sizeL,sizeR]
  exact ⟨by ring, by ring, trivial⟩

theorem Witness.at {n : ℕ} {m s a : ℤ} (x : Witness n m s a) (hn : Fintype.card V = n) :
    ∃ g : Graph V, Legal g ∧ ordered g = eval6 n m s a := by
  obtain @⟨W,inst,g,r,h,p⟩ := x
  let e : V ≃ W := Fintype.equivOfCardEq (hn.trans r.symm)
  refine ⟨pull e g,pullLegal h e,?_⟩
  rw [pullCount h e,exactScore h r,p.1,p.2.1,p.2.2]

end Ninth.Levels
