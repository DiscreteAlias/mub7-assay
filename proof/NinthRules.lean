module

public import NinthBase

@[expose] public section

/-! Translation to and from symmetric labels on distinct pairs.
Only strict orientations are counted. Labels on the diagonal are ignored. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth

inductive Colour where
  | P | D | U
  deriving DecidableEq

variable {V : Type} {L : V → V → Colour} {a : Rel V}

def fromLabels (L : V → V → Colour) (a : Rel V) : Graph V :=
  ⟨fun i j => i = j ∨ L i j = .P, fun i j => i = j ∨ L i j = .D, a⟩

structure Rules (L : V → V → Colour) (a : Rel V) : Prop where
  symm : ∀ i j, L i j = L j i
  dTrans : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → L i j = .D → L j k = .D → L i k = .D
  noD4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    L i j = .D → L i k = .D → L i l = .D → L j k = .D → L j l = .D → L k l ≠ .D
  noPPU : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → L i j = .P → L j k = .P → L i k ≠ .U
  noPPD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → L i j = .P → L j k = .P → L i k ≠ .D
  arrows : Oriented (fromLabels L a).row a

theorem uLabel (L : V → V → Colour) (a : Rel V) (i j : V) :
    U (fromLabels L a) i j ↔ i ≠ j ∧ L i j = .U := by
  cases h : L i j <;> simp [U,fromLabels,h]

private theorem liftEqv (s : ∀ i j, L i j = L j i) (c : Colour)
    (t : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → L i j = c → L j k = c → L i k = c) :
    Equivalence (fun i j => i = j ∨ L i j = c) := by
  refine ⟨fun _ => .inl rfl, fun {i j} e => e.imp Eq.symm ((s j i).trans ·), ?_⟩
  intro i j k e f
  by_cases x : i = j
  · subst j; exact f
  by_cases y : j = k
  · subst k; exact e
  by_cases z : i = k
  · exact .inl z
  exact .inr (t i j k x y z (e.resolve_left x) (f.resolve_left y))

variable [Fintype V]

theorem rules_iff (s : ∀ i j, L i j = L j i) :
    Rules L a ↔ Legal (fromLabels L a) := by
  constructor
  · intro h
    have eqv : Equivalence (fromLabels L a).col := liftEqv h.symm .D h.dTrans
    refine ⟨liftEqv h.symm .P ?_,eqv,?_,?_,h.arrows⟩
    · intro i j k x y z b c
      have := h.noPPU i j k x y z b c
      have := h.noPPD i j k x y z b c
      cases hl : L i k <;> simp_all
    · intro i j r c
      change i = j ∨ L i j = .P at r
      change i = j ∨ L i j = .D at c
      grind
    · intro w
      by_contra! hcard
      obtain ⟨i,hi,j,hj,k,hk,l,hl,x,y,z,b,c,d⟩ := three_lt_card.mp hcard
      have pair {p q : V} (hp : p ∈ line (fromLabels L a).col w)
          (hq : q ∈ line (fromLabels L a).col w) (ne : p ≠ q) : L p q = .D :=
        (show p = q ∨ L p q = .D from eqv.trans (eqv.symm (mem_line.mp hp))
          (mem_line.mp hq)).resolve_left ne
      exact h.noD4 i j k l x y z b c d (pair hi hj x) (pair hi hk y)
        (pair hi hl z) (pair hj hk b) (pair hj hl c) (pair hk hl d)
  · intro h
    have pt {i j k : V} (z : i ≠ k) (b : L i j = .P) (c : L j k = .P) :
        L i k = .P :=
      (show i = k ∨ L i k = .P from h.rows.trans (.inr b) (.inr c)).resolve_left z
    refine ⟨s,?_,?_,?_,?_,h.arrows⟩
    · intro i j k _ _ z b c
      exact (show i = k ∨ L i k = .D from h.cols.trans (.inr b) (.inr c)).resolve_left z
    · intro i j k l x y z b c d ij ik il _ _ _
      exact (not_lt_of_ge (h.colCap i)) (three_lt_card.mpr
        ⟨i,mem_line.mpr (h.cols.refl i),j,mem_line.mpr (.inr ij),k,mem_line.mpr (.inr ik),
         l,mem_line.mpr (.inr il),x,y,z,b,c,d⟩)
    · intro i j k _ _ z b c
      simp [pt z b c]
    · intro i j k _ _ z b c
      simp [pt z b c]

def label (g : Graph V) (i j : V) : Colour :=
  if g.row i j then .P else if g.col i j then .D else .U

theorem roundTrip {g : Graph V} (h : Legal g) :
    Rules (label g) g.arrow ∧ fromLabels (label g) g.arrow = g := by
  have sym (i j : V) : label g i j = label g j i := by
    have r : g.row i j ↔ g.row j i := ⟨h.rows.symm,h.rows.symm⟩
    have c : g.col i j ↔ g.col j i := ⟨h.cols.symm,h.cols.symm⟩
    simp only [label,r,c]
  have er : (fun i j => i = j ∨ label g i j = .P) = g.row := by
    funext i j
    by_cases e : i = j
    · subst j; simp [h.rows.refl]
    by_cases a : g.row i j <;> by_cases b : g.col i j <;> simp [label,a,b,e]
  have ec : (fun i j => i = j ∨ label g i j = .D) = g.col := by
    funext i j
    by_cases e : i = j
    · subst j; simp [h.cols.refl]
    by_cases a : g.row i j
    · have b : ¬g.col i j := fun c => e (h.apart a c)
      simp [label,a,b,e]
    simp [label,a,e]
  have eq : fromLabels (label g) g.arrow = g := by
    unfold fromLabels
    rw [er,ec]
  rw [rules_iff sym,eq]
  exact ⟨h,rfl⟩

end Ninth
