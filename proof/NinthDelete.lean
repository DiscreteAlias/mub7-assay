module

public import NinthGap

@[expose] public section

/-! The deletion map at a fixed label and its inverse. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] {G : Graph (Option V)}

theorem eraseLegal (h : Legal G) : Legal (Ninth.erase G) := by
  have eqv {r : Rel (Option V)} (e : Equivalence r) : Equivalence (trim r) :=
    ⟨fun i => e.refl (some i), fun {_ _} a => e.symm a, fun {_ _ _} a b => e.trans a b⟩
  refine ⟨eqv h.rows, eqv h.cols, fun {_ _} a b => Option.some.inj (h.apart a b), ?_,
    ⟨fun {_ _} a => h.arrows.along a, fun {_ _} a => h.arrows.strict a,
     fun {_ _} a b => h.arrows.total a (fun c => b (Option.some.inj c)),
     fun {_ _ _} a b => h.arrows.cyclic a b⟩⟩
  intro i
  have hc := h.colCap (some i)
  rw [count_some _ h.cols] at hc
  change (line (trim G.col) i).card ≤ 3
  omega

theorem split_trim {R : Rel (Option V)} (e : Equivalence R) (b : Bound (trim R))
    (f : ∀ i, (line R i).card = 3) (n : Fintype.card V = 8) :
    Split (trim R) ∧ short (trim R) = joins R := by
  have sz (i : V) := (count_some _ e i).symm.trans (f (some i))
  have sc : short (trim R) = joins R := by
    ext i
    rw [mem_short]
    have := sz i
    by_cases a : i ∈ joins R
    · rw [ite_eq_left a] at this
      exact ⟨fun _ => a, fun _ => by omega⟩
    · rw [ite_eq_right a] at this
      exact ⟨fun _ => by omega, fun hn => (a hn).elim⟩
  have jc : (joins R).card = 2 := by
    have := f none
    rw [count_none _ e] at this
    omega
  have eq : mass (trim R) = ((short (trim R)).card : ℤ) := by
    unfold mass short
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    have hc : (line (trim R) i).card = 2 ∨ (line (trim R) i).card = 3 := by
      have := sz i
      split at this <;> omega
    rcases hc with hc | hc <;> norm_num [defect, hc]
  exact ⟨b.split n (by rw [eq,sc,jc]; norm_num),sc⟩

theorem eraseOpt (h : Legal G) (n : Fintype.card V = 8) (opt : HasCount G 6) :
    Legal (Ninth.erase G) ∧ HasCount (Ninth.erase G) 4 := by
  have f := (rigidityNine h (by rw [Fintype.card_option,n])).mp opt
  have a := eraseLegal h
  obtain ⟨r,er⟩ := split_trim h.rows a.rb f.rows n
  obtain ⟨c,ec⟩ := split_trim h.cols a.cb f.cols n
  refine ⟨a, (rigidityEight a n).mpr ⟨r,c,?_⟩⟩
  change Disjoint (short (trim G.row)) (short (trim G.col))
  rw [er,ec]
  exact disjoint_left.mpr fun i hr hc =>
    (show (none : Option V) ≠ some i from by simp) (h.apart (mem_joins.mp hr) (mem_joins.mp hc))

/-- The distinguished label is fixed. No quotient by permutations or reversal. -/
theorem deletionBijection (V : Type) [Fintype V] (n : Fintype.card V = 8) :
    ∃ F : {H : Graph (Option V) // Legal H ∧ HasCount H 6} ≃
        {g : Graph V // Legal g ∧ HasCount g 4}, ∀ x, (F x).val = Ninth.erase x.val := by
  let f : {H : Graph (Option V) // Legal H ∧ HasCount H 6} →
      {g : Graph V // Legal g ∧ HasCount g 4} :=
    fun x => ⟨_, eraseOpt x.property.1 n x.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have e : Ninth.erase x.val = Ninth.erase y.val := congrArg Subtype.val he
      exact Subtype.ext ((uniqueCompletion (f x).property.1 n (f x).property.2).unique
        ⟨⟨x.property.1,rfl⟩,x.property.2⟩ ⟨⟨y.property.1,e.symm⟩,y.property.2⟩)
    · intro x
      obtain ⟨H,⟨⟨a,b⟩,c⟩,_⟩ := uniqueCompletion x.property.1 n x.property.2
      exact ⟨⟨H,a,c⟩,Subtype.ext b⟩
  exact ⟨Equiv.ofBijective f bij, fun _ => rfl⟩

end Ninth
