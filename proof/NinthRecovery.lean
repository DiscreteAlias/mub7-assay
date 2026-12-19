module

public import NinthSecond

@[expose] public section

/-! Reindex the distinguished label to prove unique recovery on any nine-set. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V W : Type} [Fintype V] [Fintype W] {g : Graph V}

def pull (e : W ≃ V) (g : Graph V) : Graph W :=
  ⟨fun i j => g.row (e i) (e j), fun i j => g.col (e i) (e j),
   fun i j => g.arrow (e i) (e j)⟩

private theorem card_pull (e : W ≃ V) (r : Rel V) (w : W) :
    (line (fun i j => r (e i) (e j)) w).card = (line r (e w)).card := by
  have im : (line (fun i j => r (e i) (e j)) w).image e = line r (e w) := by
    ext j
    obtain ⟨k,rfl⟩ := e.surjective j
    simp [mem_image, e.injective.eq_iff]
  rw [← im,card_image_of_injective _ e.injective]

theorem pullLegal (h : Legal g) (e : W ≃ V) : Legal (pull e g) := by
  have eqv {r : Rel V} (a : Equivalence r) : Equivalence (fun i j => r (e i) (e j)) :=
    ⟨fun i => a.refl _,fun {_ _} b => a.symm b,fun {_ _ _} b c => a.trans b c⟩
  exact ⟨eqv h.rows, eqv h.cols, fun {_ _} a b => e.injective (h.apart a b),
    fun i => (card_pull e g.col i).le.trans (h.colCap _),
    ⟨fun {_ _} a => h.arrows.along a, fun {_ _} a => h.arrows.strict a,
     fun {_ _} a b => h.arrows.total a (e.injective.ne b),
     fun {_ _ _} a b => h.arrows.cyclic a b⟩⟩

theorem pullCount (h : Legal g) (e : W ≃ V) : ordered (pull e g) = ordered g := by
  rw [score_identity (pullLegal h e),score_identity h,Fintype.card_congr e]
  simp only [pull,card_pull]
  exact e.sum_comp (fun i => contribution _ (line g.row i).card (line g.col i).card)

def delete (g : Graph V) (x : V) : Graph {y // y ≠ x} :=
  Ninth.erase (pull (Equiv.optionSubtypeNe x) g)

theorem recoverAt (h : Legal g) (n : Fintype.card V = 9) (p : HasCount g 10) (x : V) :
    HasCount (delete g x) 4 ↔ x ∈ singles g.row ∨ x ∈ singles g.col := by
  let e := Equiv.optionSubtypeNe x
  have m : Fintype.card {y // y ≠ x} = 8 := by
    have := Fintype.card_congr e
    rw [Fintype.card_option,n] at this
    omega
  have t : HasCount (pull e g) 10 := (pullCount h e).trans p
  have v := eraseTen (pullLegal h e) m t
  simpa only [delete,singles,mem_filter,mem_univ,true_and,pull,card_pull,
    show e none = x from Equiv.optionSubtypeNe_none x] using v

/-- A score-ten graph has exactly one deletion giving an eight-point optimum. -/
theorem uniqueRecovery (h : Legal g) (n : Fintype.card V = 9) (p : HasCount g 10) :
    ∃! x, HasCount (delete g x) 4 := by
  have emp {r : Rel V} (a : Triples r) : singles r = ∅ := by
    ext y
    simp [singles,a y]
  have one : (singles g.row ∪ singles g.col).card = 1 := by
    rcases (runnerUp h n).mp p with ⟨r,c⟩|⟨r,c⟩
    · rw [emp c, union_empty, r.2.1]
    · rw [emp r, empty_union, c.2.1]
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have ex (y : V) : HasCount (delete g y) 4 ↔ y = x := by
    rw [recoverAt h n p, ← mem_union, hx, mem_singleton]
  exact ⟨x,(ex x).mpr rfl,fun y hy => (ex y).mp hy⟩

end Ninth
