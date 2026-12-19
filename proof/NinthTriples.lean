module

public import NinthBase

@[expose] public section

/-! The ordered formulation is equivalent to counting increasing triples. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] [LinearOrder V] {g : Graph V}

def triangles (g : Graph V) : Finset (V × V × V) :=
  univ.filter fun (i,j,k) => i < j ∧ j < k ∧ U g i j ∧ U g j k ∧ U g k i

private def mark (g : Graph V) (i j k : V) : ℤ :=
  bit (i < j ∧ j < k ∧ U g i j ∧ U g j k ∧ U g k i)

private theorem permute (h : Legal g) (x y z : V) :
    bit (U g x y) * bit (U g y z) * bit (U g z x) =
    mark g x y z + mark g y z x + mark g z x y +
    mark g y x z + mark g x z y + mark g z y x := by
  have sym (a b : V) : U g a b ↔ U g b a :=
    ⟨fun ⟨r,c⟩ => ⟨fun a => r (h.rows.symm a), fun a => c (h.cols.symm a)⟩,
     fun ⟨r,c⟩ => ⟨fun a => r (h.rows.symm a), fun a => c (h.cols.symm a)⟩⟩
  have ne {a b : V} (u : U g a b) : a ≠ b := by
    rintro rfl
    exact u.1 (h.rows.refl _)
  unfold mark
  simp only [sym y x, sym x z, sym z y]
  by_cases a : U g x y
  · by_cases b : U g y z
    · by_cases c : U g z x
      · have := ne a
        have := ne b
        have := ne c
        simp only [bit, a, b, c, and_true, ite_true, one_mul]
        grind
      · simp [bit,c]
    · simp [bit,b]
  · simp [bit,a]

omit [LinearOrder V] in
private theorem cycleSum (f : V → V → V → ℤ) :
    (∑ x, ∑ y, ∑ z, f y z x) = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem unordered (h : Legal g) : HasCount g (triangles g).card := by
  let t := mark g
  have a : ((triangles g).card : ℤ) = ∑ x, ∑ y, ∑ z, t x y z := by
    unfold triangles
    rw [← sum_boole, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp [t,mark,bit]
  have b : (∑ x, ∑ y, ∑ z, t y x z) = ∑ x, ∑ y, ∑ z, t x y z := sum_comm
  unfold HasCount ordered
  rw [a]
  simp only [permute h, sum_add_distrib]
  rw [cycleSum (fun i j k => t j k i), cycleSum t,
    cycleSum (fun i j k => t k j i), cycleSum (fun i j k => t j i k), b]
  dsimp only [t]
  ring

end Ninth
