module

public import NinthDelete

@[expose] public section

/-! A concrete labelled witness. Only tiny closed arithmetic checks use decide. -/
open Finset
namespace Ninth
namespace Example
abbrev Point := Option (Fin 8)
def num : Point → ℕ
  | none => 8
  | some i => i.val

def row (i j : Point) := num i / 3 = num j / 3
def col (i j : Point) := num i % 3 = num j % 3
def arrow (i j : Point) := row i j ∧ (num i + 1) % 3 = num j % 3
def grid : Graph Point := ⟨row,col,arrow⟩

private theorem three (r : Rel Point) [DecidableRel r]
    (h : ∀ i, (univ.filter (r i)).card = 3) (i : Point) :
    (line r i).card = 3 := by
  have he : line r i = univ.filter (r i) := by ext; simp
  rw [he, h]

private theorem full : Full grid := by
  constructor
  · change ∀ i, (line (fun i j : Point => num i / 3 = num j / 3) i).card = 3
    apply three
    decide +kernel
  · change ∀ i, (line (fun i j : Point => num i % 3 = num j % 3) i).card = 3
    apply three
    decide +kernel

private theorem legal : Legal grid := by
  have inj : Function.Injective num := by
    intro x y h
    cases x <;> cases y <;> simp [num] at * <;> omega
  refine ⟨⟨fun _ => rfl, fun {_ _} a => Eq.symm a, fun {_ _ _} a b => Eq.trans a b⟩,
    ⟨fun _ => rfl, fun {_ _} a => Eq.symm a, fun {_ _ _} a b => Eq.trans a b⟩, ?_,
    fun i => (full.cols i).le, ⟨fun {_ _} a => a.1, ?_, ?_, ?_⟩⟩
  · intro i j hr hc
    apply inj
    simp only [grid,row,col] at hr hc
    omega
  · intro i j ha hb
    simp only [grid,arrow] at ha hb
    omega
  · intro i j h ne
    have hn : num i ≠ num j := fun a => ne (inj a)
    simp only [grid,arrow,row] at h ⊢
    omega
  · intro i j k a b c
    simp only [grid,arrow] at a b c
    omega

end Example

theorem realized : ∃ g : Graph (Fin 8), Legal g ∧ HasCount g 4 ∧
    ∃ G, Extension g G ∧ HasCount G 6 := by
  have h := Example.legal
  have t := (rigidityNine h (by simp [Example.Point])).mpr Example.full
  have v := eraseOpt h (by simp) t
  exact ⟨_,v.1,v.2,Example.grid,⟨h,rfl⟩,t⟩

end Ninth
