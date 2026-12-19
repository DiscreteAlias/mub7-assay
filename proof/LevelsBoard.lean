module

public import LevelsUnion

@[expose] public section

open Finset
namespace Ninth.Levels

/-! An executable certificate. The row cycle uses the index modulo three.
All arithmetic in the certificates is reduced by the kernel. -/
variable {n : ℕ}

abbrev Cells := List (ℕ × ℕ)
def row (l : Cells) (i : Fin n) := (l[i.val]?.getD (0,0)).1
def col (l : Cells) (i : Fin n) := (l[i.val]?.getD (0,0)).2

def board (n : ℕ) (l : Cells) : Graph (Fin n) :=
  ⟨fun i j => row l i = row l j, fun i j => col l i = col l j,
   fun i j => row l i = row l j ∧ (i.val+1)%3 = j.val%3⟩

def deg (r : Fin n → ℕ) (i : Fin n) : ℕ := (univ.filter fun j => r i = r j).card
def loss (r : Fin n → ℕ) (i : Fin n) : ℤ := 3 - (deg r i : ℤ)

/-- Equal coordinates never coincide on two points. The slot condition
certifies the orientation, and in particular bounds each row. -/
def valid (n : ℕ) (l : Cells) : Prop :=
  l.length = n ∧
  (∀ i j : Fin n, row l i = row l j → (col l i = col l j ∨ i.val%3 = j.val%3) → i = j) ∧
  (∀ i : Fin n, deg (col l) i ≤ 3)

def checkBoard (n : ℕ) (l : Cells) (m s a : ℤ) : Prop :=
  valid n l ∧
  (∑ i : Fin n, loss (row l) i ^ 2) + (∑ i : Fin n, loss (col l) i ^ 2) = m ∧
  (∑ i : Fin n, loss (row l) i) + (∑ i : Fin n, loss (col l) i) = s ∧
  (∑ i : Fin n, loss (row l) i * loss (col l) i) = a

instance (n : ℕ) (l : Cells) (m s a : ℤ) : Decidable (checkBoard n l m s a) := by
  unfold checkBoard valid
  infer_instance

private theorem degree (r : Fin n → ℕ) (i : Fin n) :
    (line (fun x y => r x = r y) i).card = deg r i := by
  unfold deg
  congr 1
  ext j
  simp

theorem boardLegal {l : Cells} (v : valid n l) : Legal (board n l) := by
  obtain ⟨_,inj,cap⟩ := v
  refine ⟨⟨fun _ => rfl,fun {_ _} a => Eq.symm a,fun {_ _ _} a b => Eq.trans a b⟩,
    ⟨fun _ => rfl,fun {_ _} a => Eq.symm a,fun {_ _ _} a b => Eq.trans a b⟩,
    fun {i j} r c => inj i j r (.inl c),fun i => (degree (col l) i).le.trans (cap i),
    ⟨fun {_ _} a => a.1, ?_, ?_, ?_⟩⟩
  · intro i j a b
    simp only [board] at a b
    omega
  · intro i j r ne
    have nn : i.val%3 ≠ j.val%3 := fun a => ne (inj i j r (.inr a))
    simp only [board] at r ⊢
    omega
  · intro i j k a b c
    simp only [board] at a b c
    omega

theorem realize (l : Cells) {m s a : ℤ} (c : checkBoard n l m s a) : Witness n m s a := by
  refine .ofGraph (board n l) (Fintype.card_fin n) (boardLegal c.1) ?_
  simpa only [Profile,M,S,H,mass,weight,overlapCost,defect,board,degree,loss] using c.2

end Ninth.Levels
