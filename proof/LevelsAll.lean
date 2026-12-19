module

public import LevelsBounds
public import LevelsSeeds

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Ninth.Levels

/-! The first two distinct levels, including existence at all orders.
The 10-point second level is exceptional. The other 10-point seed
is used in the induction at orders 19, 28, ... . -/
variable {n : ℕ}

def Family (n : ℕ) : Prop :=
  if n % 3 = 0 then Witness n 0 0 0 ∧ Witness n 6 4 0
  else if n % 3 = 1 then Witness n 8 4 0 ∧ Witness n 8 4 4
  else Witness n 4 4 0 ∧ Witness n 4 4 1

theorem expand {m s a : ℤ} (w : Witness n m s a) : Witness (n+9) m s a := by
  simpa only [add_zero] using w.plus seed9A

theorem liftFamily (p : Family n) : Family (n+9) := by
  have e : (n+9)%3 = n%3 := by omega
  unfold Family at *
  rw [e]
  split_ifs at p ⊢ <;> exact ⟨expand p.1,expand p.2⟩

theorem families (h : 9 ≤ n) : Family n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  by_cases big : 18 ≤ n
  · have l := liftFamily (ih (n-9) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 9 ≤ n)] at l
  have rng : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases rng with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨seed9A,seed9B⟩
  · exact ⟨seed10A,seed10B⟩
  · exact ⟨seed11A,seed11B⟩
  · exact ⟨seed12A,seed12B⟩
  · exact ⟨seed13A,seed13B⟩
  · exact ⟨seed14A,seed14B⟩
  · exact ⟨seed15A,seed15B⟩
  · exact ⟨seed16A,seed16B⟩
  · exact ⟨seed17A,seed17B⟩

def Available (n : ℕ) (q : ℤ) : Prop :=
  ∃ m s a, Witness n m s a ∧ eval6 n m s a = q

theorem bothLevels (n : ℕ) : Available n (first6 n) ∧ Available n (second6 n) := by
  by_cases hi : 9 ≤ n
  · have w := families hi
    unfold Family at w
    unfold second6 first6 step
    simp only [show ¬n ≤ 6 by omega,show n ≠ 7 by omega,show ¬ n < 3 by omega,
      show n ≠ 8 by omega,show ¬ n < 9 by omega,false_or,ite_false]
    by_cases ten : n = 10
    · rw [ten]
      exact ⟨⟨_,_,_,seed10A,by decide⟩,⟨_,_,_,seed10C,by decide⟩⟩
    simp only [ten,ite_false]
    split_ifs at w ⊢ <;>
      exact ⟨⟨_,_,_,w.1,by simp [eval6]⟩,⟨_,_,_,w.2,by unfold eval6; ring⟩⟩
  have rng : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases rng with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨_,_,_,seed0A,by decide⟩,⟨_,_,_,seed0A,by decide⟩⟩
  · exact ⟨⟨_,_,_,seed1A,by decide⟩,⟨_,_,_,seed1A,by decide⟩⟩
  · exact ⟨⟨_,_,_,seed2A,by decide⟩,⟨_,_,_,seed2A,by decide⟩⟩
  · exact ⟨⟨_,_,_,seed3A,by decide⟩,⟨_,_,_,seed3B,by decide⟩⟩
  · exact ⟨⟨_,_,_,seed4A,by decide⟩,⟨_,_,_,seed4B,by decide⟩⟩
  · exact ⟨⟨_,_,_,seed5A,by decide⟩,⟨_,_,_,seed5B,by decide⟩⟩
  · exact ⟨⟨_,_,_,seed6A,by decide⟩,⟨_,_,_,seed6B,by decide⟩⟩
  · exact ⟨⟨_,_,_,seed7A,by decide⟩,⟨_,_,_,seed7B,by decide⟩⟩
  · exact ⟨⟨_,_,_,seed8A,by decide⟩,⟨_,_,_,seed8B,by decide⟩⟩

def least (n : ℕ) : ℕ := (first6 n).toNat / 6
def second (n : ℕ) : Option ℕ :=
  if n < 3 then none else some (least n + (step n).toNat)

variable {V : Type} [Fintype V]

def Achieves (V : Type) [Fintype V] (u : ℕ) : Prop := ∃ g : Graph V, Legal g ∧ HasCount g u

theorem firstExact (n : ℕ) : first6 n = 6 * (least n : ℤ) := by
  obtain ⟨_,_,_,w,v⟩ := (bothLevels n).1
  obtain ⟨g,h,e⟩ := w.at (Fintype.card_fin n)
  obtain ⟨k,hk⟩ := integral h
  unfold HasCount at hk
  unfold least
  omega

theorem minimum (hn : Fintype.card V = n) :
    Achieves V (least n) ∧ ∀ u, Achieves V u → least n ≤ u := by
  obtain ⟨_,_,_,w,v⟩ := (bothLevels n).1
  obtain ⟨g,h,e⟩ := w.at hn
  refine ⟨⟨g,h,e.trans (v.trans (firstExact n))⟩,?_⟩
  rintro u ⟨f,b,hf⟩
  have := dichotomy b hn
  have := firstExact n
  have : 0 ≤ step n := by unfold step; split_ifs <;> omega
  unfold HasCount at hf
  unfold second6 at *
  omega

/-- A missing second value means no larger score exists. A present value
is attained, strictly exceeds the minimum and bounds every larger score. -/
theorem secondMinimum (hn : Fintype.card V = n) :
    match second n with
    | none => ∀ u, Achieves V u → u = least n
    | some v => Achieves V v ∧ least n < v ∧
        ∀ u, Achieves V u → least n < u → v ≤ u := by
  unfold second
  have base := firstExact n
  by_cases small : n < 3
  · rw [ite_eq_left small]
    rintro u ⟨g,h,hg⟩
    have := tiny h (by omega)
    have ez : first6 n = 0 := by simp [first6,show n ≤ 6 by omega]
    unfold HasCount at hg
    omega
  · rw [ite_eq_right small]
    have st := positive (n := n) (by omega)
    obtain ⟨_,_,_,w,v⟩ := (bothLevels n).2
    obtain ⟨g,h,e⟩ := w.at hn
    refine ⟨⟨g,h,?_⟩,by omega,?_⟩
    · unfold HasCount
      rw [e,v,second6]
      omega
    · rintro u ⟨f,b,hf⟩ hu
      have t := dichotomy b hn
      unfold HasCount at hf
      unfold second6 at t
      omega

theorem allOrders (n : ℕ) :
    (Achieves (Fin n) (least n) ∧ ∀ u, Achieves (Fin n) u → least n ≤ u) ∧
    (match second n with
    | none => ∀ u, Achieves (Fin n) u → u = least n
    | some v => Achieves (Fin n) v ∧ least n < v ∧
        ∀ u, Achieves (Fin n) u → least n < u → v ≤ u) :=
  ⟨minimum (Fintype.card_fin n),secondMinimum (Fintype.card_fin n)⟩

end Ninth.Levels
