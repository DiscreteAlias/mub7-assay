module

public import LevelsAll
public import LevelsSmall

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Ninth.Levels

/-! Equality tests by the numbers of singleton and two-point lines
on each side, and the weighted overlap H. Every unlisted line is a triple. -/
variable {V : Type} [Fintype V] {g : Graph V} {n : ℕ}

/-- Numbers of singleton classes and pairs. -/
def typeOf (r : Rel V) (s p : ℕ) := num r 1 = s ∧ num r 2 = p
def same (g : Graph V) (s p : ℕ) := typeOf g.row s p ∧ typeOf g.col s p
def mixed (g : Graph V) (s p t q : ℕ) :=
  (typeOf g.row s p ∧ typeOf g.col t q) ∨ (typeOf g.col s p ∧ typeOf g.row t q)

def firstTest (g : Graph V) (n : ℕ) : Prop :=
  if n ≤ 8 then smallShape g n false else
  if n%3 = 0 then same g 0 0 ∧ H g = 0 else
  if n%3 = 1 then same g 1 0 ∧ H g = 0 else same g 0 1 ∧ H g = 0

def secondTest (g : Graph V) (n : ℕ) : Prop :=
  if n ≤ 8 then smallShape g n true else
  if n%3 = 0 then mixed g 1 1 0 0 ∧ H g = 0 else
  if n%3 = 1 then (if n = 10 then mixed g 1 0 0 2 ∧ H g = 0 else same g 1 0 ∧ H g = 4)
  else same g 0 1 ∧ H g = 1

private theorem statsIff (h : Legal g) (a b : ℕ) (z : ℤ) :
    Profile g (4*(a:ℤ)+2*b) (2*(a:ℤ)+2*b) z ↔
      (num g.row 1 + num g.col 1 = a ∧ num g.row 2 + num g.col 2 = b) ∧ H g = z := by
  simp only [Profile,M,S,(sideStats h.rb).1,(sideStats h.rb).2,
    (sideStats h.cb).1,(sideStats h.cb).2]
  constructor
  · rintro ⟨x,y,e⟩
    exact ⟨⟨by omega,by omega⟩,e⟩
  · rintro ⟨⟨x,y⟩,e⟩
    exact ⟨by omega,by omega,e⟩

private theorem balancedRow {a b c d u v : ℕ} (r : n = a + 2*b + 3*u)
    (s : n = c + 2*d + 3*v) (i j : ℕ) (code : i + 2*j = n%3)
    (small : i+j ≤ 1) :
    (a+c = 2*i ∧ b+d = 2*j) ↔ ((a=i ∧ b=j) ∧ (c=i ∧ d=j)) := by
  constructor
  · intro t
    have z : i = 0 ∨ i = 1 := by omega
    rcases z with h|h <;> omega
  · intro t
    omega

private theorem separate {a b c d u v : ℕ} (r : n = a + 2*b + 3*u)
    (s : n = c + 2*d + 3*v) (j : ℕ) (code : j = n%3) (small : j ≤ 1) :
    (a+c = 1 ∧ b+d = 1+j) ↔
    ((a=1 ∧ b=1-j) ∧ (c=0 ∧ d=2*j)) ∨ ((c=1 ∧ d=1-j) ∧ (a=0 ∧ b=2*j)) := by
  constructor
  · intro t
    have dj : j = 0 ∨ j = 1 := by omega
    by_cases y : a = 1
    · left
      rcases dj with h|h <;> omega
    · right
      rcases dj with h|h <;> omega
  · rintro (t|t) <;> omega

private theorem bothIff {X Y Z : Prop} (e : X ↔ Y) : X ∧ Z ↔ Y ∧ Z :=
  and_congr e Iff.rfl

theorem largeTests (h : Legal g) (hn : Fintype.card V = n) (large : 9 ≤ n) :
    (bestShape g n ↔ firstTest g n) ∧ (nextShape g n ↔ secondTest g n) := by
  have r := hn.symm.trans (margins h.rb)
  have s := hn.symm.trans (margins h.cb)
  unfold firstTest secondTest bestShape nextShape
  simp only [show ¬n ≤ 8 by omega,ite_false]
  by_cases a : n%3 = 0
  · simp only [a,ite_true]
    have x := (statsIff h 0 0 0).trans (bothIff (balancedRow r s 0 0 (by omega) (by decide)))
    have y := (statsIff h 1 1 0).trans (bothIff (separate r s 0 (by omega) (by decide)))
    exact ⟨x,y⟩
  simp only [a,ite_false]
  by_cases b : n%3 = 1
  · simp only [b,ite_true]
    have k := balancedRow r s 1 0 (by omega) (by decide)
    refine ⟨(statsIff h 2 0 0).trans (bothIff k),?_⟩
    split
    · exact (statsIff h 1 2 0).trans (bothIff (separate r s 1 (by omega) (by decide)))
    · exact (statsIff h 2 0 4).trans (bothIff k)
  simp only [b,ite_false]
  have k := balancedRow r s 0 1 (by omega) (by decide)
  exact ⟨(statsIff h 0 2 0).trans (bothIff k),
    (statsIff h 0 2 1).trans (bothIff k)⟩

theorem profiles (h : Legal g) (hn : Fintype.card V = n) :
    (ordered g = first6 n ↔ firstTest g n) ∧
    (3 ≤ n ∧ ordered g = second6 n ↔ secondTest g n) := by
  by_cases a : n ≤ 8
  · simpa only [firstTest,secondTest,a,ite_true] using smallClass h hn a
  have hi : 9 ≤ n := by omega
  obtain ⟨r,c⟩ := largeTests h hn hi
  obtain ⟨u,v⟩ := classification h hn hi
  simpa only [show 3 ≤ n by omega,true_and] using And.intro (u.trans r) (v.trans c)

theorem classifyAll (h : Legal g) (hn : Fintype.card V = n) (u : ℕ) (s : HasCount g u) :
    (u = least n ↔ firstTest g n) ∧ (second n = some u ↔ secondTest g n) := by
  obtain ⟨a,b⟩ := profiles h hn
  have f := firstExact n
  rw [← a,← b]
  unfold HasCount at s
  unfold second6 second
  by_cases t : n < 3
  · rw [ite_eq_left t]
    exact ⟨by omega, iff_of_false (by simp) (fun e => by omega)⟩
  · have := positive (n := n) (by omega)
    rw [ite_eq_right t,Option.some.injEq]
    omega

end Ninth.Levels
