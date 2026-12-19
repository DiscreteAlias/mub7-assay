module

public import LevelsMatrix

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Ninth.Levels

/-! The lower right two by two corner determines all nine cells.
Use natural subtraction only on certified margins. -/
def fit (n p t q v x y z w : ℕ) : Prop :=
  x+y ≤ 2*p ∧ z+w ≤ 3*t ∧ x+z ≤ 2*q ∧ y+w ≤ 3*v ∧
  2*p+3*t+2*q+3*v ≤ n+x+y+z+w

instance (n p t q v x y z w : ℕ) : Decidable (fit n p t q v x y z w) := by
  unfold fit
  infer_instance

def costH (n p t q v x y z w : ℕ) : ℕ :=
  4*(n+x+y+z+w-(2*p+3*t+2*q+3*v)) + 2*(2*q-(x+z)) + 2*(2*p-(x+y)) + x

def singlesN (n p t : ℕ) := n - (2*p+3*t)
def mw (n p t : ℕ) : ℤ := 4*(singlesN n p t : ℤ) + 2*(p:ℤ)
def sw (n p t : ℕ) : ℤ := 2*(singlesN n p t : ℤ) + 2*(p:ℤ)
def scoreN (n p t q v a : ℕ) := eval6 n (mw n p t + mw n q v) (sw n p t + sw n q v) a

variable {V : Type} [Fintype V] {g : Graph V} {n : ℕ}

theorem rowMargin (h : Legal g) (k : ℕ) :
    k * num g.row k = cells g.row g.col k 1 + cells g.row g.col k 2 +
      cells g.row g.col k 3 :=
  (npts h.rb k).symm.trans (parts h.cb _)

theorem colMargin (h : Legal g) (k : ℕ) :
    k * num g.col k = cells g.row g.col 1 k + cells g.row g.col 2 k +
      cells g.row g.col 3 k := by
  rw [← npts h.cb k, parts h.rb (atSize g.col k)]
  simp only [cells,inter_comm (atSize g.col k)]

theorem cornerFacts (h : Legal g) (hn : Fintype.card V = n) :
    let p := num g.row 2
    let t := num g.row 3
    let q := num g.col 2
    let v := num g.col 3
    let x := cells g.row g.col 2 2
    let y := cells g.row g.col 2 3
    let z := cells g.row g.col 3 2
    let w := cells g.row g.col 3 3
    let a := costH n p t q v x y z w
    fit n p t q v x y z w ∧ H g = a ∧ ordered g = scoreN n p t q v a := by
  dsimp only
  have r1 := rowMargin h 1
  have r2 := rowMargin h 2
  have r3 := rowMargin h 3
  have c1 := colMargin h 1
  have c2 := colMargin h 2
  have c3 := colMargin h 3
  have mr := margins h.rb
  have mc := margins h.cb
  have he : H g = (costH n (num g.row 2) (num g.row 3) (num g.col 2) (num g.col 3)
      (cells g.row g.col 2 2) (cells g.row g.col 2 3)
      (cells g.row g.col 3 2) (cells g.row g.col 3 3) : ℤ) := by
    have r : n + cells g.row g.col 2 2 + cells g.row g.col 2 3 +
        cells g.row g.col 3 2 + cells g.row g.col 3 3 -
        (2*num g.row 2+3*num g.row 3+2*num g.col 2+3*num g.col 3) =
        cells g.row g.col 1 1 := by omega
    have p : 2*num g.col 2 - (cells g.row g.col 2 2 + cells g.row g.col 3 2) =
        cells g.row g.col 1 2 := by omega
    have q : 2*num g.row 2 - (cells g.row g.col 2 2 + cells g.row g.col 2 3) =
        cells g.row g.col 2 1 := by omega
    rw [joint h,costH,r,p,q]
    norm_num
  refine ⟨by unfold fit; omega,he,?_⟩
  have a : singlesN n (num g.row 2) (num g.row 3) = num g.row 1 := by unfold singlesN; omega
  have b : singlesN n (num g.col 2) (num g.col 3) = num g.col 1 := by unfold singlesN; omega
  rw [exactScore h hn,scoreN,M,S,he]
  simp only [mw,sw,a,b,(sideStats h.rb).1,(sideStats h.rb).2,(sideStats h.cb).1,
    (sideStats h.cb).2]

end Ninth.Levels
