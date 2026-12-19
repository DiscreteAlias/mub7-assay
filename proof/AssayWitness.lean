import AssayOrientation

/- Finite independence witnesses for the paper's individual rules.
   We check orientations on the five single-deletion examples as well.
   All finite checks use kernel reduction. -/
namespace Assay.Tests
open MUB7 MUB7.Label

set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000

variable {n : ℕ}

def symm (lab : Fin n → Fin n → Label) : Prop :=
  ∀ a b, lab a b = lab b a

def noUUU (lab : Fin n → Fin n → Label) : Prop :=
  ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = U → lab b c = U → lab a c ≠ U

def D_trans (lab : Fin n → Fin n → Label) : Prop :=
  ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = D → lab b c = D → lab a c = D

def D_noK4 (lab : Fin n → Fin n → Label) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    lab a b = D → lab a c = D → lab a d = D → lab b c = D → lab b d = D → lab c d ≠ D

def noPPU (lab : Fin n → Fin n → Label) : Prop :=
  ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c ≠ U

def noPPD (lab : Fin n → Fin n → Label) : Prop :=
  ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c ≠ D

def noDPU (lab : Fin n → Fin n → Label) : Prop :=
  ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = D → lab b c = P → lab a c ≠ U

def orients (lab : Fin n → Fin n → Label) (o : Fin n → Fin n → Bool) : Prop :=
  (∀ a b, a ≠ b → lab a b = P → o a b = true ∨ o b a = true) ∧
  (∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c = P →
    o a b = true → o b c = true → o a c = true → False)

def cycle8 (x y : Fin 8) : ℕ := (y.val + 8 - x.val) % 8

def allU (_ _ : Fin 8) := U
def wagner (i j : Fin 8) : Label :=
  let d := cycle8 i j
  if d = 1 ∨ d = 4 ∨ d = 7 then U else D
def allD (_ _ : Fin 8) := D
def square (i j : Fin 8) : Label :=
  let d := cycle8 i j
  if d = 1 ∨ d = 2 ∨ d = 6 ∨ d = 7 then P else U
def threeParts (i j : Fin 8) : Label := if i.val / 3 = j.val / 3 then D else P
def idle (_ _ : Fin 8) := false
def around (i j : Fin 8) := decide (cycle8 i j = 1 ∨ cycle8 i j = 6)
def rotate (i j : Fin 8) := decide ((j.val / 3 + 3 - i.val / 3) % 3 = 1)
def twoRows (i j : Fin 8) : Label :=
  if i.val / 4 = j.val / 4 then P else if i.val % 4 = j.val % 4 then D else U
def six (i j : Fin 6) : Label := if i.val / 3 = j.val / 3 then P else U

theorem dropA :
    symm allU ∧ ¬ noUUU allU ∧ D_trans allU ∧ D_noK4 allU ∧
    noPPU allU ∧ noPPD allU ∧ noDPU allU ∧ orients allU idle ∧
    ¬ HasPK4 allU := by
  unfold symm noUUU D_trans D_noK4 noPPU noPPD noDPU orients HasPK4
  repeat' apply And.intro
  all_goals decide +kernel

theorem dropB :
    symm wagner ∧ noUUU wagner ∧ ¬ D_trans wagner ∧ D_noK4 wagner ∧
    noPPU wagner ∧ noPPD wagner ∧ noDPU wagner ∧ orients wagner idle ∧
    ¬ HasPK4 wagner := by
  unfold symm noUUU D_trans D_noK4 noPPU noPPD noDPU orients HasPK4
  repeat' apply And.intro
  all_goals decide +kernel

theorem dropC :
    symm allD ∧ noUUU allD ∧ D_trans allD ∧ ¬ D_noK4 allD ∧
    noPPU allD ∧ noPPD allD ∧ noDPU allD ∧ orients allD idle ∧
    ¬ HasPK4 allD := by
  unfold symm noUUU D_trans D_noK4 noPPU noPPD noDPU orients HasPK4
  repeat' apply And.intro
  all_goals decide +kernel

theorem dropD :
    symm square ∧ noUUU square ∧ D_trans square ∧ D_noK4 square ∧
    ¬ noPPU square ∧ noPPD square ∧ noDPU square ∧ orients square around ∧
    ¬ HasPK4 square := by
  unfold symm noUUU D_trans D_noK4 noPPU noPPD noDPU orients HasPK4
  repeat' apply And.intro
  all_goals decide +kernel

theorem dropE :
    symm threeParts ∧ noUUU threeParts ∧ D_trans threeParts ∧ D_noK4 threeParts ∧
    noPPU threeParts ∧ ¬ noPPD threeParts ∧ noDPU threeParts ∧ orients threeParts rotate ∧
    ¬ HasPK4 threeParts := by
  unfold symm noUUU D_trans D_noK4 noPPU noPPD noDPU orients HasPK4
  repeat' apply And.intro
  all_goals decide +kernel

theorem withDPU : Five twoRows ∧ ¬ noDPU twoRows := by
  constructor
  · constructor <;> decide +kernel
  · unfold noDPU
    decide +kernel

theorem sixEnough : Five six ∧ noDPU six ∧ ¬ HasPK4 six := by
  constructor
  · constructor <;> decide +kernel
  · unfold noDPU HasPK4
    decide +kernel

end Assay.Tests
