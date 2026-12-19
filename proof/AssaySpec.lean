import MUB7Graph

/- The five clauses and symmetry are transcribed from MUB7Graph.lean,
   commit 927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0. See the upstream MIT license.
   Rule (f) is omitted. There is no orientation or realizability premise. -/
namespace Assay
open MUB7 MUB7.Label Finset
variable {V : Type*}

structure Five (lab : V → V → Label) : Prop where
  symm : ∀ a b, lab a b = lab b a
  noUUU : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = U → lab b c = U → lab a c ≠ U
  D_trans : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = D → lab b c = D → lab a c = D
  D_noK4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    lab a b = D → lab a c = D → lab a d = D → lab b c = D → lab b d = D → lab c d ≠ D
  noPPU : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c ≠ U
  noPPD : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c ≠ D

def MonoOn (lab : V → V → Label) (c : Label) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → lab i j = c

variable [Fintype V]

noncomputable def pFours (lab : V → V → Label) : Finset (Finset V) := by
  classical
  exact ((univ : Finset V).powersetCard 4).filter (MonoOn lab P)

def bound (n : ℕ) : ℕ :=
  (n / 2).choose 4 + (n - n / 2).choose 4

def Reduced : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (f : W → W → Label),
    Five f → 7 ≤ Fintype.card W → HasPK4 f

def Minimum : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (f : W → W → Label),
    Five f → bound (Fintype.card W) ≤ (pFours f).card

def Attained : Prop :=
  ∀ n : ℕ, ∃ f : Fin n → Fin n → Label, Five f ∧ (pFours f).card = bound n

def Eight : Prop :=
  ∀ f : Fin 8 → Fin 8 → Label, Five f → 2 ≤ (pFours f).card

end Assay
