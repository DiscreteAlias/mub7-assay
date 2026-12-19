module

public import NinthClassification

@[expose] public section

/-! The complete extension spectrum. Scores are reported as unordered
triangle counts via HasCount. Ordered lower bounds carry the factor six. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] {g : Graph V}

/-- true joins the short line, false starts a new singleton. -/
def cost : Bool → Bool → ℕ
  | true, true => 6
  | true, false => 10
  | false, true => 10
  | false, false => 18

private def miss (b : Bool) : ℤ := if b then 0 else 1

private theorem before {r : Rel V} (q : Split r) (p : Bool) (i : V) :
    (line (extendLine r (pick r p)) (some i)).card =
      if p then 3 else (line r i).card := by
  rw [count_some _ (lift_equiv q p),joined]
  change (line r i).card + _ = _
  cases p
  · simp [pick]
  · by_cases hi : i ∈ short r
    · simp [pick, hi, mem_short.mp hi]
    · simp [pick, hi, q.full hi]

private theorem after {r : Rel V} (q : Split r) (p : Bool) :
    (line (extendLine r (pick r p)) none).card = if p then 3 else 1 := by
  rw [count_none _ (lift_equiv q p),joined]
  cases p <;> simp [pick,q.pair]

private theorem old_point (q : Punctured g) (p d : Bool) (i : V) :
    contribution 9 (line (attach g p d).row (some i)).card
      (line (attach g p d).col (some i)).card =
    4 + (5 * miss p) * defect g.row i + (5 * miss d) * defect g.col i := by
  simp only [attach, before q.rows, before q.cols, defect]
  by_cases hi : i ∈ short g.row
  · have hc := q.cols.full (disjoint_left.mp q.hole hi)
    cases p <;> cases d <;> norm_num [miss, contribution, mem_short.mp hi, hc]
  · by_cases hj : i ∈ short g.col
    · cases p <;> cases d <;> norm_num [miss, contribution, q.rows.full hi, mem_short.mp hj]
    · cases p <;> cases d <;> norm_num [miss, contribution, q.rows.full hi, q.cols.full hj]

theorem extensionScore (h : Legal g) (q : Punctured g) (n : Fintype.card V = 8)
    (p d : Bool) : HasCount (attach g p d) (cost p d) := by
  have ext := (attachLegal h q p d).1
  unfold HasCount
  rw [score_identity ext, Fintype.card_option, n, Fintype.sum_option]
  have hn : ((8+1 : ℕ) : ℤ) = 9 := by norm_num
  simp only [hn, old_point q, sum_add_distrib, ← mul_sum, q.rows.sumDef,
    q.cols.sumDef, sum_const, nsmul_eq_mul, card_univ, n]
  simp only [attach, after q.rows, after q.cols]
  cases p <;> cases d <;> norm_num [contribution, cost, miss]

theorem uniqueCompletion (h : Legal g) (n : Fintype.card V = 8) (opt : HasCount g 4) :
    ∃! G, Extension g G ∧ HasCount G 6 := by
  have q := (rigidityEight h n).mp opt
  refine ⟨attach g true true, ⟨attachLegal h q true true, extensionScore h q n true true⟩, ?_⟩
  rintro G ⟨e,ho⟩
  obtain ⟨⟨p,d⟩,he,_⟩ := classify q e
  change G = attach g p d at he
  subst G
  have hs := extensionScore h q n p d
  cases p <;> cases d <;> norm_num [HasCount, cost] at hs ho <;> first | rfl | omega

theorem sharpGap (h : Legal g) (n : Fintype.card V = 8) (opt : HasCount g 4) :
    (∀ G, Extension g G → G ≠ attach g true true → 6 * 10 ≤ ordered G) ∧
    (∃ G, Extension g G ∧ G ≠ attach g true true ∧ HasCount G 10) := by
  have q := (rigidityEight h n).mp opt
  constructor
  · intro G e ne
    obtain ⟨⟨p,d⟩,he,_⟩ := classify q e
    change G = attach g p d at he
    subst G
    have hs := extensionScore h q n p d
    cases p <;> cases d <;> norm_num [HasCount, cost] at hs <;>
      first | exact (ne rfl).elim | omega
  · refine ⟨attach g true false, attachLegal h q true false, ?_,
        extensionScore h q n true false⟩
    intro eq
    have := attach_injective q (a₁ := (true,false)) (a₂ := (true,true)) eq
    contradiction

/-- A two-bit parameterization of the entire fibre, preserving the score. -/
theorem spectrum (h : Legal g) (n : Fintype.card V = 8) (opt : HasCount g 4) :
    ∃ F : (Bool × Bool) ≃ {G // Extension g G},
      ∀ b, HasCount (F b).val (cost b.1 b.2) := by
  have q := (rigidityEight h n).mp opt
  exact ⟨fourExtensions q h, fun b => extensionScore h q n b.1 b.2⟩

end Ninth
