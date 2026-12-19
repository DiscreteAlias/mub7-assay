import AssaySpec

/- A direct proof of the matching-number-two case needed here.
   A P or D class is a star in the incidence graph. Its complement is
   covered by one star once the original star has at least three edges. -/
namespace Assay
open MUB7 MUB7.Label Finset

variable {V : Type*} {lab : V → V → Label}
namespace Five
variable (h : Five lab)
include h

lemma tr {i j k : V} {c : Label} (hc : c ≠ U) (a : i ≠ j) (b : j ≠ k) (d : i ≠ k)
    (x : lab i j = c) (y : lab j k = c) : lab i k = c := by
  cases c with
  | U => exact (hc rfl).elim
  | D => exact h.D_trans _ _ _ a b d x y
  | P =>
    have u := h.noPPU _ _ _ a b d x y
    have w := h.noPPD _ _ _ a b d x y
    cases e : lab i k with
    | P => rfl
    | D => exact (w e).elim
    | U => exact (u e).elim

lemma noU_mono (s : Finset V) (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → lab i j ≠ U) :
    MonoOn lab P s ∨ MonoOn lab D s := by
  by_cases existsP : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ lab a b = P
  · left
    obtain ⟨a, ha, b, hb, ab, e⟩ := existsP
    have star : ∀ x ∈ s, a ≠ x → lab a x = P := by
      intro x hx ax
      by_cases bx : b = x
      · exact bx ▸ e
      cases tx : lab a x with
      | P => rfl
      | U => exact (hn _ ha _ hx ax tx).elim
      | D =>
        cases ty : lab b x with
        | U => exact (hn _ hb _ hx bx ty).elim
        | P => exact (h.noPPD _ _ _ ab bx ax e ty tx).elim
        | D =>
          have z := h.D_trans a x b ax (Ne.symm bx) ab tx ((h.symm x b).trans ty)
          exact (by rw [e] at z; contradiction)
    intro i hi j hj ij
    by_cases ai : a = i
    · subst i; exact star _ hj ij
    by_cases aj : a = j
    · subst j; exact (h.symm _ _).trans (star _ hi ij.symm)
    exact h.tr (by decide : P ≠ U) (Ne.symm ai) aj ij
      ((h.symm _ _).trans (star _ hi ai)) (star _ hj aj)
  · right
    intro i hi j hj ij
    cases e : lab i j with
    | P => exact (existsP ⟨i,hi,j,hj,ij,e⟩).elim
    | U => exact (hn _ hi _ hj ij e).elim
    | D => rfl

variable [Fintype V] [DecidableEq V]
omit h in
def block (lab : V → V → Label) (c : Label) (a : V) : Finset V :=
  univ.filter fun i => i = a ∨ lab a i = c

omit h in
lemma memBlock {c : Label} {a i : V} :
    i ∈ block lab c a ↔ i = a ∨ lab a i = c := by simp [block]

lemma blockMono {c : Label} (hc : c ≠ U) (a : V) :
    MonoOn lab c (block lab c a) := by
  intro i hi j hj ij
  rw [memBlock] at hi hj
  by_cases ai : a = i
  · subst i; exact hj.resolve_left ij.symm
  by_cases aj : a = j
  · subst j; exact (h.symm _ _).trans (hi.resolve_left ij)
  exact h.tr hc (Ne.symm ai) aj ij ((h.symm _ _).trans (hi.resolve_left (Ne.symm ai)))
    (hj.resolve_left (Ne.symm aj))

lemma large (hv : 7 ≤ Fintype.card V) :
    ∃ c : Label, c ≠ U ∧ ∃ a : V, 3 ≤ (block lab c a).card := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hp : 3 ≤ (block lab P v).card
  · exact ⟨P,by decide,v,hp⟩
  by_cases hd : 3 ≤ (block lab D v).card
  · exact ⟨D,by decide,v,hd⟩
  let t := (block lab P v ∪ block lab D v)ᶜ
  have hsize : 3 ≤ t.card := by
    have := card_union_le (block lab P v) (block lab D v)
    unfold t; rw [card_compl]; omega
  have aux (x : V) (hx : x ∈ t) : x ≠ v ∧ lab v x = U := by
    simp only [t, mem_compl, mem_union, memBlock] at hx
    refine ⟨fun he => hx (.inl (.inl he)), ?_⟩
    cases e : lab v x with
    | P => exact (hx (.inl (.inr e))).elim
    | D => exact (hx (.inr (.inr e))).elim
    | U => rfl
  have hu : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → lab i j ≠ U := by
    intro i hi j hj ij
    exact h.noUUU _ _ _ (aux _ hi).1 (aux _ hj).1.symm ij
      ((h.symm _ _).trans (aux _ hi).2) (aux _ hj).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < t.card by omega)
  have extend (c : Label) (m : MonoOn lab c t) : 3 ≤ (block lab c a).card := by
    apply le_trans hsize
    apply card_le_card
    intro j hj
    exact memBlock.mpr (or_iff_not_imp_left.mpr fun ja => m a ha j hj (Ne.symm ja))
  rcases h.noU_mono t hu with hp'|hd'
  · exact ⟨P,by decide,a,extend P hp'⟩
  · exact ⟨D,by decide,a,extend D hd'⟩

omit h in
private lemma onlyOther {a b c : Label} (a₁ : a ≠ U) (b₁ : b ≠ U)
    (a₂ : a ≠ c) (b₂ : b ≠ c) (c₁ : c ≠ U) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma contact {c : Label} (hc : c ≠ U) {v x : V} (hx : x ∉ block lab c v) :
    ((block lab c v).filter (fun i => lab x i ≠ U)).card ≤ 1 := by
  have diff (i : V) (hi : i ∈ block lab c v) : i ≠ x ∧ lab x i ≠ c := by
    have ix : i ≠ x := fun e => hx (e ▸ hi)
    refine ⟨ix,fun e => hx (memBlock.mpr (.inr ?_))⟩
    have vx : v ≠ x := fun e => hx (memBlock.mpr (.inl e.symm))
    have y := (h.symm i x).trans e
    by_cases vi : v = i
    · exact vi.symm ▸ y
    exact h.tr hc vi ix vx ((memBlock.mp hi).resolve_left (Ne.symm vi)) y
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,ix⟩ := mem_filter.mp hi
  obtain ⟨hj,jx⟩ := mem_filter.mp hj
  obtain ⟨a,b⟩ := diff _ hi
  obtain ⟨d,e⟩ := diff _ hj
  by_contra ij
  have z := h.tr ix a d.symm ij (h.symm i x) (onlyOther jx ix e b hc)
  exact b (z.symm.trans (h.blockMono hc v i hi j hj ij))

theorem cover (hv : 7 ≤ Fintype.card V) :
    ∃ s : Finset V, (MonoOn lab P s ∨ MonoOn lab D s) ∧
      (MonoOn lab P sᶜ ∨ MonoOn lab D sᶜ) := by
  obtain ⟨c,hc,v,hs⟩ := h.large hv
  let s := block lab c v
  refine ⟨s,?_,h.noU_mono sᶜ ?_⟩
  · have m := h.blockMono hc v
    cases c with
    | P => exact .inl m
    | D => exact .inr m
    | U => exact (hc rfl).elim
  intro x hx y hy xy u
  have nx := mem_compl.mp hx
  have ny := mem_compl.mp hy
  let reach (z : V) := s.filter fun i => lab z i ≠ U
  have sub : s ⊆ reach x ∪ reach y := by
    intro i hi
    by_cases xi : lab x i = U
    · have ix : i ≠ x := fun e => nx (e ▸ hi)
      have iy : i ≠ y := fun e => ny (e ▸ hi)
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,h.noUUU y x i xy.symm ix.symm
        iy.symm ((h.symm _ _).trans u) xi⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,xi⟩))
  have card := (card_le_card sub).trans (card_union_le _ _)
  have le : s.card ≤ 1 + 1 := card.trans (Nat.add_le_add (h.contact hc nx) (h.contact hc ny))
  exact (show ¬ 3 ≤ 1+1 by decide) (hs.trans le)
end Five
end Assay
