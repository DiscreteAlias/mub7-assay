import AssaySharp

/- Equality at eight vertices fixes the P-graph. It leaves a free matching
   of D edges across the two parts. -/
namespace Assay
open MUB7 MUB7.Label Finset

variable {f : Fin 8 → Fin 8 → Label}

def Rows (f : Fin 8 → Fin 8 → Label) (s : Finset (Fin 8)) : Prop :=
  ∀ x y, x ≠ y → (f x y = P ↔ (x ∈ s ↔ y ∈ s))

private lemma small (h : Five f) (k : (pFours f).card = 2)
    (s : Finset (Fin 8)) (m : MonoOn f P s ∨ MonoOn f D s) : s.card ≤ 4 := by
  by_contra! size
  have lo := Nat.choose_le_choose 4 (show 5 ≤ s.card by omega)
  have hi := card_le_card (inside h s m)
  rw [card_powersetCard,k] at hi
  exact (by decide : ¬ (5 : ℕ).choose 4 ≤ 2) (lo.trans hi)

private lemma noCross (h : Five f) (k : (pFours f).card = 2)
    (s : Finset (Fin 8)) (hs : s.card = 4) (m : MonoOn f P s)
    {x y : Fin 8} (hx : x ∈ s) (hy : y ∉ s) (p : f x y = P) : False := by
  have star (i) (hi : i ∈ s) : f i y = P := by
    by_cases ix : i = x
    · exact ix.symm ▸ p
    have iy : i ≠ y := fun eq => hy (eq ▸ hi)
    have xy : x ≠ y := fun eq => hy (eq ▸ hx)
    exact h.tr (by decide) ix xy iy (m i hi x hx ix) p
  have big : MonoOn f P (insert y s) := by
    intro i hi j hj ij
    rcases mem_insert.mp hi with rfl|a
    · rcases mem_insert.mp hj with rfl|b
      · exact (ij rfl).elim
      · exact (h.symm _ _).trans (star _ b)
    · rcases mem_insert.mp hj with rfl|b
      · exact star _ a
      · exact m _ a _ b ij
  have u := small h k _ (.inl big)
  rw [card_insert_of_notMem hy, hs] at u
  omega

theorem equalityEight (h : Five f) :
    (pFours f).card = 2 ↔ ∃ s, s.card = 4 ∧ Rows f s := by
  constructor
  · intro k
    obtain ⟨s,m,n⟩ := h.cover (by simp)
    have lo := small h k s m
    have hi := small h k sᶜ n
    have eq := card_add_card_compl s
    rw [Fintype.card_fin] at eq
    have a : s.card = 4 := by omega
    have b : sᶜ.card = 4 := by omega
    have ms := (memPF.mp (inside h s m (mem_powersetCard.mpr ⟨Subset.rfl,a⟩))).2
    have mt := (memPF.mp (inside h sᶜ n (mem_powersetCard.mpr ⟨Subset.rfl,b⟩))).2
    refine ⟨s,a,?_⟩
    intro x y xy
    constructor
    · intro p
      constructor
      · intro hx
        by_contra hy
        exact noCross h k s a ms hx hy p
      · intro hy
        by_contra hx
        exact noCross h k s a ms hy hx ((h.symm _ _).trans p)
    · intro iffxy
      by_cases hx : x ∈ s
      · exact ms x hx y (iffxy.mp hx) xy
      · exact mt x (mem_compl.mpr hx) y (mem_compl.mpr (fun hy => hx (iffxy.mpr hy))) xy
  · rintro ⟨s,hs,r⟩
    have same : pFours f = pFours (split s) := by
      ext t
      rw [memPF,memPF]
      refine and_congr_right fun _ => ⟨?_,?_⟩
      · intro m x hx y hy xy
        simpa [split] using (r x y xy).mp (m x hx y hy xy)
      · intro m x hx y hy xy
        exact (r x y xy).mpr (by simpa [split] using m x hx y hy xy)
    rw [same,splitCount,card_compl,hs,Fintype.card_fin]
    rfl

/-- Distinct D-neighbours must share a D-edge. In either P row that is impossible. -/
theorem matchingEight (h : Five f) {s} (r : Rows f s) {x y z}
    (xy : x ≠ y) (xz : x ≠ z) (a : f x y = D) (b : f x z = D) : y = z := by
  by_contra yz
  have c := h.D_trans y x z xy.symm xz yz ((h.symm _ _).trans a) b
  have neq : ∀ {i j}, i ≠ j → f i j = D → ¬ (i ∈ s ↔ j ∈ s) := by
    intro i j ij d e
    have p := (r i j ij).mpr e
    rw [d] at p
    cases p
  have u := neq xy a
  have v := neq xz b
  have w := neq yz c
  by_cases i : x ∈ s <;> by_cases j : y ∈ s <;> by_cases l : z ∈ s <;> simp_all

end Assay
