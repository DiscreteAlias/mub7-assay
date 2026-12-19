import AssayCover

namespace Assay
open MUB7 MUB7.Label Finset

/-- Moving one point from a larger part to a smaller part cannot increase the count. -/
private theorem balanceAux (x y : ℕ) (le : x ≤ y) :
    bound (x+y) ≤ x.choose 4 + y.choose 4 := by
  by_cases d : y ≤ x + 1
  · unfold bound
    rw [show (x+y)/2 = x by omega, show x+y-x = y by omega]
  · have lt : x+1 ≤ y-1 := by omega
    have prev := balanceAux (x+1) (y-1) lt
    rw [show x+1+(y-1) = x+y by omega] at prev
    apply prev.trans
    have hx : (x+1).choose 4 = x.choose 3 + x.choose 4 :=
      Nat.choose_succ_succ x 3
    have hy : y.choose 4 = (y-1).choose 3 + (y-1).choose 4 := by
      simpa only [show (y-1).succ = y by omega] using Nat.choose_succ_succ (y-1) 3
    have h := Nat.choose_le_choose 3 (show x ≤ y-1 by omega)
    omega
termination_by y
decreasing_by omega

theorem balance (x y : ℕ) : bound (x+y) ≤ x.choose 4 + y.choose 4 := by
  rcases Nat.le_total x y with le|le
  · exact balanceAux x y le
  · rw [Nat.add_comm x y,Nat.add_comm (x.choose 4)]
    exact balanceAux y x le

variable {V : Type*} [Fintype V] {lab : V → V → Label}

lemma memPF {s : Finset V} :
    s ∈ pFours lab ↔ s.card = 4 ∧ MonoOn lab P s := by
  classical
  simp [pFours,mem_powersetCard]

lemma fourP {s : Finset V} (h : s ∈ pFours lab) : HasPK4 lab := by
  classical
  obtain ⟨hs,hp⟩ := memPF.mp h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e,f,g,i,j,k⟩ :=
    three_lt_card_iff.mp (show 3 < s.card by omega)
  exact ⟨a,b,c,d,e,f,g,i,j,k,hp a ha b hb e,hp a ha c hc f,hp a ha d hd g,
    hp b hb c hc i,hp b hb d hd j,hp c hc d hd k⟩

lemma inside (h : Five lab) (s : Finset V) (hs : MonoOn lab P s ∨ MonoOn lab D s) :
    s.powersetCard 4 ⊆ pFours lab := by
  intro t ht
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp ht
  rcases hs with m|m
  · exact memPF.mpr ⟨hc,fun a ha b hb ne => m a (sub ha) b (sub hb) ne⟩
  obtain ⟨a,b,c,d,ha,hb,hc',hd,e,f,g,i,j,k⟩ :=
    three_lt_card_iff.mp (show 3 < t.card by omega)
  have md : MonoOn lab D t := fun a ha b hb ne => m a (sub ha) b (sub hb) ne
  exact (h.D_noK4 a b c d e f g i j k (md a ha b hb e) (md a ha c hc' f)
    (md a ha d hd g) (md b hb c hc' i) (md b hb d hd j) (md c hc' d hd k)).elim

variable [DecidableEq V]

lemma unionCount (s : Finset V) :
    (s.powersetCard 4 ∪ sᶜ.powersetCard 4).card =
    s.card.choose 4 + sᶜ.card.choose 4 := by
  have dis : Disjoint (s.powersetCard 4) (sᶜ.powersetCard 4) := by
    apply disjoint_left.mpr
    intro t a b
    obtain ⟨ha,k⟩ := mem_powersetCard.mp a
    have hb := (mem_powersetCard.mp b).1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
    exact mem_compl.mp (hb hx) (ha hx)
  rw [card_union_of_disjoint dis,card_powersetCard,card_powersetCard]

theorem sharpLower (h : Five lab) :
    bound (Fintype.card V) ≤ (pFours lab).card := by
  by_cases hv : 7 ≤ Fintype.card V
  · obtain ⟨s,m,n⟩ := h.cover hv
    have cut := balance s.card sᶜ.card
    rw [card_add_card_compl, ← unionCount s] at cut
    exact cut.trans (card_le_card (union_subset (inside h s m) (inside h sᶜ n)))
  · unfold bound
    rw [Nat.choose_eq_zero_of_lt (show Fintype.card V / 2 < 4 by omega),
        Nat.choose_eq_zero_of_lt (show Fintype.card V - Fintype.card V / 2 < 4 by omega)]
    exact Nat.zero_le _

/-- The conclusion is the authors' own predicate, for any finite vertex type. -/
theorem hasFour (h : Five lab) (hv : 7 ≤ Fintype.card V) : HasPK4 lab := by
  have p : 0 < bound (Fintype.card V) := by
    unfold bound
    exact Nat.add_pos_right _ (Nat.choose_pos (by omega))
  obtain ⟨s,hs⟩ := card_pos.mp (p.trans_le (sharpLower h))
  exact fourP hs

theorem minEight : Eight := by
  intro f hf
  have k := sharpLower hf
  rw [Fintype.card_fin] at k
  exact k

theorem reduced : Reduced := by
  intro W fw dw f hf hn
  exact hasFour hf hn

theorem minimum : Minimum := by
  intro W fw dw f hf
  exact sharpLower hf

/-- The balanced construction colours each side P and all crossing pairs U. -/
def split (s : Finset V) (i j : V) : Label :=
  if (i ∈ s ↔ j ∈ s) then P else U

omit [Fintype V] in
theorem splitFive (s : Finset V) : Five (split s) where
  symm i j := by by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [split,hi,hj]
  noUUU := by intro i j k _ _ _; simp [split]; grind
  D_trans := by intro i j k _ _ _; simp [split]; grind
  D_noK4 := by intro i j k l _ _ _ _ _ _; simp [split]; grind
  noPPU := by intro i j k _ _ _; simp [split]; grind
  noPPD := by intro i j k _ _ _; simp [split]; grind

theorem splitCount (s : Finset V) :
    (pFours (split s)).card = s.card.choose 4 + sᶜ.card.choose 4 := by
  rw [← unionCount]
  apply congrArg Finset.card
  apply Subset.antisymm
  · intro t ht
    obtain ⟨k,m⟩ := memPF.mp ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
    have equiv (y : V) (hy : y ∈ t) : x ∈ s ↔ y ∈ s := by
      by_cases xy : x = y
      · rw [xy]
      have := m x hx y hy xy
      simpa [split] using this
    by_cases h : x ∈ s
    · exact mem_union.mpr (.inl (mem_powersetCard.mpr
        ⟨fun y hy => (equiv y hy).mp h,k⟩))
    · exact mem_union.mpr (.inr (mem_powersetCard.mpr
        ⟨fun y hy => mem_compl.mpr (fun hy' => h ((equiv y hy).mpr hy')),k⟩))
  · apply union_subset
    · apply inside (splitFive s) s
      exact .inl (by intro a ha b hb _; simp [split,ha,hb])
    · apply inside (splitFive s) sᶜ
      exact .inl (by intro a ha b hb _; simp [split,mem_compl.mp ha,mem_compl.mp hb])

theorem attained : Attained := by
  intro n
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show n/2 ≤ (univ : Finset (Fin n)).card by simp; omega)
  refine ⟨split s,splitFive s,?_⟩
  rw [splitCount,card_compl,hs,Fintype.card_fin]
  rfl
end Assay
