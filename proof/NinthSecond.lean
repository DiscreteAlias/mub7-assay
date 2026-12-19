module

public import NinthDelete
public import NinthGlobal

@[expose] public section

/-! Characterize optimal deletions at score ten. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] {g : Graph V}

theorem splitOpt (h : Legal g) (n : Fintype.card V = 8) (r : Split g.row)
    (c : Split g.col) : HasCount g 4 := by
  refine (rigidityEight h n).mpr ⟨r,c, disjoint_left.mpr ?_⟩
  intro x hr hc
  -- If the two short lines met, all three rows would meet the short column.
  have cover : lines g.row ⊆ (short g.col).image (line g.row) := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    by_cases e : i ∈ short g.row
    · exact mem_image.mpr ⟨x,hc,line_eq h.rows (r.related hr e)⟩
    have sat : (line g.row i).image (line g.col) = lines g.col := by
      refine eq_of_subset_of_card_le (image_mono (line g.col) (subset_univ _)) ?_
      have inj : Set.InjOn (line g.col) ↑(line g.row i) := by
        intro a ha b hb ab
        exact h.apart (h.rows.trans (h.rows.symm (mem_line.mp ha)) (mem_line.mp hb))
          (related_of_same h.cols ab)
      rw [card_image_iff.mpr inj, c.count, r.full e]
    have mem := c.member
    rw [← sat] at mem
    obtain ⟨j,hj,hc'⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨j, hc' ▸ mem_line.mpr (h.cols.refl j),
      (line_eq h.rows (mem_line.mp hj)).symm⟩
  have bad := (card_le_card cover).trans card_image_le
  rw [r.count,c.pair] at bad
  omega

theorem gapEight (h : Legal g) (n : Fintype.card V = 8) :
    HasCount g 4 ∨ 6 * 6 ≤ ordered g := by
  have := h.rb.mass_eq
  have := h.cb.mass_eq
  have := h.rb.min_mass n
  have := h.cb.min_mass n
  have := h.nonneg
  by_cases e : mass g.row = 2 ∧ mass g.col = 2
  · exact .inl (splitOpt h n (h.rb.split n e.1) (h.cb.split n e.2))
  right
  rw [identityEight h n]
  omega

variable {G : Graph (Option V)}

private theorem singleton_trim {r : Rel (Option V)} (b : Bound r) (q : Fractured r)
    (t : Bound (trim r)) (n : Fintype.card V = 8) :
    Split (trim r) ↔ none ∈ singles r := by
  have hx := q.2.1
  constructor
  · intro u
    obtain ⟨x,ex⟩ := card_eq_one.mp hx
    have mx : x ∈ singles r := ex ▸ mem_singleton_self x
    cases x with
    | none => exact mx
    | some i =>
      have f := (mem_filter.mp mx).2
      rw [count_some _ b.equiv] at f
      have := u.lower i
      omega
  · intro e
    have card := (mem_filter.mp e).2
    have emp : joins r = ∅ := by
      rw [count_none _ b.equiv] at card
      exact card_eq_zero.mp (by omega)
    have eq (i : V) : defect r (some i) = defect (trim r) i := by
      simp [defect,count_some _ b.equiv,emp]
    have m : mass r = 4 + mass (trim r) := by
      unfold mass
      rw [Fintype.sum_option]
      simp only [eq]
      norm_num [defect,card]
    have s := b.profile.1
    rw [q.2.1,q.2.2] at s
    exact t.split n (by omega)

theorem eraseTen (h : Legal G) (n : Fintype.card V = 8) (p : HasCount G 10) :
    HasCount (Ninth.erase G) 4 ↔
      none ∈ singles G.row ∨ none ∈ singles G.col := by
  have a := eraseLegal h
  rcases (runnerUp h (by rw [Fintype.card_option,n])).mp p with ⟨r,c⟩ | ⟨r,c⟩
  · have s := singleton_trim h.rb r a.rb n
    have u := (split_trim h.cols a.cb c n).1
    refine ⟨fun opt => .inl (s.mp ((rigidityEight a n).mp opt).rows), ?_⟩
    rintro (e|e)
    · exact splitOpt a n (s.mpr e) u
    · have := (mem_filter.mp e).2
      rw [c none] at this
      contradiction
  · have s := singleton_trim h.cb c a.cb n
    have u := (split_trim h.rows a.rb r n).1
    refine ⟨fun opt => .inr (s.mp ((rigidityEight a n).mp opt).cols), ?_⟩
    rintro (e|e)
    · have := (mem_filter.mp e).2
      rw [r none] at this
      contradiction
    · exact splitOpt a n u (s.mpr e)

end Ninth
