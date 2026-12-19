module

public import NinthAttach

@[expose] public section

/-! Exhaustiveness of the four constructions. Quantification is over
arbitrary legal supergraphs on one additional fixed label, including arrows. -/
open Finset
open scoped Classical
noncomputable section
namespace Ninth
variable {V : Type} [Fintype V] {g : Graph V} {G : Graph (Option V)}

theorem joined_short {R : Rel (Option V)} (e : Bound R) (q : Split (trim R))
    {i : V} (hi : i ∈ joins R) : i ∈ short (trim R) := by
  have hh := e.cap (some i)
  rw [count_some _ e.equiv, ite_eq_left hi] at hh
  have := q.lower i
  rw [mem_short]
  omega

theorem two_choices {R : Rel (Option V)} (e : Bound R) (q : Split (trim R)) :
    ∃ b, joins R = pick (trim R) b := by
  by_cases hn : (joins R).Nonempty
  · obtain ⟨i,hi⟩ := hn
    refine ⟨true, Subset.antisymm (fun _ hj => joined_short e q hj) ?_⟩
    intro j hj
    exact mem_joins.mpr (e.equiv.trans (mem_joins.mp hi)
      (q.related (joined_short e q hi) hj))
  · exact ⟨false,not_nonempty_iff_eq_empty.mp hn⟩

private theorem recover_line {R : Rel (Option V)} (e : Equivalence R) :
    R = extendLine (trim R) (joins R) := by
  funext x y
  apply propext
  cases x <;> cases y
  · exact iff_true_intro (e.refl _)
  · exact mem_joins.symm
  · exact Iff.trans ⟨e.symm, e.symm⟩ mem_joins.symm
  · exact Iff.rfl

private theorem recover_arrow (h : Legal G) (q : Split (trim G.row)) :
    G.arrow = extendArrow (trim G.arrow) (joins G.row) := by
  have impossible (i : V) (a : G.arrow (some i) none) :
      ¬ out (trim G.arrow) i := by
    rintro ⟨j,hj⟩
    cases h.arrows.out_unique h.rows a (show G.arrow _ (some j) from hj)
  have forced (j : V) (a : G.arrow none (some j)) : out (trim G.arrow) j := by
    have hj := mem_joins.mpr (h.arrows.along a)
    have hh := mem_short.mp (joined_short h.rb q hj)
    have hne : 0 < ((line (trim G.row) j).erase j).card := by
      rw [card_erase_of_mem (mem_line.mpr (q.equiv.refl _)), hh]
      decide
    obtain ⟨k,hk⟩ := card_pos.mp hne
    obtain ⟨ne,he⟩ := mem_erase.mp hk
    rcases h.arrows.total (x := some j) (y := some k)
        (mem_line.mp he : trim G.row j k) (fun t => ne (Option.some.inj t.symm)) with b|b
    · exact ⟨k,b⟩
    · cases h.arrows.in_unique h.rows a b
  funext x y
  apply propext
  cases x <;> cases y
  · exact ⟨fun a => h.arrows.strict a a, False.elim⟩
  · rename_i j
    constructor
    · exact fun a => ⟨mem_joins.mpr (h.arrows.along a), forced j a⟩
    · rintro ⟨hj,ho⟩
      exact (h.arrows.total (mem_joins.mp hj) (by simp)).resolve_right
        (fun a => impossible j a ho)
  · rename_i i
    constructor
    · intro a
      exact ⟨mem_joins.mpr (h.rows.symm (h.arrows.along a)), impossible i a⟩
    · rintro ⟨hi,ho⟩
      rcases h.arrows.total (mem_joins.mp hi) (by simp) with a|a
      · exact (ho (forced i a)).elim
      · exact a
  · exact Iff.rfl

private theorem pick_inj {r : Rel V} (h : Split r) {a b : Bool}
    (he : pick r a = pick r b) : a = b := by
  have hc := congrArg Finset.card he
  cases a <;> cases b <;> first | rfl | simp [pick,h.pair] at hc

theorem attach_injective (q : Punctured g) :
    Function.Injective (fun b : Bool × Bool => attach g b.1 b.2) := by
  rintro ⟨p,d⟩ ⟨p',d'⟩ h
  have he : attach g p d = attach g p' d' := h
  have e := congrArg (fun H => joins H.row) he
  have f := congrArg (fun H => joins H.col) he
  simp only [attach, joined] at e f
  exact Prod.ext (pick_inj q.rows e) (pick_inj q.cols f)

theorem classify (q : Punctured g) (x : Extension g G) :
    ∃! b : Bool × Bool, G = attach g b.1 b.2 := by
  obtain ⟨h,rfl⟩ := x
  have qr : Split (trim G.row) := q.rows
  have qc : Split (trim G.col) := q.cols
  obtain ⟨p,hp⟩ := two_choices h.rb qr
  obtain ⟨d,hd⟩ := two_choices h.cb qc
  have E : G = attach (Ninth.erase G) p d := by
    have a := recover_line h.rows
    have b := recover_line h.cols
    have c := recover_arrow h qr
    rw [hp] at a c
    rw [hd] at b
    exact (show Graph.mk G.row G.col G.arrow =
        Graph.mk (extendLine (trim G.row) (pick (trim G.row) p))
          (extendLine (trim G.col) (pick (trim G.col) d))
          (extendArrow (trim G.arrow) (pick (trim G.row) p)) from
      Graph.mk.injEq _ _ _ _ _ _ |>.mpr ⟨a,b,c⟩)
  exact ⟨(p,d), E, fun b e => attach_injective q (e.symm.trans E)⟩

/-- A literal bijection with two independent bits. -/
def fourExtensions (q : Punctured g) (h : Legal g) :
    (Bool × Bool) ≃ {G // Extension g G} :=
  Equiv.ofBijective (fun b => ⟨attach g b.1 b.2, attachLegal h q b.1 b.2⟩)
    ⟨fun _ _ e => attach_injective q (congrArg Subtype.val e),
      fun ⟨_,e⟩ => by
        obtain ⟨b,hb,_⟩ := classify q e
        exact ⟨b,Subtype.ext hb.symm⟩⟩

end Ninth
