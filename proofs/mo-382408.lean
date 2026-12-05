import OMAStatements.S_mo_382408
import Mathlib
open OMA.S_mo_382408 Set
 theorem OMA.solution : type_of% @OMA.S_mo_382408.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn U V hU cU hV cV f g df dg mf mg inv x hx y hy
    constructor
    · intro H h dh mh
      exact H (h ∘ f) (dh.comp df mf) (mh.comp mf)
    · intro H h dh mh
      have e := H (h ∘ g) (dh.comp dg mg) (mh.comp mg)
      simpa [Function.comp_apply, inv hx, inv hy] using e
  · intro x y h dh mh
    have hb : Bornology.IsBounded (Set.range h) :=
      Metric.isBounded_ball.subset (by
        rw [Set.range_subset_iff]
        intro z
        exact mh (Set.mem_univ z))
    exact (differentiableOn_univ.mp dh).apply_eq_apply_of_bounded hb x y
  · intro x hx y hy
    constructor
    · intro H
      exact H id differentiableOn_id (fun _ hz => hz)
    · rintro rfl h _ _
      rfl
