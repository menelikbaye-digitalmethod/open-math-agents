import OMAStatements.S_mo_468772
import Mathlib

open OMA.S_mo_468772

theorem OMA.solution : type_of% @OMA.S_mo_468772.main := by
  refine ⟨⟨Homeomorph.unitBall⟩, inferInstance, (convex_ball _ _).contractibleSpace ?_, ?_⟩
  · exact ⟨0, Metric.mem_ball_self one_pos⟩
  · rintro ⟨e, he, -⟩
    have hb : Bornology.IsBounded (Set.range (fun z : ℂ => (e z : ℂ))) :=
      Metric.isBounded_ball.subset (by rintro _ ⟨z, rfl⟩; exact (e z).property)
    have h := he.apply_eq_apply_of_bounded hb 0 1
    exact zero_ne_one (e.injective (Subtype.ext h))
