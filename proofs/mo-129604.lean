import OMAStatements.S_mo_129604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129604.main := by
  intro B _
  refine ⟨ℝ, ⊤, id, continuous_top, Function.bijective_id, ?_⟩
  intro m hm hmet
  have hm' : m = ⊤ := top_le_iff.mp hm
  subst hm'
  have : @TopologicalSpace.MetrizableSpace ℝ ⊤ := hmet
  let _ : TopologicalSpace ℝ := ⊤
  have : T2Space ℝ := inferInstance
  have h := t2_separation (show (0:ℝ) ≠ 1 by norm_num)
  obtain ⟨u, v, hu, hv, h0, h1, hd⟩ := h
  rcases (TopologicalSpace.isOpen_top_iff u).mp hu with rfl | rfl
  · exact h0
  · rcases (TopologicalSpace.isOpen_top_iff v).mp hv with rfl | rfl
    · exact h1
    · have := Set.disjoint_univ.mp hd
      rw [this] at h0
      exact h0
