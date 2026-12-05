import OMAStatements.S_mo_363036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  let S : Set ℝ := {0, 1}
  have hS : IsCompact S := (Set.toFinite S).isCompact
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  refine ⟨S, inferInstance, ⟨⟨0, by simp [S]⟩⟩, isCompact_univ, ?_⟩
  refine ⟨fun x => ⟨1 - x.1, ?_⟩, ?_, ?_⟩
  · rcases x with ⟨x, hx⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> norm_num
  · exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  · rintro ⟨x, hx⟩ h
    have := congrArg Subtype.val h
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx this
    rcases hx with rfl | rfl <;> norm_num at this
