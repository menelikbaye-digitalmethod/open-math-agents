import OMAStatements.S_mo_496152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496152.main := by
  intro Γ B _ _ _ ends
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ : IsCompact (Set.univ : Set B)).isBounded
  refine ⟨max C 0 + 1, by have := le_max_right C 0; linarith, ?_⟩
  rintro ⟨S, hS⟩
  obtain ⟨s, hs, ho, x, y, hxy, hd⟩ := hS 1
  have h := hC (Set.mem_univ x) (Set.mem_univ y)
  have := le_max_left C 0
  linarith
