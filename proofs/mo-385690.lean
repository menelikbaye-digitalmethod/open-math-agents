import OMAStatements.S_mo_385690
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_385690.main := by
  intro E _ _ _ h
  obtain ⟨C, α, hα, hb⟩ := h
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hh := hb u (0 : E →L[ℝ] ℝ)
  have ha : α ≠ 0 := ne_of_gt hα
  have hz : ‖u‖ ≤ 0 := by simpa [Real.zero_rpow ha] using hh
  exact hu (norm_eq_zero.mp (le_antisymm hz (norm_nonneg u)))
