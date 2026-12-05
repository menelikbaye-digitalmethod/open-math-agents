import OMAStatements.S_mo_387042
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387042.main) := by
  intro h
  have equality : (1875 : ℕ)^1125 * 1125^375 = 375^1875 := by
    decide +kernel
  have listed := h 1875 1125 375 (by decide) (by decide) (by decide) equality (by decide)
  simp_all
