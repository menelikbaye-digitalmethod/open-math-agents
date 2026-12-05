import OMAStatements.S_mo_349265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349265.main := by
  refine ⟨fun i j => (![3, 4, 5] : Fin 3 → ℕ) i * (![5, 12, 13] : Fin 3 → ℕ) j,
    fun _ _ => rfl, by decide, by decide, by decide, by decide⟩
