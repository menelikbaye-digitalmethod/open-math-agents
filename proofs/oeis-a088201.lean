import OMAStatements.S_oeis_a088201
import Mathlib

open OMA.S_oeis_a088201

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088201.main) := by
  intro h
  have hq : lq 7673 = 7670 := by unfold lq; decide +kernel
  have hp : lq 7681 = 7668 := by unfold lq; decide +kernel
  have hcon : ∀ r : ℕ, 7673 < r → r < 7681 → ¬ r.Prime := by
    intro r hr1 hr2
    interval_cases r <;> norm_num
  have hh := h.2 7673 7681 (by norm_num) (by norm_num) (by omega) (by omega) hcon (by omega)
  rw [hq, hp] at hh
  norm_num at hh