import OMAStatements.S_oeis_a327138
import Mathlib
open OMA.S_oeis_a327138 Real
-- Golfed disproof: rank 2 = 1 and rise 2 (cos 4 < cos 6, but not cos 2 < cos 4), while pi - 2 < 2.07.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327138.main) := fun h => by
  have := pi_gt_three
  have := pi_lt_four
  have r : rise 2 := ⟨two_pos, by
    norm_num
    rw [← cos_two_pi_sub 4, ← cos_two_pi_sub 6]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)⟩
  have s : ¬ rise 1 := fun ⟨_, h⟩ => by
    norm_num at h
    rw [← cos_two_pi_sub 4] at h
    linarith [cos_le_cos_of_nonneg_of_le_pi (x := 2) (y := 2 * π - 4) (by norm_num) (by linarith) (by linarith)]
  have := h 1 2 le_rfl r (by
    rw [rank, show Finset.range (2 + 1) = {0, 1, 2} by decide]
    simp [Finset.filter_insert, Finset.filter_singleton, r, s, show ¬ rise 0 from fun h => h.1.false])
  norm_num at this
  linarith [this.1]
