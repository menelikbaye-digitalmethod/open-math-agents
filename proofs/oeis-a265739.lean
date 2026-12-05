import OMAStatements.S_oeis_a265739
import Mathlib
-- Credit: @AkiRA-COM-FP
open Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a265739.main := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image (Set.Icc 1 (N + 1)) (fun j : ℕ => |(j : ℝ) * π - round ((j : ℝ) * π)|) (Set.finite_Icc _ _) ⟨1, by simp⟩
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 ((irrational_pi.natCast_mul (Nat.ne_of_gt hj.1)).ne_int (round ((j : ℝ) * π)))))
  obtain ⟨k, hk, hkM, h⟩ := exists_nat_abs_mul_sub_round_le π M.succ_pos
  refine ⟨k, ⟨hk, round (k * π), ?_⟩, ?_⟩
  · rw [mul_comm π]
    exact h.trans (one_div_le_one_div_of_le (Nat.cast_pos.2 hk) (by norm_cast; omega))
  · by_contra! hkN
    exact not_lt_of_ge (hmin k ⟨hk, by omega⟩) ((h.trans (one_div_le_one_div_of_le (by positivity) (by norm_num))).trans_lt hM)
