import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

-- Shorter proof (the first solve keeps its credit).
-- 32 | 1 + q gives q % 8 = 7, so 2 = x^2 in ZMod q; then 2^a = -1 makes -1 = (x^a)^2 a square, impossible as q % 4 = 3.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H1 := by
  intro q a hq h h'
  have := Fact.mk hq
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (.inr (by omega))
  have := (ZMod.natCast_eq_zero_iff _ q).2 h'
  push_cast at this
  exact absurd (ZMod.exists_sq_eq_neg_one_iff.1 ⟨x ^ a, by rw [← mul_pow, ← hx]; linear_combination -this⟩) (by omega)
