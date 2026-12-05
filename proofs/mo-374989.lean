import OMAStatements.S_mo_374989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374989.main := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hasDerivAt_id x).neg.add ((Real.hasDerivAt_sin x).const_mul 2)
  · intro x y
    rw [show (-1 + 2 * Real.cos x) - (-1 + 2 * Real.cos y) = 2 * (Real.cos x - Real.cos y) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := Real.lipschitzWith_cos.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    linarith
  · rw [Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two]
    linarith
  · rintro ⟨x, hx, hmin⟩
    have h := hmin (x + 5) (by linarith)
    linarith [Real.neg_one_le_sin x, Real.sin_le_one (x + 5)]
