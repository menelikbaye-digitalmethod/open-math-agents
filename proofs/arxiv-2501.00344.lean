import OMAStatements.S_arxiv_2501_00344
import Mathlib

open OMA.S_arxiv_2501_00344

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ _
  have hnu : 0 < nu τ := by
    unfold nu
    have : 0 < max 1 (Real.log τ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have hc : 0 < nu τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnu _
  refine ⟨?_, fun x hx => ?_⟩
  · unfold profile
    rw [mul_zero, zero_add, ← Real.rpow_mul hnu.le]
    norm_num
  · have hb : 0 < (3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ) := by positivity
    have hd : HasDerivAt (fun x => (3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) (3 / 2) x := by
      have := ((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).add_const (nu τ ^ (3 / 2 : ℝ))
      simpa using this
    have hp := (hd.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hb.ne')).sub_const (nu τ)
    unfold profile
    refine hp.congr_deriv ?_
    have hs : Real.sqrt (nu τ + (((3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - nu τ)) =
        ((3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [add_sub_cancel, Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le]
      norm_num
    rw [hs, show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num, Real.rpow_neg hb.le]
    field_simp
