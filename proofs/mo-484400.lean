import OMAStatements.S_mo_484400
import Mathlib
open OMA.S_mo_484400 Real
theorem OMA.solution : type_of% @OMA.S_mo_484400.main := by
  intro a ha _ K hK
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (Real.pi / ((1/K) ^ (1/a))))
  have hn1 : (1:ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hp : (0:ℝ) < n := by linarith
  let u := fun x : ℝ => cos ((n:ℝ)*x) / (n:ℝ)^2
  have du : deriv u = fun x => -sin ((n:ℝ)*x) * n / (n:ℝ)^2 := by
    funext x
    have H := (hasDerivAt_id x).const_mul (n:ℝ)
    simpa [u] using (H.cos.div_const ((n:ℝ)^2)).deriv
  have dd : lap u = fun x => -cos ((n:ℝ)*x) := by
    unfold lap
    rw [du]
    funext x
    have H := (hasDerivAt_id x).const_mul (n:ℝ)
    have D := ((H.sin.neg.mul_const (n:ℝ)).div_const ((n:ℝ)^2)).deriv
    convert D using 1 <;> simp [field] <;> ring
  have per : Function.Periodic (fun x : ℝ => cos ((n:ℝ)*x)) (2*Real.pi) := by
    intro x
    change cos ((n:ℝ)*(x+2*Real.pi)) = _
    rw [mul_add]
    simpa using (cos_periodic.nat_mul n) ((n:ℝ)*x)
  refine ⟨u, fun x => log (1 + -cos ((n:ℝ)*x)/4), ?_, ?_, ?_, ?_, ?_, Real.pi/n, div_pos pi_pos hp, ?_, ?_⟩
  · dsimp [u]; fun_prop
  · apply ContDiff.log
    · fun_prop
    · intro x; have hc := cos_le_one ((n:ℝ)*x); dsimp; linarith
  · intro x; exact congrArg (fun v : ℝ => v / (n:ℝ)^2) (per x)
  · intro x; exact congrArg (fun v : ℝ => log (1 + -v/4)) (per x)
  · intro x
    rw [dd]
    dsimp [u]
    refine ⟨?_, by simpa using abs_cos_le_one ((n:ℝ)*x), ?_⟩
    · rw [abs_div, abs_of_pos (sq_pos_of_pos hp), div_le_iff₀ (sq_pos_of_pos hp)]
      have hc := abs_cos_le_one ((n:ℝ)*x); nlinarith
    · rw [exp_log]; have hc := cos_le_one ((n:ℝ)*x); linarith
  · apply (div_le_iff₀ hp).mpr
    nlinarith [mul_pos pi_pos (sub_pos.mpr hn1)]
  · rw [dd]
    have he : (n:ℝ)*(Real.pi/n) = Real.pi := by field_simp
    simp only [mul_zero, cos_zero, he, cos_pi]
    norm_num
    have ht : 0 < (1/K) ^ (1/a) := Real.rpow_pos_of_pos (by positivity) _
    have hl := lt_of_le_of_lt (le_max_right _ _) hn
    have hh : Real.pi / n < (1/K) ^ (1/a) := (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ ht).mp hl])
    have hb := Real.rpow_lt_rpow (le_of_lt (div_pos pi_pos hp)) hh ha
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt ha), Real.rpow_one] at hb
    have hmul := mul_lt_mul_of_pos_left hb hK
    rw [mul_one_div_cancel (ne_of_gt hK)] at hmul
    linarith
