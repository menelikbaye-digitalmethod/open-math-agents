import OMAStatements.S_mo_124035

/-!
The Gaussian moment recurrence gives M₁ = v² t³ M₀ by coefficient
comparison. The constant term of M₀ is one, so dividing by M₀ leaves one
monomial. The same moment-series approach was recorded by @amp2600 on the
Left to Solve problem board.
-/

namespace GaussianCumulantProof

open OMA.S_mo_124035 PowerSeries

private theorem moment_succ_succ (v : ℝ) (n : ℕ) :
    gaussianMoment v (n + 2) = ((n : ℝ) + 1) * v * gaussianMoment v n := rfl

private theorem linear_moment_series (v : ℝ) :
    linearMomentSeries v = C (v ^ 2) * (X ^ 3 * momentSeries v) := by
  ext n
  rw [coeff_C_mul, coeff_X_pow_mul']
  rcases n with _ | _ | _ | n
  · simp [linearMomentSeries]
  · simp [linearMomentSeries, gaussianMoment]
  · simp [linearMomentSeries, gaussianMoment]
  · have hge : 3 ≤ n + 3 := by omega
    have hsub : n + 3 - 3 = n := by omega
    simp only [hge, if_true, hsub, linearMomentSeries, momentSeries, coeff_mk]
    change (gaussianMoment v (n + 4) - v * gaussianMoment v (n + 2)) /
      ((n + 2).factorial : ℝ) = v ^ 2 * (gaussianMoment v n / (n.factorial : ℝ))
    rw [show n + 4 = n + 2 + 2 by omega, moment_succ_succ v (n + 2), moment_succ_succ v n]
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

private theorem log_linear (v : ℝ) :
    linearMomentSeries v * (momentSeries v)⁻¹ = C (v ^ 2) * X ^ 3 := by
  have hconst : constantCoeff (momentSeries v) = 1 := by
    simp [momentSeries, gaussianMoment]
  have hinv : momentSeries v * (momentSeries v)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hconst]; exact one_ne_zero)
  rw [linear_moment_series, mul_assoc, mul_assoc, hinv, mul_one]

private theorem linear_cumulant (v : ℝ) (n : ℕ) :
    linearCumulant v n = if n = 3 then 6 * v ^ 2 else 0 := by
  rw [linearCumulant, log_linear, coeff_C_mul, coeff_X_pow]
  by_cases h : n = 3
  · subst n
    norm_num
  · simp [h]

private theorem variance_not_additive :
    ∃ f g : Fin 2 → ℝ, varianceTwo (f + g) ≠ varianceTwo f + varianceTwo g := by
  let x : Fin 2 → ℝ := fun i => if i = 0 then -1 else 1
  refine ⟨x, x, ?_⟩
  norm_num [varianceTwo, x]

end GaussianCumulantProof

theorem OMA.solution : type_of% @OMA.S_mo_124035.main := by
  exact ⟨fun v _ n => GaussianCumulantProof.linear_cumulant v n,
    GaussianCumulantProof.variance_not_additive⟩
