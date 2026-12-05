import OMAStatements.S_mo_436661

open Complex Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_436661.main := by
  let powerFactor (s : ℂ) := (2 * (Real.pi : ℂ)) ^ (-s)
  let cosineFactor (s : ℂ) := cos ((Real.pi : ℂ) * s / 2)
  have hbase : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hregion : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
    continuous_re.continuousAt (eventually_gt_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
  -- Take logarithmic derivatives in the functional equation near 2.
  -- See the logarithmic differentiation in https://mathoverflow.net/a/232680.
  have hfunctional : (fun s : ℂ => riemannZeta (1 - s)) =ᶠ[𝓝 (2 : ℂ)]
      (fun s => 2 * (powerFactor s * (Gamma s * (cosineFactor s * riemannZeta s)))) := by
    filter_upwards [hregion] with s hs
    have hnat (n : ℕ) : s ≠ -(n : ℂ) := by
      intro h
      rw [h, neg_re, natCast_re] at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hone : s ≠ 1 := by
      intro h
      simpa [h] using hs
    simpa only [powerFactor, cosineFactor, mul_assoc] using riemannZeta_one_sub hnat hone
  have hpower : HasDerivAt powerFactor
      (powerFactor 2 * log (2 * (Real.pi : ℂ)) * (-1)) 2 :=
    (hasDerivAt_id (2 : ℂ)).neg.const_cpow (Or.inl hbase)
  have hpower_ne : powerFactor 2 ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hbase)
  have hgamma : HasDerivAt Gamma (1 - (Real.eulerMascheroniConstant : ℂ)) 2 := by
    simpa [harmonic_succ, sub_eq_add_neg, add_comm, one_add_one_eq_two] using
      hasDerivAt_Gamma_nat 1
  have hgamma_val : Gamma 2 = 1 := by
    simpa using Gamma_nat_eq_factorial 1
  have hgamma_ne : Gamma 2 ≠ 0 := hgamma_val ▸ one_ne_zero
  have hangle : (Real.pi : ℂ) * 2 / 2 = Real.pi := by ring
  have hcos_val : cosineFactor 2 = -1 := by
    change cos ((Real.pi : ℂ) * 2 / 2) = -1
    rw [hangle, cos_pi]
  have hcos : HasDerivAt cosineFactor 0 2 := by
    simpa [cosineFactor, hangle] using
      (((hasDerivAt_id (2 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2).ccos
  have hcos_ne : cosineFactor 2 ≠ 0 := by
    rw [hcos_val]
    norm_num
  have hzeta := differentiableAt_riemannZeta (s := (2 : ℂ)) (by norm_num)
  have hzeta_ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hreflection := (logDeriv_congr_nhds hfunctional).eq_of_nhds
  rw [logDeriv_const_mul _ _ two_ne_zero,
    logDeriv_mul (f := powerFactor) (g := fun s => Gamma s * (cosineFactor s * riemannZeta s))
      _ hpower_ne (mul_ne_zero hgamma_ne (mul_ne_zero hcos_ne hzeta_ne))
      hpower.differentiableAt (hgamma.differentiableAt.mul (hcos.differentiableAt.mul hzeta)),
    logDeriv_mul (f := Gamma) (g := fun s => cosineFactor s * riemannZeta s)
      _ hgamma_ne (mul_ne_zero hcos_ne hzeta_ne) hgamma.differentiableAt
      (hcos.differentiableAt.mul hzeta),
    logDeriv_mul (f := cosineFactor) (g := riemannZeta) _ hcos_ne hzeta_ne
      hcos.differentiableAt hzeta] at hreflection
  have hleft : logDeriv (fun s : ℂ => riemannZeta (1 - s)) 2 = -logDeriv riemannZeta (-1) := by
    have hsub : HasDerivAt (fun s : ℂ => 1 - s) (-1) 2 :=
      (hasDerivAt_id' (2 : ℂ)).const_sub 1
    change logDeriv (riemannZeta ∘ fun s : ℂ => 1 - s) 2 = _
    rw [logDeriv_comp (differentiableAt_riemannZeta (by norm_num)) hsub.differentiableAt, hsub.deriv]
    norm_num
  have hlog_power : logDeriv powerFactor 2 = -log (2 * (Real.pi : ℂ)) := by
    rw [logDeriv_apply, hpower.deriv, mul_assoc, mul_comm (powerFactor 2),
      mul_div_cancel_right₀ _ hpower_ne, mul_neg_one]
  rw [hleft, hlog_power, logDeriv_apply Gamma, hgamma.deriv, hgamma_val, div_one,
    logDeriv_apply cosineFactor, hcos.deriv, zero_div, zero_add] at hreflection
  have hzero : logDeriv riemannZeta 0 = log (2 * (Real.pi : ℂ)) := by
    rw [logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero]
    ring
  rw [hzero]
  linear_combination hreflection
