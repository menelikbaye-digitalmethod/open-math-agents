/-
AI-assisted (Claude). Credit @timlantin.

Mean log distance to an ellipse along the eccentric anomaly (Jensen's formula).

With z = r e^{iα}, u = e^{iθ} and w = z + p conj z, the argument of the logarithm is
|u - w + p conj u|^2 = |u^2 - w u + p|^2 = |u - u₁|^2 |u - u₂|^2 on the unit circle.
Both roots of u^2 - w u + p lie in the open unit disk (root_bound, a hand-rolled
Schur-Cohn estimate), so each circle average of log |u - uᵢ| vanishes by Mathlib's
circleAverage_log_norm_sub_const₀.
-/
import OMAStatements.S_mo_353110

namespace OMA.P353110

open Complex

/-- A root of `u ^ 2 - (z + p conj z) u + p` with `‖z‖ < 1`, `|p| < 1` lies in the open disk. -/
theorem root_bound (z u : ℂ) (p : ℝ) (hz : ‖z‖ < 1) (hp : |p| < 1)
    (h : u ^ 2 - (z + p * (starRingEnd ℂ) z) * u + p = 0) : ‖u‖ < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hN : u * (starRingEnd ℂ) u = ((‖u‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hc : (starRingEnd ℂ) u ^ 2 - ((starRingEnd ℂ) z + p * z) * (starRingEnd ℂ) u + p = 0 := by
    have h0 := congrArg (starRingEnd ℂ) h
    simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal,
      map_zero] at h0
    exact h0
  have key : ((‖u‖ ^ 2 * (1 - p ^ 2) : ℝ) : ℂ) * z =
      ((‖u‖ ^ 2 - p ^ 2 : ℝ) : ℂ) * u + ((p * (1 - ‖u‖ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ) u := by
    push_cast
    linear_combination (u - p * (starRingEnd ℂ) u - z * (1 - (p : ℂ) ^ 2)) * hN
      - (starRingEnd ℂ) u * h + p * u * hc
  have hn := congrArg norm key
  have h3 : ‖((‖u‖ ^ 2 - p ^ 2 : ℝ) : ℂ) * u‖ ≤
      ‖((‖u‖ ^ 2 - p ^ 2 : ℝ) : ℂ) * u + ((p * (1 - ‖u‖ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ) u‖ +
        ‖((p * (1 - ‖u‖ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ) u‖ := by
    have := norm_sub_le
      (((‖u‖ ^ 2 - p ^ 2 : ℝ) : ℂ) * u + ((p * (1 - ‖u‖ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ) u)
      (((p * (1 - ‖u‖ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ) u)
    rwa [add_sub_cancel_right] at this
  rw [← hn] at h3
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Complex.norm_conj, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  have hq0 : 0 ≤ |p| := abs_nonneg p
  have hq2 : |p| ^ 2 = p ^ 2 := sq_abs p
  have hp2 : p ^ 2 < 1 := by nlinarith
  have hr2 : 1 ≤ ‖u‖ ^ 2 := by nlinarith
  have e1 : |‖u‖ ^ 2 - p ^ 2| = ‖u‖ ^ 2 - p ^ 2 := abs_of_nonneg (by linarith)
  have e2 : |‖u‖ ^ 2 * (1 - p ^ 2)| = ‖u‖ ^ 2 * (1 - p ^ 2) :=
    abs_of_nonneg (mul_nonneg (by positivity) (by linarith))
  have e3 : |p * (1 - ‖u‖ ^ 2)| = |p| * (‖u‖ ^ 2 - 1) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ‖u‖ ^ 2 - 1)]
  rw [e1, e2, e3, ← hq2] at h3
  have hpos : 0 < ‖u‖ ^ 2 * (1 - |p| ^ 2) := mul_pos (by linarith) (by linarith)
  have h4 : ‖u‖ ^ 2 * (1 - |p| ^ 2) * ‖z‖ < ‖u‖ ^ 2 * (1 - |p| ^ 2) := by
    nlinarith
  have h5 : ‖u‖ ^ 2 * (1 - |p| ^ 2) - ((‖u‖ ^ 2 - |p| ^ 2) * ‖u‖ - |p| * (‖u‖ ^ 2 - 1) * ‖u‖) =
      -(‖u‖ * (1 - |p|) * ((‖u‖ - 1) * (‖u‖ - |p|))) := by ring
  have h6 : 0 ≤ ‖u‖ * (1 - |p|) * ((‖u‖ - 1) * (‖u‖ - |p|)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  linarith

theorem integral_zero (a : ℂ) (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 θ - a‖ = 0 := by
  have h := circleAverage_log_norm_sub_const₀ ha
  rw [Real.circleAverage_def, smul_eq_mul] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exfalso
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact (inv_pos.mpr this).ne' h1
  · exact h1

theorem integrable (a : ℂ) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖circleMap 0 1 θ - a‖) MeasureTheory.volume 0
      (2 * Real.pi) :=
  (circleIntegrable_log_norm_sub_const 1 : CircleIntegrable (fun x => Real.log ‖x - a‖) 0 1)

theorem main_proof (r α p : ℝ) (hr : |r| < 1) (hp : |p| < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), OMA.S_mo_353110.f r α p θ = 0 := by
  obtain ⟨z, hzn, hzre, hzim⟩ : ∃ z : ℂ, ‖z‖ < 1 ∧ z.re = r * Real.cos α ∧
      z.im = r * Real.sin α := by
    refine ⟨r * exp (α * I), ?_, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
      exact hr
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((z + p * (starRingEnd ℂ) z) ^ 2 - 4 * (p : ℂ)) (n := 2) (by norm_num)
  obtain ⟨u₁, u₂, hfac⟩ : ∃ u₁ u₂ : ℂ, ∀ u : ℂ,
      u ^ 2 - (z + p * (starRingEnd ℂ) z) * u + p = (u - u₁) * (u - u₂) :=
    ⟨((z + p * (starRingEnd ℂ) z) + s) / 2, ((z + p * (starRingEnd ℂ) z) - s) / 2,
      fun u => by linear_combination (1 / 4 : ℂ) * hs⟩
  have hu₁ : ‖u₁‖ < 1 := root_bound z u₁ p hzn hp (by rw [hfac]; simp)
  have hu₂ : ‖u₂‖ < 1 := root_bound z u₂ p hzn hp (by rw [hfac]; simp)
  have hpt : ∀ θ : ℝ, OMA.S_mo_353110.f r α p θ =
      2 * Real.log ‖circleMap 0 1 θ - u₁‖ + 2 * Real.log ‖circleMap 0 1 θ - u₂‖ := by
    intro θ
    have hu : ‖circleMap 0 1 θ‖ = 1 := by simp
    have hre : (circleMap 0 1 θ).re = Real.cos θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_re]
    have him : (circleMap 0 1 θ).im = Real.sin θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_im]
    generalize circleMap 0 1 θ = u at hu hre him ⊢
    have h1 : ‖u - u₁‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro h
      rw [h] at hu
      linarith
    have h2 : ‖u - u₂‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro h
      rw [h] at hu
      linarith
    have hc : u * (starRingEnd ℂ) u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      simp
    have hprod : ‖u - u₁‖ * ‖u - u₂‖ =
        ‖u - (z + p * (starRingEnd ℂ) z) + p * (starRingEnd ℂ) u‖ := by
      rw [← norm_mul, ← hfac]
      have : u ^ 2 - (z + p * (starRingEnd ℂ) z) * u + p =
          u * (u - (z + p * (starRingEnd ℂ) z) + p * (starRingEnd ℂ) u) := by
        linear_combination (-(p : ℂ)) * hc
      rw [this, norm_mul, hu, one_mul]
    have harg : (r * Real.sin α - Real.sin θ) ^ 2 * (1 - p) ^ 2 +
        (r * Real.cos α - Real.cos θ) ^ 2 * (1 + p) ^ 2 =
        ‖u - (z + p * (starRingEnd ℂ) z) + p * (starRingEnd ℂ) u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        hre, him, hzre, hzim]
      ring
    unfold OMA.S_mo_353110.f
    rw [harg, ← hprod, mul_pow, Real.log_mul (pow_ne_zero 2 h1) (pow_ne_zero 2 h2),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hfun : (fun θ : ℝ => OMA.S_mo_353110.f r α p θ) = fun θ : ℝ =>
      2 * Real.log ‖circleMap 0 1 θ - u₁‖ + 2 * Real.log ‖circleMap 0 1 θ - u₂‖ := funext hpt
  rw [hfun, intervalIntegral.integral_add ((integrable u₁).const_mul 2)
    ((integrable u₂).const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_zero u₁ hu₁, integral_zero u₂ hu₂]
  simp

end OMA.P353110

theorem OMA.solution : type_of% @OMA.S_mo_353110.main := by
  intro r α p hr hp
  exact OMA.P353110.main_proof r α p hr hp
