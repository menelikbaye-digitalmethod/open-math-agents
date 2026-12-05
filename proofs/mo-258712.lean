import OMAStatements.S_mo_258712
import Mathlib

namespace MO258712

open MeasureTheory

abbrev E := EuclideanSpace ℝ (Fin 2)

theorem finrank_E : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin

/-- Translating and rescaling: `∫ h (R⁻¹ • (x - a)) = R² ∫ h`. -/
theorem integral_affine (h : E → ℝ) (R : ℝ) (hR : 0 < R) (a : E) :
    ∫ x, h (R⁻¹ • (x - a)) = R ^ 2 * ∫ x, h x := by
  rw [integral_sub_right_eq_self (fun y => h (R⁻¹ • y)) a,
    Measure.integral_comp_inv_smul_of_nonneg volume h hR.le, finrank_E, smul_eq_mul]

theorem disproof : ¬ (type_of% @OMA.S_mo_258712.main) := by
  rintro ⟨C, hC, hmain⟩
  let f : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  have hf1 : f 0 = 1 := f.one_of_mem_closedBall (by simp [f])
  have hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    ((f.contDiff (n := 1)).differentiable (by norm_num) y).hasFDerivAt
  set A0 := ∫ y, ‖fderiv ℝ f y‖ ^ 2 with hA0
  set P := ∫ y, f y ^ 2 with hP
  set K := ∫ y, f y ^ 6 with hK
  have hKpos : 0 < K :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f.continuous.pow 6)
      (f.hasCompactSupport.mono (fun y hy h0 => hy (by simp [h0]))) (fun y => by positivity) (x := 0) (by simp [hf1])
  -- the bound for every R ≥ 1
  have key : ∀ R : ℝ, 1 ≤ R → C * (R ^ 2 * K) ^ (1 / 3 : ℝ) ≤ A0 + P := by
    intro R hR
    have hR0 : 0 < R := by linarith
    let e : E := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    let a : E := (R ^ 2 + 2 * R) • e
    have ha : ‖a‖ = R ^ 2 + 2 * R := by
      simp only [a, norm_smul, he, mul_one, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    let w : E → ℝ := fun x => f (R⁻¹ • (x - a))
    have hwsm : ContDiff ℝ (⊤ : ℕ∞) w :=
      f.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul R⁻¹)
    have hwsupp : ∀ x, w x ≠ 0 → ‖x - a‖ < 2 * R := by
      intro x hx
      have : R⁻¹ • (x - a) ∈ Function.support f := hx
      rw [f.support_eq] at this
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hR0, f] at this
      rw [inv_mul_lt_iff₀ hR0] at this
      linarith
    have hwc : HasCompactSupport w := by
      refine HasCompactSupport.intro (isCompact_closedBall a (2 * R)) (fun x hx => ?_)
      by_contra hne
      apply hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hwsupp x hne).le
    have h := hmain w hwsm hwc
    -- gradient term
    have hgrad : ∀ x, ‖fderiv ℝ w x‖ ^ 2 = R⁻¹ ^ 2 * ‖fderiv ℝ f (R⁻¹ • (x - a))‖ ^ 2 := by
      intro x
      have hg : HasFDerivAt (fun x : E => R⁻¹ • (x - a)) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
        ((hasFDerivAt_id x).sub_const a).const_smul R⁻¹
      have hw : fderiv ℝ w x =
          (fderiv ℝ f (R⁻¹ • (x - a))).comp (R⁻¹ • ContinuousLinearMap.id ℝ E) :=
        ((hfd _).comp x hg).fderiv
      rw [hw, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, mul_pow]
    have hI1 : ∫ x, ‖fderiv ℝ w x‖ ^ 2 = A0 := by
      simp_rw [hgrad]
      rw [integral_const_mul, integral_affine (fun y => ‖fderiv ℝ f y‖ ^ 2) R hR0 a, ← hA0]
      field_simp
    have hI6 : ∫ x, w x ^ 6 = R ^ 2 * K := integral_affine (fun y => f y ^ 6) R hR0 a
    have hI2 : ∫ x, w x ^ 2 / (1 + ‖x‖ ^ 2) ≤ P := by
      have hle : ∀ x, w x ^ 2 / (1 + ‖x‖ ^ 2) ≤ R⁻¹ ^ 2 * f (R⁻¹ • (x - a)) ^ 2 := by
        intro x
        by_cases hx : w x = 0
        · simp only [w] at hx ⊢; rw [hx]; simp
        · have h1 := hwsupp x hx
          have h2 : R ^ 2 ≤ ‖x‖ := by
            have := norm_sub_norm_le a x
            rw [norm_sub_rev] at h1
            have := norm_sub_rev a x
            nlinarith [norm_sub_norm_le a x, ha]
          have h3 : R ^ 2 ≤ 1 + ‖x‖ ^ 2 := by nlinarith
          rw [div_le_iff₀ (by positivity), inv_pow]
          have hw2 : 0 ≤ w x ^ 2 := sq_nonneg _
          calc w x ^ 2 = (R ^ 2)⁻¹ * f (R⁻¹ • (x - a)) ^ 2 * R ^ 2 := by
                simp only [w]; field_simp
            _ ≤ (R ^ 2)⁻¹ * f (R⁻¹ • (x - a)) ^ 2 * (1 + ‖x‖ ^ 2) := by gcongr
      have hint : Integrable (fun x => R⁻¹ ^ 2 * f (R⁻¹ • (x - a)) ^ 2) :=
        ((hwsm.continuous.pow 2).const_mul _).integrable_of_hasCompactSupport
          (hwc.mono (fun y hy h0 => hy (by simp [w] at h0 ⊢; simp [h0])))
      calc ∫ x, w x ^ 2 / (1 + ‖x‖ ^ 2) ≤ ∫ x, R⁻¹ ^ 2 * f (R⁻¹ • (x - a)) ^ 2 :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) hint
              (Filter.Eventually.of_forall hle)
        _ = P := by
            rw [integral_const_mul, integral_affine (fun y => f y ^ 2) R hR0 a, ← hP]
            field_simp
    rw [hI1, hI6] at h
    linarith
  -- choose R = t³ with t large
  set M := (A0 + P) / (C * K ^ (1 / 3 : ℝ)) with hM
  have hK3 : 0 < K ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hKpos _
  set t : ℝ := max 1 (M + 1) with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  have htM : M < t := by have := le_max_right 1 (M + 1); linarith
  have hk := key (t ^ 3) (one_le_pow₀ ht1)
  have hpow : (t ^ 3) ^ 2 * K = (t ^ 2) ^ 3 * K := by ring
  rw [hpow, Real.mul_rpow (by positivity) hKpos.le] at hk
  have h3 : ((t ^ 2) ^ 3) ^ (1 / 3 : ℝ) = t ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h3] at hk
  have hMeq : A0 + P = M * (C * K ^ (1 / 3 : ℝ)) := by
    rw [hM]; field_simp
  have htt : t ≤ t ^ 2 := by nlinarith
  have : M * (C * K ^ (1 / 3 : ℝ)) < t ^ 2 * (C * K ^ (1 / 3 : ℝ)) := by
    apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
  nlinarith

end MO258712

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258712.main) := MO258712.disproof
