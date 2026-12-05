import OMAStatements.S_mo_349191
import Mathlib

open MeasureTheory Set Real

private theorem keyPow (n : ℕ) (x : ℝ) (hx : 0 < x) :
    x * (x ^ 2 / 2) ^ ((n:ℝ) + 1 / 2 - 1) = x ^ (2 * n) * ((2:ℝ) ^ n)⁻¹ * Real.sqrt 2 := by
  have h2 : (0:ℝ) < x ^ 2 / 2 := by positivity
  rw [show (n:ℝ) + 1 / 2 - 1 = (n:ℝ) - 1 / 2 by ring, Real.rpow_sub h2, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx.le]
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_pow, pow_mul]
  field_simp

private theorem imageSq (η : ℝ) (hη : 0 < η) :
    (fun x : ℝ => x ^ 2 / 2) '' Ioo 0 η = Ioo 0 (η ^ 2 / 2) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx0, hxη⟩, rfl⟩
    refine ⟨by positivity, ?_⟩
    have : x ^ 2 < η ^ 2 := by nlinarith
    linarith
  · rintro ⟨hy0, hyz⟩
    refine ⟨Real.sqrt (2 * y), ⟨by positivity, ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' hη]; linarith
    · show Real.sqrt (2 * y) ^ 2 / 2 = y
      rw [Real.sq_sqrt (by linarith)]; ring

theorem OMA.solution : type_of% @OMA.S_mo_349191.main := by
  intro η hη n
  set s : ℝ := (n:ℝ) + 1 / 2 with hsdef
  set z : ℝ := η ^ 2 / 2 with hzdef
  have hs : 0 < s := by positivity
  have hz : 0 ≤ z := by positivity
  set g : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (s - 1) with hg
  have gint : IntegrableOn g (Ioi 0) := Real.GammaIntegral_convergent hs
  -- Gamma minus upper Gamma is the lower integral
  have hlow : Real.Gamma s - OMA.S_mo_349191.upperGamma s z = ∫ t in Ioc 0 z, g t := by
    rw [Real.Gamma_eq_integral hs, OMA.S_mo_349191.upperGamma, ← Ioc_union_Ioi_eq_Ioi hz,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (gint.mono_set Ioc_subset_Ioi_self) (gint.mono_set (Ioi_subset_Ioi hz))]
    ring
  -- change of variables
  set f : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / 2) * x ^ (2 * n) with hf
  have fcont : Continuous f := by fun_prop
  have hcov : ∫ t in Ioo 0 z, g t = ∫ x in Ioo 0 η, |x| • g (x ^ 2 / 2) := by
    rw [← imageSq η hη]
    refine integral_image_eq_integral_abs_deriv_smul (f' := fun x => x) measurableSet_Ioo (fun x _ => ?_) ?_ g
    · have := ((hasDerivAt_pow 2 x).div_const 2).hasDerivWithinAt (s := Ioo 0 η)
      exact this.congr_deriv (by norm_num)
    · intro a ha b hb hab
      have h' : a ^ 2 = b ^ 2 := by simpa using hab
      exact (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).mp h'
  have hpt : ∀ x ∈ Ioo 0 η, |x| • g (x ^ 2 / 2) = f x * (((2:ℝ) ^ n)⁻¹ * Real.sqrt 2) := by
    intro x hx
    rw [abs_of_pos hx.1, smul_eq_mul, hg, hf]
    simp only
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring]
    calc x * (Real.exp (-(x ^ 2 / 2)) * (x ^ 2 / 2) ^ (s - 1))
        = Real.exp (-(x ^ 2 / 2)) * (x * (x ^ 2 / 2) ^ ((n:ℝ) + 1 / 2 - 1)) := by
          rw [hsdef]; ring
      _ = _ := by rw [keyPow n x hx.1]; ring
  have hhalf : ∫ x in (0:ℝ)..η, f x = (2:ℝ) ^ n / Real.sqrt 2 * ∫ t in Ioc 0 z, g t := by
    rw [intervalIntegral.integral_of_le hη.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, hcov, setIntegral_congr_fun measurableSet_Ioo hpt,
      integral_mul_const]
    have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
    field_simp
  have heven : ∫ x in -η..η, f x = 2 * ∫ x in (0:ℝ)..η, f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (fcont.intervalIntegrable _ _) (fcont.intervalIntegrable _ _)]
    have : ∫ x in -η..0, f x = ∫ x in (0:ℝ)..η, f x := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := η) f
      rw [neg_zero] at h
      rw [← h]
      congr 1
      ext x
      simp only [hf]
      rw [neg_sq, pow_mul, pow_mul, neg_sq]
    rw [this]; ring
  unfold OMA.S_mo_349191.gaussianMoment
  rw [← hf, heven, hhalf, hlow]
  have h1 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2p : (0:ℝ) < Real.sqrt 2 := by positivity
  have hpp : (0:ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [h1]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
