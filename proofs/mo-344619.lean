import OMAStatements.S_mo_344619
import Mathlib

namespace OMA344619

open MeasureTheory ProbabilityTheory Set OMA.S_mo_344619
open scoped ENNReal RealInnerProductSpace

theorem inner_eq (x y : ℝ) : ⟪x, y⟫ = x * y := by
  simp [mul_comm]

noncomputable def mu (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal p • Measure.dirac (-1) +
    ENNReal.ofReal (1 - 2 * p) • Measure.dirac 0

theorem integ (p : ℝ) (f : ℝ → ℝ) : Integrable f (mu p) := by
  unfold mu
  refine ((Integrable.smul_measure ?_ ENNReal.ofReal_ne_top).add_measure
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)).add_measure
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top) <;>
  exact integrable_dirac enorm_lt_top

theorem intmu (p : ℝ) (hp : 0 ≤ p) (hp2 : 2 * p ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(mu p) = p * f 1 + p * f (-1) + (1 - 2 * p) * f 0 := by
  have i1 : Integrable f (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    Integrable.smul_measure (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top
  have i2 : Integrable f (ENNReal.ofReal p • Measure.dirac (-1 : ℝ)) :=
    Integrable.smul_measure (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top
  have i3 : Integrable f (ENNReal.ofReal (1 - 2 * p) • Measure.dirac (0 : ℝ)) :=
    Integrable.smul_measure (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top
  unfold mu
  rw [integral_add_measure (i1.add_measure i2) i3, integral_add_measure i1 i2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (by linarith)]
  try simp [smul_eq_mul]

theorem mu_apply (p : ℝ) (S : Set ℝ) :
    mu p S = ENNReal.ofReal p * S.indicator 1 1 + ENNReal.ofReal p * S.indicator 1 (-1) +
      ENNReal.ofReal (1 - 2 * p) * S.indicator 1 0 := by
  unfold mu
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]

theorem prob (p : ℝ) (hp : 0 ≤ p) (hp2 : 2 * p ≤ 1) : IsProbabilityMeasure (mu p) := by
  constructor
  rw [mu_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show p + p + (1 - 2 * p) = 1 by ring]
  simp

theorem mem_dual (t : ℝ) : t ∈ dualBall (normSeminorm ℝ ℝ) ↔ |t| ≤ 1 := by
  constructor
  · intro h
    have := h 1 (by simp)
    simpa [inner_eq] using this
  · intro h x hx
    simp only [coe_normSeminorm, Real.norm_eq_abs] at hx
    rw [inner_eq, abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg t]

theorem sv_bdd (z : ℝ) (c : ℝ) (hc : 0 ≤ c) :
    c * |z| ∈ upperBounds ((fun t => ⟪z, t⟫) '' ((fun t : ℝ => c * t) '' dualBall (normSeminorm ℝ ℝ))) := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  rw [mem_dual] at ht
  simp only [inner_eq]
  have h1 : z * (c * t) ≤ |z * (c * t)| := le_abs_self _
  rw [abs_mul, abs_mul, abs_of_nonneg hc] at h1
  nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hc (abs_nonneg z))]

theorem sv_eq (z : ℝ) (c : ℝ) (hc : 0 ≤ c) :
    supportValue ((fun t : ℝ => c * t) '' dualBall (normSeminorm ℝ ℝ)) z = c * |z| := by
  unfold supportValue
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨c * (if 0 ≤ z then 1 else -1), ⟨if 0 ≤ z then 1 else -1, ?_, rfl⟩, ?_⟩
    · rw [mem_dual]; split_ifs <;> simp
    · simp only [inner_eq]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.1 h)]; ring
  · exact sv_bdd z c hc

theorem sv_ge (z : ℝ) (hz : |z| = 1) : 1 ≤ supportValue (dualBall (normSeminorm ℝ ℝ)) z := by
  have h := sv_eq z 1 zero_le_one
  simp only [one_mul, Set.image_id'] at h
  rw [h, hz]

theorem main_neg : ¬ ∃ C : ℝ, 0 < C ∧ BoundWith C := by
  rintro ⟨C, hC, hB⟩
  set K : ℝ := ∫ g, |g| ∂(stdGaussian ℝ) with hK
  have hK0 : 0 ≤ K := integral_nonneg (fun g => abs_nonneg g)
  set m : ℝ := 2 * (C * (K + 1) + C) + 2 with hm
  have hm1 : 1 ≤ m := by nlinarith
  set p : ℝ := Real.exp (-(m ^ 2)) / 2 with hp
  set b : ℝ := Real.exp (-(m ^ 2) / 2) with hb
  have hp0 : 0 < p := by positivity
  have hb0 : 0 < b := by positivity
  have hbp : b * b = 2 * p := by
    rw [hb, hp, ← Real.exp_add]; ring_nf
  have hexp1 : Real.exp (-(m ^ 2)) ≤ 1 / 2 := by
    have : Real.exp (-(m ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hp2 : 2 * p ≤ 1 := by rw [hp]; linarith
  have hp1 : p < 1 := by linarith
  have := prob p hp0.le hp2
  let B : ℝ →L[ℝ] ℝ := b • (1 : ℝ →L[ℝ] ℝ)
  have hBapp : ∀ x, B x = b * x := fun x => by simp [B]
  have hBpos : B.IsPositive := ContinuousLinearMap.isPositive_one.smul_of_nonneg hb0.le
  have hcov : IsCovarianceRoot (mu p) id B := by
    refine ⟨hBpos, fun x y => ?_⟩
    rw [hBapp, hBapp, inner_eq]
    simp only [id, inner_eq]
    rw [intmu p hp0.le hp2]
    linear_combination (x * y) * hbp
  have hmgf : MGFBound (mu p) id := by
    intro lam z
    refine ⟨integ p _, ?_⟩
    rw [intmu p hp0.le hp2]
    simp only [id, inner_eq, Real.norm_eq_abs, sq_abs]
    have hc := Real.cosh_le_exp_half_sq (lam * z)
    rw [Real.cosh_eq] at hc
    have he : 1 ≤ Real.exp (lam ^ 2 * z ^ 2 / 2) := Real.one_le_exp (by positivity)
    have e1 : lam * (1 * z) = lam * z := by ring
    have e2 : lam * (-1 * z) = -(lam * z) := by ring
    have e3 : lam * (0 * z) = 0 := by ring
    rw [e1, e2, e3, Real.exp_zero]
    rw [show (lam * z) ^ 2 / 2 = lam ^ 2 * z ^ 2 / 2 by ring] at hc
    nlinarith
  have hmean : ∫ ω, id ω ∂(mu p) = 0 := by
    rw [intmu p hp0.le hp2]; simp
  have key := hB ℝ ℝ (mu p) id (normSeminorm ℝ ℝ) B
    (fun x hx => by simpa using hx) measurable_id (integ p _) hmean hmgf hcov p hp0 hp1
  -- width
  have hBimg : (B '' dualBall (normSeminorm ℝ ℝ)) =
      (fun t : ℝ => b * t) '' dualBall (normSeminorm ℝ ℝ) := by
    ext y
    simp only [Set.mem_image, hBapp]
  have hwidth : width B (dualBall (normSeminorm ℝ ℝ)) = b * K := by
    unfold width
    rw [hBimg]
    simp_rw [sv_eq _ b hb0.le]
    rw [integral_const_mul]
  have hproj0 : 0 ≤ projectedL2 (mu p) id (dualBall (normSeminorm ℝ ℝ)) := by
    unfold projectedL2
    apply Real.sSup_nonneg
    rintro _ ⟨t, _, rfl⟩
    exact Real.sqrt_nonneg _
  have hproj : projectedL2 (mu p) id (dualBall (normSeminorm ℝ ℝ)) ≤ b := by
    unfold projectedL2
    apply csSup_le
    · exact ⟨_, ⟨0, by rw [mem_dual]; simp, rfl⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [mem_dual] at ht
      rw [Real.sqrt_le_left hb0.le, intmu p hp0.le hp2]
      simp only [id, inner_eq]
      have : t ^ 2 ≤ 1 := by
        have := abs_le.1 ht
        nlinarith
      nlinarith [hbp]
  have hlog : Real.sqrt (Real.log (1 / p)) ≤ m + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : Real.log (1 / p) = Real.log 2 + m ^ 2 := by
      rw [hp, one_div, inv_div, Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [this]
    have := Real.log_two_lt_d9
    nlinarith
  have hexpb : b * (K + m + 1) * C < 1 := by
    -- exp (m^2/2) ≥ 1 + m^2/2
    have h1 : 1 + m ^ 2 / 2 ≤ Real.exp (m ^ 2 / 2) := by
      have := Real.add_one_le_exp (m ^ 2 / 2); linarith
    have hbinv : b * Real.exp (m ^ 2 / 2) = 1 := by
      rw [hb, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have e : m ^ 2 / 2 = m * (C * (K + 1) + C + 1) := by rw [hm]; ring
    have f : C * (K + 1) ≤ m * (C * (K + 1)) := by
      have : 0 ≤ C * (K + 1) := by positivity
      nlinarith
    have h2 : C * (K + m + 1) < 1 + m ^ 2 / 2 := by
      rw [e]
      nlinarith
    have h3 : C * (K + m + 1) < Real.exp (m ^ 2 / 2) := lt_of_lt_of_le h2 h1
    have := mul_lt_mul_of_pos_left h3 hb0
    nlinarith
  have hthr : C * (width B (dualBall (normSeminorm ℝ ℝ)) +
      Real.sqrt (Real.log (1 / p)) * projectedL2 (mu p) id (dualBall (normSeminorm ℝ ℝ))) < 1 := by
    rw [hwidth]
    have h1 : Real.sqrt (Real.log (1 / p)) * projectedL2 (mu p) id (dualBall (normSeminorm ℝ ℝ))
        ≤ (m + 1) * b :=
      mul_le_mul hlog hproj hproj0 (by linarith)
    nlinarith
  set S := {ω : ℝ | supportValue (dualBall (normSeminorm ℝ ℝ)) (id ω) ≤
      C * (width B (dualBall (normSeminorm ℝ ℝ)) + Real.sqrt (Real.log (1 / p)) *
        projectedL2 (mu p) id (dualBall (normSeminorm ℝ ℝ)))} with hS
  have n1 : (1 : ℝ) ∉ S := by
    intro h
    have := sv_ge 1 (by simp)
    simp only [hS, Set.mem_ofPred_eq, id] at h
    linarith
  have n2 : (-1 : ℝ) ∉ S := by
    intro h
    have := sv_ge (-1) (by simp)
    simp only [hS, Set.mem_ofPred_eq, id] at h
    linarith
  rw [mu_apply, Set.indicator_of_notMem n1, Set.indicator_of_notMem n2] at key
  have hle : S.indicator (1 : ℝ → ℝ≥0∞) 0 ≤ 1 := by
    by_cases h0 : (0 : ℝ) ∈ S
    · rw [Set.indicator_of_mem h0]; simp
    · rw [Set.indicator_of_notMem h0]; simp
  have : ENNReal.ofReal (1 - p) ≤ ENNReal.ofReal (1 - 2 * p) := by
    calc ENNReal.ofReal (1 - p) ≤ _ := key
      _ = ENNReal.ofReal (1 - 2 * p) * S.indicator 1 0 := by simp
      _ ≤ ENNReal.ofReal (1 - 2 * p) * 1 := by gcongr
      _ = _ := mul_one _
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
  linarith

end OMA344619

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344619.main) := OMA344619.main_neg
