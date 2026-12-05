import OMAStatements.S_mo_41792

open MeasureTheory Set Filter OMA.S_mo_41792
open scoped Topology

noncomputable def uniformBox (a : ℝ) : ℝ → ℝ :=
  (Icc a (a + 1)).indicator fun _ => 1

theorem integrableUniformBoxMoment (a : ℝ) (k : ℕ) :
    Integrable (fun x => x ^ k * uniformBox a x) := by
  have hi : IntegrableOn (fun x : ℝ => x ^ k) (Icc a (a + 1)) :=
    (continuous_id.pow k).integrableOn_Icc
  have heq : (fun x => x ^ k * uniformBox a x) =
      (Icc a (a + 1)).indicator (fun x => x ^ k) := by
    funext x
    by_cases hx : x ∈ Icc a (a + 1) <;> simp [uniformBox, hx]
  rw [heq]
  exact hi.integrable_indicator measurableSet_Icc

theorem uniformBoxDensity (a : ℝ) (ha : 0 ≤ a) : Density (uniformBox a) := by
  refine ⟨fun x => ?_, fun x hx => ?_, ?_, ?_, ?_, integrableUniformBoxMoment a 2⟩
  · by_cases hx : x ∈ Icc a (a + 1) <;> simp [uniformBox, hx]
  · have hx' : x ∉ Icc a (a + 1) := fun h => (not_le_of_gt hx) (ha.trans h.1)
    simp [uniformBox, hx']
  · simpa using integrableUniformBoxMoment a 0
  · rw [uniformBox, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
    simp [intervalIntegral.integral_const]
  · simpa using integrableUniformBoxMoment a 1

theorem uniformBoxTransformZero (a : ℝ) (ha : 1 < a) (t : ℝ) (ht : 0 ≤ t) :
    transform (uniformBox 0) (uniformBox a) t = 0 := by
  unfold transform
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro x hx
    rw [uIcc_of_le ht] at hx
    by_cases h : x ∈ Icc a (a + 1)
    · have h' : 2 * t - x ∉ Icc (0 : ℝ) (0 + 1) := fun h' => by
        have h₁ := h.1
        have h₂ := hx.2
        have h₃ := h'.2
        linarith
      change uniformBox 0 (2 * t - x) * uniformBox a x = 0
      rw [show uniformBox 0 (2 * t - x) = 0 from indicator_of_notMem h' _, zero_mul]
    · simp [uniformBox, h]

theorem exponentialRescale (g : ℝ → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (2 * s) * transform exponentialKernel g s = ∫ x in 0..s, Real.exp x * g x := by
  rw [transform, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs] at hx
  have hz : 0 ≤ 2 * s - x := by linarith [hx.2]
  change Real.exp (2 * s) * (exponentialKernel (2 * s - x) * g x) = Real.exp x * g x
  rw [exponentialKernel, if_pos hz, ← mul_assoc, ← Real.exp_add]
  have hx' : 2 * s + -(2 * s - x) = x := by ring
  rw [hx']

theorem OMA.solution : type_of% @OMA.S_mo_41792.main := by
  constructor
  · refine ⟨uniformBox 0, uniformBox 2, uniformBox 4,
      uniformBoxDensity 0 (by norm_num), uniformBoxDensity 2 (by norm_num),
      uniformBoxDensity 4 (by norm_num), ?_, ?_⟩
    · intro x hx
      have h : x ∉ Icc (4 : ℝ) (4 + 1) := fun h => by linarith [hx.2, h.1]
      have hx' : x ∈ Icc (2 : ℝ) (2 + 1) := by norm_num; exact hx
      simp [uniformBox, h, hx']
    · intro t ht
      exact ⟨uniformBoxTransformZero 2 (by norm_num) t ht,
        uniformBoxTransformZero 4 (by norm_num) t ht⟩
  · intro g hg t ht
    have hc : Continuous (fun x => Real.exp x * g x) := Real.continuous_exp.mul hg
    have hderiv := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    exact hderiv.congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs => exponentialRescale g s hs.le)
