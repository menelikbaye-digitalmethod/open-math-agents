import OMAStatements.S_mo_317021
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro c b f hc _hmeas hint heq t ht
  set k : ℝ → ℝ := fun s => Real.exp (-b * s) * f s with hk
  set g : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, k s with hg
  set φ : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, Real.exp (b * s) with hφ
  set ψ : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, Real.exp (-b * s) with hψ
  have cφ : Continuous (fun s : ℝ => Real.exp (b * s)) := by fun_prop
  have cψ : Continuous (fun s : ℝ => Real.exp (-b * s)) := by fun_prop
  have dφ : ∀ x, HasDerivAt φ (Real.exp (b * x)) x := fun x =>
    (cφ.integral_hasStrictDerivAt 0 x).hasDerivAt
  have dψ : ∀ x, HasDerivAt ψ (Real.exp (-b * x)) x := fun x =>
    (cψ.integral_hasStrictDerivAt 0 x).hasDerivAt
  have φpos : ∀ x : ℝ, 0 < x → 0 < φ x := fun x hx =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (cφ.intervalIntegrable _ _)
      (fun _ _ => Real.exp_pos _) hx
  have ψpos : ∀ x : ℝ, 0 < x → 0 < ψ x := fun x hx =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (cψ.intervalIntegrable _ _)
      (fun _ _ => Real.exp_pos _) hx
  have φψ : ∀ x, φ x = Real.exp (b * x) * ψ x := by
    intro x
    simp only [hφ, hψ]
    rw [← intervalIntegral.integral_const_mul]
    have : ∀ s, Real.exp (b * x) * Real.exp (-b * s) = Real.exp (b * (x - s)) := by
      intro s; rw [← Real.exp_add]; ring_nf
    simp_rw [this]
    rw [intervalIntegral.integral_comp_sub_left (fun s => Real.exp (b * s)) x]
    simp
  have kI : IntervalIntegrable k volume 0 1 := by
    have := hint.continuousOn_mul (g := fun s => Real.exp (-b * s)) cψ.continuousOn
    simpa [hk] using this
  have E : ∀ x ∈ Ioc (0:ℝ) 1, f x * φ x + Real.exp (b * x) * g x = 0 := by
    intro x hx
    have h := heq x hx
    rw [intervalIntegral.integral_const_mul] at h
    have h2 : (∫ s in (0:ℝ)..x, c * Real.exp (b * (x - s)) * f s)
        = c * Real.exp (b * x) * g x := by
      simp only [hg, hk]
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      ext s
      have : Real.exp (b * (x - s)) = Real.exp (b * x) * Real.exp (-b * s) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    rw [h2] at h
    have : c * (f x * φ x + Real.exp (b * x) * g x) = 0 := by
      simp only [hφ]; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · exact h
  have gcont : ContinuousOn g (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0:ℝ)) (b := 1)
      (f := k) ?_
    · simpa [uIcc_of_le zero_le_one] using this
    · rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp kI
  have fcont : ContinuousOn f (Ioo 0 1) := by
    have h1 : ContinuousOn (fun x => -(Real.exp (b * x) * g x) / φ x) (Ioo 0 1) := by
      apply ContinuousOn.div
      · exact ((cφ.continuousOn).mul (gcont.mono Ioo_subset_Icc_self)).neg
      · exact fun x _ => (dφ x).continuousAt.continuousWithinAt
      · intro x hx; exact (φpos x hx.1).ne'
    refine h1.congr ?_
    intro x hx
    have := E x ⟨hx.1, hx.2.le⟩
    have hp := (φpos x hx.1).ne'
    field_simp
    linarith
  have kcont : ContinuousOn k (Ioo 0 1) := cψ.continuousOn.mul fcont
  have dg : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (k x) x := by
    intro x hx
    apply intervalIntegral.integral_hasDerivAt_right
    · apply kI.mono_set
      rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le
    · exact kcont.stronglyMeasurableAtFilter isOpen_Ioo x hx
    · exact kcont.continuousAt (Ioo_mem_nhds hx.1 hx.2)
  set F : ℝ → ℝ := fun x => ψ x * g x with hF
  have dF : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have h := (dψ x).mul (dg x hx)
    have e := E x ⟨hx.1, hx.2.le⟩
    rw [φψ x] at e
    have hpos := Real.exp_pos (b * x)
    have : ψ x * f x = - g x := by
      have : Real.exp (b * x) * (ψ x * f x + g x) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have h' : Real.exp (-b * x) * g x + ψ x * k x = 0 := by
      simp only [hk]
      linear_combination (Real.exp (-b * x)) * this
    rw [h'] at h
    exact h
  have F0 : F 0 = 0 := by simp [hF, hg]
  have Ft : F t = 0 := by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0:ℝ)) ht.1
      (ContinuousOn.mul (fun x _ => (dψ x).continuousAt.continuousWithinAt)
        (gcont.mono (Icc_subset_Icc le_rfl ht.2)))
      (fun x hx => dF x ⟨hx.1, hx.2.trans_le ht.2⟩)
    rw [F0, eq_div_iff (by linarith [ht.1])] at hd'
    linarith
  have gt : g t = 0 := by
    have := (mul_eq_zero.mp Ft)
    rcases this with h | h
    · exact absurd h (ψpos t ht.1).ne'
    · exact h
  have e := E t ht
  rw [gt, mul_zero, add_zero] at e
  rcases mul_eq_zero.mp e with h | h
  · exact h
  · exact absurd h (φpos t ht.1).ne'

