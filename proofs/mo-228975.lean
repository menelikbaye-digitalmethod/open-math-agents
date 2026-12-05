import OMAStatements.S_mo_228975

-- Problem: mo-228975 (statement written in this run, statements/mo-228975.lean)
-- Credit: @julianibarz

open Set Function MeasureTheory OMA.S_mo_228975
open scoped ContDiff

namespace CircleDensityRecovery

theorem density_hits (p : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (hp : Density p)
    (hw : Transports p w) (a : ℝ) : ∃ t ≥ 0, p t a ≠ 0 := by
  by_contra! hz
  have hab : a ≤ a + 1 := by linarith
  have hc : Continuous w := hw.1.continuous
  obtain ⟨z, _, hzmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, le_rfl, hab⟩ hc.continuousOn
  have hm : 0 < w z := hw.2.2.1 z
  have hmass (t : ℝ) (ht : 0 ≤ t) : (∫ x in a..a + 1, p t x) = 1 := by
    rw [(hp t ht).2.1.intervalIntegral_add_eq a 0, zero_add]
    exact (hp t ht).2.2.2
  let M (t : ℝ) : ℝ := ∫ x in a..a + 1, (x - a) * p t x
  have hM (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt M (∫ x in a..a + 1, w x * p t x) (Ici 0) t := by
    have hza : p t (a + 1) = 0 := ((hp t ht).2.1 a).trans (hz t ht)
    have hd : ∀ x : ℝ, deriv (fun y : ℝ => y - a) x = 1 := fun x =>
      ((hasDerivAt_id x).sub_const a).deriv
    simpa only [M, hz t ht, hza, mul_zero, sub_self, hd, one_mul, zero_add] using
      hw.2.2.2 t ht a (a + 1) (fun x => x - a) (contDiff_id.sub contDiff_const)
  have hbound (t : ℝ) (ht : 0 ≤ t) : M t ≤ 1 := by
    have hpcont := (hp t ht).1
    rw [← hmass t ht]
    exact intervalIntegral.integral_mono_on hab
      (((continuous_id.sub continuous_const).mul hpcont).intervalIntegrable a (a + 1))
      (hpcont.intervalIntegrable a (a + 1))
      (fun x hx => mul_le_of_le_one_left ((hp t ht).2.2.1 x) (by linarith [hx.2]))
  have hM0 : 0 ≤ M 0 :=
    intervalIntegral.integral_nonneg hab fun x hx =>
      mul_nonneg (sub_nonneg.mpr hx.1) ((hp 0 le_rfl).2.2.1 x)
  have hlower (t : ℝ) (ht : 0 ≤ t) : w z ≤ ∫ x in a..a + 1, w x * p t x := by
    have hpcont := (hp t ht).1
    calc
      w z = ∫ x in a..a + 1, w z * p t x := by
        rw [intervalIntegral.integral_const_mul, hmass t ht, mul_one]
      _ ≤ ∫ x in a..a + 1, w x * p t x :=
        intervalIntegral.integral_mono_on hab
          ((continuous_const.mul hpcont).intervalIntegrable a (a + 1))
          ((hc.mul hpcont).intervalIntegrable a (a + 1))
          (fun x hx => mul_le_mul_of_nonneg_right (hzmin hx) ((hp t ht).2.2.1 x))
  have hMcont : ContinuousOn M (Ici 0) :=
    fun t ht => (hM t ht).continuousWithinAt
  have hMat (t : ℝ) (ht : t ∈ interior (Ici (0 : ℝ))) :
      HasDerivAt M (∫ x in a..a + 1, w x * p t x) t :=
    (hM t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  let T : ℝ := 2 / w z
  have hT : 0 ≤ T := div_nonneg (by norm_num) hm.le
  have hgrowth := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hMcont
    (fun t ht => (hMat t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hMat t ht).deriv ▸ hlower t (interior_subset ht))
    0 self_mem_Ici T (show T ∈ Ici 0 from hT) hT
  have hprod : w z * T = 2 := by
    dsimp [T]
    field_simp
  rw [sub_zero, hprod] at hgrowth
  linarith [hbound T hT]

theorem flux_difference {p : ℝ → ℝ → ℝ} {v w : ℝ → ℝ}
    (hv : Transports p v) (hw : Transports p w) (t : ℝ) (ht : 0 ≤ t) (a b : ℝ) :
    (v a - w a) * p t a = (v b - w b) * p t b := by
  have h := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffOn_Ici 0 t ht)
    (hv.2.2.2 t ht a b (fun _ => 1) contDiff_const)
    (hw.2.2.2 t ht a b (fun _ => 1) contDiff_const)
  simp only [deriv_const, one_mul, zero_mul, intervalIntegral.integral_zero, add_zero] at h
  rw [sub_mul, sub_mul]
  linarith

theorem stationary_of_distinct {p : ℝ → ℝ → ℝ} {v w : ℝ → ℝ}
    (hp : Density p) (hv : Transports p v) (hw : Transports p w) (hvw : v ≠ w)
    (hhit : ∀ a, ∃ t ≥ 0, p t a ≠ 0) : Stationary p := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ w a := by
    by_contra! h
    exact hvw (funext h)
  obtain ⟨s, hs, hsa⟩ := hhit a
  have hne (x : ℝ) : v x ≠ w x := by
    intro hx
    have hh := flux_difference hv hw s hs a x
    rw [hx, sub_self, zero_mul] at hh
    exact (mul_ne_zero (sub_ne_zero.mpr ha) hsa) hh
  intro t ht
  funext x
  have hprod (y : ℝ) : p t y * p 0 x = p 0 y * p t x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hne y))
    linear_combination p 0 x * flux_difference hv hw t ht y x -
      p t x * flux_difference hv hw 0 le_rfl y x
  have hi : (∫ y in (0 : ℝ)..1, p t y * p 0 x) = ∫ y in (0 : ℝ)..1, p 0 y * p t x :=
    intervalIntegral.integral_congr fun y _ => hprod y
  simpa only [intervalIntegral.integral_mul_const, (hp t ht).2.2.2, (hp 0 le_rfl).2.2.2,
    one_mul] using hi.symm

theorem stationary_double_transport {p : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hw : Transports p w) (hs : Stationary p) : Transports p (fun x => 2 * w x) := by
  refine ⟨contDiff_const.mul hw.1, ?_, fun x => mul_pos (by norm_num) (hw.2.2.1 x), ?_⟩
  · intro x
    exact congrArg (fun y => 2 * y) (hw.2.1 x)
  intro t ht a b φ hφ
  have hc : HasDerivWithinAt (fun s => ∫ x in a..b, φ x * p s x) 0 (Ici 0) t := by
    apply (hasDerivWithinAt_const t (Ici 0) (∫ x in a..b, φ x * p 0 x)).congr_of_mem _ ht
    intro s hs'
    rw [hs s hs']
  have hz := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffOn_Ici 0 t ht)
    (hw.2.2.2 t ht a b φ hφ) hc
  have hi : (∫ x in a..b, deriv φ x * (2 * w x) * p t x) =
      2 * ∫ x in a..b, deriv φ x * w x * p t x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hz' : φ a * (2 * w a) * p t a - φ b * (2 * w b) * p t b +
      (∫ x in a..b, deriv φ x * (2 * w x) * p t x) = 0 := by
    rw [hi]
    linear_combination 2 * hz
  simpa only [hz'] using hc

end CircleDensityRecovery

theorem OMA.solution : type_of% @OMA.S_mo_228975.main := by
  intro p w hp hw
  constructor
  · intro hunique hs
    have h := congrFun (hunique _ (CircleDensityRecovery.stationary_double_transport hw hs)) 0
    change 2 * w 0 = w 0 at h
    linarith [hw.2.2.1 0]
  · intro hs v hv
    by_contra hvw
    exact hs (CircleDensityRecovery.stationary_of_distinct hp hv hw hvw
      (CircleDensityRecovery.density_hits p w hp hw))
