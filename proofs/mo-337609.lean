import OMAStatements.S_mo_337609
import Mathlib

private abbrev X337609 : Type := lp (fun _ : ℝ => ℝ) 2

private noncomputable instance instMS337609 : MeasurableSpace X337609 := borel X337609

private instance instBS337609 : BorelSpace X337609 := ⟨rfl⟩

private noncomputable def curve337609 (d : ℝ) (t : ℝ) : X337609 :=
  (1 + t) • (lp.single 2 d (1 : ℝ) : lp (fun _ : ℝ => ℝ) 2)

private lemma curve_cont_337609 (d : ℝ) : Continuous (curve337609 d) := by
  unfold curve337609
  exact (continuous_const.add continuous_id).smul continuous_const

private lemma norm_curve_337609 (d t : ℝ) : ‖curve337609 d t‖ = |1 + t| := by
  unfold curve337609
  rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, Real.norm_eq_abs]

private lemma curve_sep_337609 {d d' : ℝ} (hd : d ≠ d') {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    1 ≤ dist (curve337609 d t) (curve337609 d' s) := by
  rw [dist_eq_norm]
  have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
    (curve337609 d t - curve337609 d' s) d
  have hval : (curve337609 d t - curve337609 d' s) d = 1 + t := by
    unfold curve337609
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℝ => ℝ) 2 d' (1 : ℝ) hd]
    simp
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
  linarith

private noncomputable def mu337609 : MeasureTheory.Measure X337609 :=
  MeasureTheory.Measure.sum fun d : ℝ =>
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).map (curve337609 d)

private lemma mu_apply_337609 {s : Set X337609} (hs : MeasurableSet s) :
    mu337609 s = ∑' d : ℝ, MeasureTheory.volume (curve337609 d ⁻¹' s ∩ Set.Icc (0 : ℝ) 1) := by
  unfold mu337609
  rw [MeasureTheory.Measure.sum_apply _ hs]
  congr 1
  funext d
  rw [MeasureTheory.Measure.map_apply (curve_cont_337609 d).measurable hs,
    MeasureTheory.Measure.restrict_apply ((curve_cont_337609 d).measurable hs)]

private lemma mu_lf_337609 : MeasureTheory.IsLocallyFiniteMeasure mu337609 := by
  refine ⟨fun x => ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), ?_⟩⟩
  have hsingle : ∃ d₀ : ℝ, ∀ d, d ≠ d₀ →
      MeasureTheory.volume (curve337609 d ⁻¹' Metric.ball x (1 / 2) ∩ Set.Icc (0 : ℝ) 1) = 0 := by
    by_cases hex : ∃ d₀ t₀, t₀ ∈ Set.Icc (0 : ℝ) 1 ∧ curve337609 d₀ t₀ ∈ Metric.ball x (1 / 2)
    · obtain ⟨d₀, t₀, ht₀, hmem₀⟩ := hex
      refine ⟨d₀, fun d hd => ?_⟩
      have hempty : curve337609 d ⁻¹' Metric.ball x (1 / 2) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro t ⟨htB, htI⟩
        have ha : dist (curve337609 d t) x < 1 / 2 := htB
        have hb : dist (curve337609 d₀ t₀) x < 1 / 2 := hmem₀
        have h1 : dist (curve337609 d t) (curve337609 d₀ t₀) ≤
            dist (curve337609 d t) x + dist (curve337609 d₀ t₀) x := dist_triangle_right _ _ _
        have h2 := curve_sep_337609 hd htI.1 t₀
        linarith
      rw [hempty]
      exact MeasureTheory.measure_empty
    · refine ⟨0, fun d _ => ?_⟩
      have hempty : curve337609 d ⁻¹' Metric.ball x (1 / 2) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro t ⟨htB, htI⟩
        exact hex ⟨d, t, htI, htB⟩
      rw [hempty]
      exact MeasureTheory.measure_empty
  obtain ⟨d₀, hd₀⟩ := hsingle
  rw [mu_apply_337609 Metric.isOpen_ball.measurableSet, tsum_eq_single d₀ hd₀]
  calc MeasureTheory.volume (curve337609 d₀ ⁻¹' Metric.ball x (1 / 2) ∩ Set.Icc (0 : ℝ) 1)
      ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
        MeasureTheory.measure_mono Set.inter_subset_right
    _ < ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top

private lemma mu_ball_337609 : mu337609 (Metric.closedBall (0 : X337609) 1) = 0 := by
  rw [mu_apply_337609 Metric.isClosed_closedBall.measurableSet, ENNReal.tsum_eq_zero]
  intro d
  refine MeasureTheory.measure_mono_null (t := {(0 : ℝ)}) ?_ Real.volume_singleton
  rintro t ⟨htB, htI⟩
  have h1 : ‖curve337609 d t‖ ≤ 1 := by
    have h2 : dist (curve337609 d t) 0 ≤ 1 := htB
    rwa [dist_zero_right] at h2
  rw [norm_curve_337609, abs_of_nonneg (by linarith [htI.1])] at h1
  have ht : t = 0 := le_antisymm (by linarith) htI.1
  exact ht

private lemma mu_open_337609 {U : Set X337609} (hU : IsOpen U)
    (hAU : Metric.closedBall (0 : X337609) 1 ⊆ U) : mu337609 U = ⊤ := by
  by_contra hne
  rw [mu_apply_337609 hU.measurableSet] at hne
  have hcount := Summable.countable_support_ennreal hne
  have hsupp : Function.support
      (fun d : ℝ => MeasureTheory.volume (curve337609 d ⁻¹' U ∩ Set.Icc (0 : ℝ) 1)) =
      Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro d
    rw [Function.mem_support]
    have h0 : curve337609 d 0 ∈ U := by
      apply hAU
      rw [Metric.mem_closedBall, dist_zero_right, norm_curve_337609]
      norm_num
    have hopen : IsOpen (curve337609 d ⁻¹' U) := hU.preimage (curve_cont_337609 d)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hsub : Set.Ioo (0 : ℝ) (min ε 1) ⊆ curve337609 d ⁻¹' U ∩ Set.Icc (0 : ℝ) 1 := by
      rintro t ⟨ht0, ht1⟩
      refine ⟨hball ?_, ht0.le, (ht1.trans_le (min_le_right _ _)).le⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact ht1.trans_le (min_le_left _ _)
    have hpos : 0 < MeasureTheory.volume (Set.Ioo (0 : ℝ) (min ε 1)) := by
      rw [Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.mpr (lt_min hε one_pos)
    exact (hpos.trans_le (MeasureTheory.measure_mono hsub)).ne'
  rw [hsupp] at hcount
  exact Set.not_countable_univ hcount

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337609.main) := by
  intro h
  have hlf := mu_lf_337609
  have hreg := (h X337609 mu337609).1
  have hA : MeasurableSet (Metric.closedBall (0 : X337609) 1) :=
    Metric.isClosed_closedBall.measurableSet
  obtain ⟨U, hAU, hU, hμU⟩ := hreg.outerRegular hA 1 (by rw [mu_ball_337609]; exact zero_lt_one)
  rw [mu_open_337609 hU hAU] at hμU
  exact absurd hμU (not_lt.mpr le_top)
