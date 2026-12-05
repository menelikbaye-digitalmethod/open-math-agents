import OMAStatements.S_mo_401707
import Mathlib

namespace OMA.Aux_mo_401707
open MeasureTheory MeasureTheory.Measure Set Filter Topology

abbrev E := EuclideanSpace ℝ (Fin 2)

lemma two_le_hausdorff_sphere :
    ENNReal.ofReal 2 ≤ μH[1] (Metric.sphere (0 : E) 1) := by
  let p : E → ℝ := fun x => x 0
  have hp : LipschitzWith 1 p := by
    refine LipschitzWith.mk_one fun x y => ?_
    have := PiLp.norm_apply_le (x - y) 0
    simpa [p, Real.dist_eq, dist_eq_norm] using this
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ p '' Metric.sphere (0 : E) 1 := by
    intro c hc
    have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    refine ⟨!₂[c, √(1 - c ^ 2)], ?_, by simp [p]⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sq_sqrt h1]
  have := hp.hausdorffMeasure_image_le (zero_le_one) (Metric.sphere (0 : E) 1)
  rw [hausdorffMeasure_real] at this
  calc ENNReal.ofReal 2 = volume (Set.Icc (-1 : ℝ) 1) := by simp; norm_num
    _ ≤ volume (p '' Metric.sphere (0 : E) 1) := measure_mono hsub
    _ ≤ μH[1] (Metric.sphere (0 : E) 1) := by simpa using this

lemma hausdorff_sphere_lt_top : μH[1] (Metric.sphere (0 : E) 1) < ⊤ := by
  let γ : ℝ → E := fun t => !₂[Real.cos t, Real.sin t]
  have hγ : LipschitzWith 2 γ := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have h1 := Real.lipschitzWith_cos.dist_le_mul s t
    have h2 := Real.lipschitzWith_sin.dist_le_mul s t
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1 h2
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [γ, Real.dist_eq]
    simp
    rw [Real.sqrt_le_left (by norm_num)]
    have a := sq_abs (Real.cos s - Real.cos t)
    have b := sq_abs (Real.sin s - Real.sin t)
    have c := sq_abs (s - t)
    have hh1 : |Real.cos s - Real.cos t| ^ 2 ≤ |s - t| ^ 2 := by gcongr
    have hh2 : |Real.sin s - Real.sin t| ^ 2 ≤ |s - t| ^ 2 := by gcongr
    nlinarith
  have hsub : Metric.sphere (0 : E) 1 ⊆ γ '' Set.Icc (-Real.pi) Real.pi := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hx
    simp only [Real.norm_eq_abs, sq_abs] at hx
    have hx2 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have := Real.sqrt_eq_one.mp hx
      exact this
    have hb : -1 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x 1)]
    have h1 : 0 ≤ 1 - x 0 ^ 2 := by nlinarith [sq_nonneg (x 1)]
    have hsq : √(1 - x 0 ^ 2) = |x 1| := by
      rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
    have hpi := Real.arccos_nonneg (x 0)
    have hpi2 := Real.arccos_le_pi (x 0)
    rcases le_total 0 (x 1) with h | h
    · refine ⟨Real.arccos (x 0), ⟨by linarith [Real.pi_pos], hpi2⟩, ?_⟩
      ext i; fin_cases i
      · simp [γ, Real.cos_arccos hb.1 hb.2]
      · simp [γ, Real.sin_arccos, hsq, abs_of_nonneg h]
    · refine ⟨-Real.arccos (x 0), ⟨by linarith, by linarith [Real.pi_pos]⟩, ?_⟩
      ext i; fin_cases i
      · simp [γ, Real.cos_arccos hb.1 hb.2]
      · simp [γ, Real.sin_arccos, hsq, abs_of_nonpos h]
  calc μH[1] (Metric.sphere (0 : E) 1) ≤ μH[1] (γ '' Set.Icc (-Real.pi) Real.pi) :=
        measure_mono hsub
    _ ≤ (2 : ENNReal) ^ (1:ℝ) * μH[1] (Set.Icc (-Real.pi) Real.pi) := by
        simpa using hγ.hausdorffMeasure_image_le (zero_le_one) (Set.Icc (-Real.pi) Real.pi)
    _ < ⊤ := by
        rw [hausdorffMeasure_real]
        refine ENNReal.mul_lt_top (by simp) ?_
        simp

lemma sphere_meas : MeasurableSet (Metric.sphere (0 : E) 1) := Metric.isClosed_sphere.measurableSet

lemma mem_sphere_iff (x : E) : x ∈ Metric.sphere (0 : E) 1 ↔ ‖x‖ ^ 2 - 1 = 0 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 := norm_nonneg x
    nlinarith

lemma level_zero : (fun x : E => ‖x‖ ^ 2 - 1) ⁻¹' ({0} : Set ℝ) = Metric.sphere (0 : E) 1 := by
  ext x; rw [mem_preimage, mem_singleton_iff, mem_sphere_iff]

end OMA.Aux_mo_401707

open OMA.Aux_mo_401707 MeasureTheory MeasureTheory.Measure Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_401707.main := by
  intro H
  set φ : E → ℝ := fun x => ‖x‖ ^ 2 - 1 with hφ
  set W : Set E := Metric.closedBall (0 : E) 2 \ Metric.ball (0 : E) (1 / 2) with hW
  set S : Set E := Metric.sphere (0 : E) 1 with hS
  set f : E → ℝ := S.indicator (fun _ => (1 : ℝ)) with hf
  have hV : Metric.ball (0 : E) 2 \ Metric.closedBall (0 : E) (1 / 2) ⊆ interior W := by
    apply interior_maximal
    · intro x hx
      exact ⟨Metric.ball_subset_closedBall hx.1, fun h => hx.2 (Metric.ball_subset_closedBall h)⟩
    · exact Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hSV : S ⊆ interior W := by
    intro x hx
    apply hV
    rw [hS, mem_sphere_zero_iff_norm] at hx
    refine ⟨?_, ?_⟩ <;> simp [hx] <;> norm_num
  have hSmeas : MeasurableSet S := sphere_meas
  have hint : Integrable f volume := by
    rw [hf, integrable_indicator_iff hSmeas]
    exact integrableOn_const (isCompact_sphere (0 : E) 1).measure_lt_top.ne
  have hd : ∀ x ∈ W, fderiv ℝ φ x ≠ 0 := by
    intro x hx h0
    have h1 : HasFDerivAt φ (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    have h2 := h1.fderiv
    rw [h0] at h2
    have h3 := congrArg (fun L => L x) h2
    simp [real_inner_self_eq_norm_sq] at h3
    have : (1 / 2 : ℝ) ≤ ‖x‖ := by
      have := hx.2
      simpa [not_lt] using this
    rw [h3] at this
    simp at this
    linarith
  have hT := H φ W ⟨EuclideanSpace.single 0 1, by simp [φ]⟩
    ((isCompact_closedBall 0 2).diff Metric.isOpen_ball)
    (by rw [level_zero]; exact hSV)
    ((((contDiff_norm_sq ℝ).sub contDiff_const)).contDiffOn)
    hd
    ⟨1 / 2, by norm_num, fun t ht => by
      intro x hx
      simp only [mem_preimage, mem_singleton_iff, φ] at hx
      have := abs_lt.mp ht
      refine ⟨?_, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right]
        nlinarith [norm_nonneg x]
      · simp only [Metric.mem_ball, dist_zero_right, not_lt]
        nlinarith [norm_nonneg x]⟩ f hint
  have hzero : ∀ t : ℝ, t ≠ 0 → ∫ x in φ ⁻¹' {t}, f x ∂(μH[1]) = 0 := by
    intro t ht
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp only [mem_preimage, mem_singleton_iff, φ] at hx
    apply Set.indicator_of_notMem
    rw [hS, mem_sphere_iff]
    intro h; apply ht; linarith
  have hL : ∫ x in φ ⁻¹' ({0} : Set ℝ), f x ∂(μH[1]) = 0 := by
    have h1 : (fun t : ℝ => ∫ x in φ ⁻¹' {t}, f x ∂(μH[1])) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun t ht => hzero t ht
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' h1.symm)
  have hval : ∫ x in φ ⁻¹' ({0} : Set ℝ), f x ∂(μH[1]) = (μH[1] S).toReal := by
    have : φ ⁻¹' ({0} : Set ℝ) = S := level_zero
    rw [this, setIntegral_congr_fun hSmeas fun x hx => Set.indicator_of_mem hx _,
      setIntegral_const]
    simp [Measure.real]
  have hfin := hausdorff_sphere_lt_top
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp two_le_hausdorff_sphere
  rw [hval] at hL
  linarith
