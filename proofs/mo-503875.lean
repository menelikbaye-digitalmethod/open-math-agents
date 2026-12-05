import OMAStatements.S_mo_503875
import Mathlib

/-!
Proof outline. Window integrals over closed balls of fixed radius are measurable in the centre
(Fubini measurability), and Tonelli for the window relation gives L1 bounds: averaging with the
factor (2w)⁻¹ does not increase the L1 norm, and spreading k/lengthAt preserves the integral
and does not increase the L1 norm, because the window measure at t equals lengthAt t. Box
averages converge to the function in L1: approximate by a continuous compactly supported g,
use uniform continuity in the interior and a bound 2 sup |g| on boundary layers of width w.
Hence every first-scale set is nonempty, the scales strictly increase and the residuals decay
geometrically. On each selected layer the lift times the source density is the residual times
lengthAt/(2w) almost everywhere, whose spread is the box average of the residual; the box
averages telescope, and almost everywhere absolute summability (from the geometric L1 bounds)
gives the pointwise sum F. For an arbitrary preimage, the norm of F is at most the sum of the
norms of the spreads, whose integrals are at most the layer costs.
-/

namespace MO503875
open OMA.S_mo_503875 MeasureTheory Set Filter Topology

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma width_le_one (n : ℕ) : width n ≤ 1 := by
  unfold width; exact pow_le_one₀ (by norm_num) (by norm_num)

instance : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance

lemma unitVol_ball (t r : ℝ) :
    unitVol (Metric.closedBall t r) = volume (Icc (max (t - r) 0) (min (t + r) 1)) := by
  unfold unitVol
  rw [Measure.restrict_apply measurableSet_closedBall, Real.closedBall_eq_Icc, Icc_inter_Icc]

lemma lengthAt_eq (n : ℕ) (t : ℝ) :
    lengthAt n t = max (min (t + width n) 1 - max (t - width n) 0) 0 := by
  unfold lengthAt
  rw [Measure.real, unitVol_ball, Real.volume_Icc, ENNReal.toReal_ofReal']

lemma lengthAt_cont (n : ℕ) : Continuous (lengthAt n) := by
  have : lengthAt n = fun t => max (min (t + width n) 1 - max (t - width n) 0) 0 :=
    funext (lengthAt_eq n)
  rw [this]; fun_prop

lemma lengthAt_ge {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : width n ≤ lengthAt n t := by
  rw [lengthAt_eq]
  have h1 := width_pos n; have h2 := width_le_one n
  obtain ⟨ht0, ht1⟩ := ht
  refine le_max_of_le_left ?_
  rcases le_total (t + width n) 1 with h | h <;> rcases le_total (t - width n) 0 with h' | h' <;>
    simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] <;> linarith

lemma lengthAt_le (n : ℕ) (t : ℝ) : lengthAt n t ≤ 2 * width n := by
  rw [lengthAt_eq]
  have h1 := width_pos n
  refine max_le ?_ (by linarith)
  have : min (t + width n) 1 ≤ t + width n := min_le_left _ _
  have : t - width n ≤ max (t - width n) 0 := le_max_left _ _
  linarith

lemma lengthAt_nonneg (n : ℕ) (t : ℝ) : 0 ≤ lengthAt n t := by
  rw [lengthAt_eq]; exact le_max_right _ _

lemma ae_mem : ∀ᵐ t ∂unitVol, t ∈ Icc (0:ℝ) 1 := by
  unfold unitVol; exact ae_restrict_mem measurableSet_Icc


/-- the closed window relation -/
def Win (r : ℝ) : Set (ℝ × ℝ) := {p | dist p.2 p.1 ≤ r}

lemma win_meas (r : ℝ) : MeasurableSet (Win r) :=
  measurableSet_le (by fun_prop) measurable_const

lemma mem_win {r x t : ℝ} : (x, t) ∈ Win r ↔ t ∈ Metric.closedBall x r := by
  simp [Win, Metric.mem_closedBall]

lemma ballInt_eq (r : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    ∫ t in Metric.closedBall x r, φ t ∂unitVol = ∫ t, (Win r).indicator (fun p => φ p.2) (x, t) ∂unitVol := by
  rw [← integral_indicator measurableSet_closedBall]
  rfl

lemma ballInt_meas (r : ℝ) {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ unitVol) :
    StronglyMeasurable (fun x => ∫ t in Metric.closedBall x r, φ t ∂unitVol) := by
  have e : (fun x => ∫ t in Metric.closedBall x r, φ t ∂unitVol) =
      fun x => ∫ t in Metric.closedBall x r, hφ.mk φ t ∂unitVol := by
    funext x
    exact integral_congr_ae (ae_restrict_of_ae hφ.ae_eq_mk)
  rw [e]
  simp only [ballInt_eq]
  refine StronglyMeasurable.integral_prod_right' ?_
  exact (hφ.stronglyMeasurable_mk.comp_measurable measurable_snd).indicator (win_meas r)

lemma tonelli (r : ℝ) {g : ℝ → ENNReal} (hg : AEMeasurable g unitVol) :
    ∫⁻ x, ∫⁻ t in Metric.closedBall x r, g t ∂unitVol ∂unitVol =
      ∫⁻ t, g t * unitVol (Metric.closedBall t r) ∂unitVol := by
  have e : ∀ x, ∫⁻ t in Metric.closedBall x r, g t ∂unitVol =
      ∫⁻ t, (Win r).indicator (fun p => hg.mk g p.2) (x, t) ∂unitVol := by
    intro x
    rw [lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk), ← lintegral_indicator measurableSet_closedBall]
    rfl
  simp only [e]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr_ae ?_
    filter_upwards [hg.ae_eq_mk] with t ht
    have : ∀ x, (Win r).indicator (fun p => hg.mk g p.2) (x, t) =
        (Metric.closedBall t r).indicator (fun _ => hg.mk g t) x := by
      intro x
      by_cases h : x ∈ Metric.closedBall t r
      · rw [indicator_of_mem h, indicator_of_mem]
        simp [Win, Metric.mem_closedBall] at h ⊢; rw [dist_comm]; exact h
      · rw [indicator_of_notMem h, indicator_of_notMem]
        simp [Win, Metric.mem_closedBall] at h ⊢; rw [dist_comm]; exact h
    simp only [this]
    rw [lintegral_indicator_const measurableSet_closedBall, ht]
  · exact ((hg.measurable_mk.comp measurable_snd).indicator (win_meas r)).aemeasurable


lemma ball_meas_eq (n : ℕ) (t : ℝ) :
    unitVol (Metric.closedBall t (width n)) = ENNReal.ofReal (lengthAt n t) := by
  unfold lengthAt; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma box_lint (n : ℕ) (k : ℝ → ℝ) (hk : AEMeasurable (fun t => ‖k t‖ₑ) unitVol) :
    ∫⁻ x, ‖box n k x‖ₑ ∂unitVol ≤ ∫⁻ t, ‖k t‖ₑ ∂unitVol := by
  have hw := width_pos n
  have h1 : ∀ x, ‖box n k x‖ₑ ≤ ENNReal.ofReal (2 * width n)⁻¹ *
      ∫⁻ t in Metric.closedBall x (width n), ‖k t‖ₑ ∂unitVol := by
    intro x
    unfold box
    rw [enorm_mul, Real.enorm_of_nonneg (by positivity)]
    gcongr
    exact enorm_integral_le_lintegral_enorm _
  calc ∫⁻ x, ‖box n k x‖ₑ ∂unitVol
      ≤ ∫⁻ x, ENNReal.ofReal (2 * width n)⁻¹ *
          ∫⁻ t in Metric.closedBall x (width n), ‖k t‖ₑ ∂unitVol ∂unitVol := lintegral_mono h1
    _ = ENNReal.ofReal (2 * width n)⁻¹ * ∫⁻ t, ‖k t‖ₑ * unitVol (Metric.closedBall t (width n)) ∂unitVol := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tonelli _ hk]
    _ ≤ ENNReal.ofReal (2 * width n)⁻¹ * ∫⁻ t, ‖k t‖ₑ * ENNReal.ofReal (2 * width n) ∂unitVol := by
        gcongr with t
        rw [ball_meas_eq]; exact ENNReal.ofReal_le_ofReal (lengthAt_le n t)
    _ = ∫⁻ t, ‖k t‖ₑ ∂unitVol := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm, mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]

lemma lint_div_eq (n : ℕ) (k : ℝ → ℝ) (hk : AEMeasurable (fun t => ‖k t‖ₑ) unitVol) :
    ∫⁻ x, ∫⁻ t in Metric.closedBall x (width n), ‖k t / lengthAt n t‖ₑ ∂unitVol ∂unitVol =
      ∫⁻ t, ‖k t‖ₑ ∂unitVol := by
  have hk' : AEMeasurable (fun t => ‖k t / lengthAt n t‖ₑ) unitVol := by
    have : (fun t => ‖k t / lengthAt n t‖ₑ) = fun t => ‖k t‖ₑ * ‖(lengthAt n t)⁻¹‖ₑ := by
      funext t; rw [div_eq_mul_inv, enorm_mul]
    rw [this]
    exact hk.mul ((lengthAt_cont n).measurable.inv.enorm.aemeasurable)
  rw [tonelli _ hk']
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem] with t ht
  have hL : 0 < lengthAt n t := lt_of_lt_of_le (width_pos n) (lengthAt_ge ht)
  rw [ball_meas_eq, ← Real.enorm_of_nonneg hL.le, ← enorm_mul, div_mul_cancel₀ _ hL.ne']

lemma spread_lint (n : ℕ) (k : ℝ → ℝ) (hk : AEMeasurable (fun t => ‖k t‖ₑ) unitVol) :
    ∫⁻ x, ‖spread n k x‖ₑ ∂unitVol ≤ ∫⁻ t, ‖k t‖ₑ ∂unitVol := by
  have hk' : AEMeasurable (fun t => ‖k t / lengthAt n t‖ₑ) unitVol := by
    have : (fun t => ‖k t / lengthAt n t‖ₑ) = fun t => ‖k t‖ₑ * ‖(lengthAt n t)⁻¹‖ₑ := by
      funext t; rw [div_eq_mul_inv, enorm_mul]
    rw [this]
    exact hk.mul ((lengthAt_cont n).measurable.inv.enorm.aemeasurable)
  calc ∫⁻ x, ‖spread n k x‖ₑ ∂unitVol
      ≤ ∫⁻ x, ∫⁻ t in Metric.closedBall x (width n), ‖k t / lengthAt n t‖ₑ ∂unitVol ∂unitVol :=
        lintegral_mono fun x => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ t, ‖k t / lengthAt n t‖ₑ * unitVol (Metric.closedBall t (width n)) ∂unitVol := tonelli _ hk'
    _ = ∫⁻ t, ‖k t‖ₑ ∂unitVol := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mem] with t ht
        have hL : 0 < lengthAt n t := lt_of_lt_of_le (width_pos n) (lengthAt_ge ht)
        rw [ball_meas_eq, ← Real.enorm_of_nonneg hL.le, ← enorm_mul, div_mul_cancel₀ _ hL.ne']


lemma spread_congr (n : ℕ) {k k' : ℝ → ℝ} (h : k =ᵐ[unitVol] k') : spread n k = spread n k' := by
  funext x; unfold spread
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with t ht; rw [ht]

lemma spread_integral (n : ℕ) {k : ℝ → ℝ} (hk : Integrable k unitVol) :
    ∫ x, spread n k x ∂unitVol = ∫ t, k t ∂unitVol := by
  set k' := hk.1.mk k
  have hkk := hk.1.ae_eq_mk
  rw [spread_congr n hkk, integral_congr_ae hkk]
  have hm : StronglyMeasurable k' := hk.1.stronglyMeasurable_mk
  set Φ : ℝ × ℝ → ℝ := (Win (width n)).indicator (fun p => k' p.2 / lengthAt n p.2)
  have hΦm : StronglyMeasurable Φ :=
    ((hm.comp_measurable measurable_snd).div
      ((lengthAt_cont n).measurable.comp measurable_snd).stronglyMeasurable).indicator (win_meas _)
  have hsp : ∀ x, spread n k' x = ∫ t, Φ (x, t) ∂unitVol := fun x => ballInt_eq _ _ x
  have hΦi : Integrable Φ (unitVol.prod unitVol) := by
    refine ⟨hΦm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hΦm.enorm.aemeasurable]
    have : ∀ x, ∫⁻ t, ‖Φ (x, t)‖ₑ ∂unitVol =
        ∫⁻ t in Metric.closedBall x (width n), ‖k' t / lengthAt n t‖ₑ ∂unitVol := by
      intro x
      rw [← lintegral_indicator measurableSet_closedBall]
      congr 1; funext t
      simp only [Φ]
      rw [enorm_indicator_eq_indicator_enorm]
      rfl
    simp only [this]
    rw [lint_div_eq n k' hm.enorm.aemeasurable]
    have := (hk.congr hkk).2
    exact this
  rw [integral_congr_ae (Eventually.of_forall hsp)]
  rw [integral_integral_swap (f := fun x t => Φ (x, t)) hΦi]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem] with t ht
  have hL : 0 < lengthAt n t := lt_of_lt_of_le (width_pos n) (lengthAt_ge ht)
  have : (fun x => Φ (x, t)) = (Metric.closedBall t (width n)).indicator (fun _ => k' t / lengthAt n t) := by
    funext x
    simp only [Φ]
    by_cases h : x ∈ Metric.closedBall t (width n)
    · rw [indicator_of_mem h, indicator_of_mem]
      simp [Win, Metric.mem_closedBall] at h ⊢; rw [dist_comm]; exact h
    · rw [indicator_of_notMem h, indicator_of_notMem]
      simp [Win, Metric.mem_closedBall] at h ⊢; rw [dist_comm]; exact h
  rw [this, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  change lengthAt n t * _ = _
  field_simp
  rfl


lemma box_meas (n : ℕ) {h : ℝ → ℝ} (hh : AEStronglyMeasurable h unitVol) :
    StronglyMeasurable (box n h) := by
  unfold box
  exact (ballInt_meas _ hh).const_mul _

lemma box_bound (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) (x : ℝ) :
    |box n h x| ≤ (2 * width n)⁻¹ * ∫ t, |h t| ∂unitVol := by
  have hw := width_pos n
  unfold box
  rw [abs_mul, abs_of_pos (by positivity)]
  gcongr
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral hh.abs (Eventually.of_forall fun _ => abs_nonneg _)

lemma box_int (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) : Integrable (box n h) unitVol := by
  refine Integrable.of_bound (box_meas n hh.1).aestronglyMeasurable
    ((2 * width n)⁻¹ * ∫ t, |h t| ∂unitVol) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; exact box_bound n hh x

lemma box_sub (n : ℕ) {h g : ℝ → ℝ} (hh : Integrable h unitVol) (hg : Integrable g unitVol) :
    box n (fun x => h x - g x) = fun x => box n h x - box n g x := by
  funext x; unfold box
  rw [integral_sub hh.integrableOn hg.integrableOn, mul_sub]

lemma box_congr (n : ℕ) {h h' : ℝ → ℝ} (e : h =ᵐ[unitVol] h') : box n h = box n h' := by
  funext x; unfold box
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae e)

lemma cost_nonneg (h : ℝ → ℝ) : 0 ≤ cost h := integral_nonneg fun _ => abs_nonneg _


lemma cost_eq {k : ℝ → ℝ} (hk : AEStronglyMeasurable k unitVol) :
    cost k = (∫⁻ t, ‖k t‖ₑ ∂unitVol).toReal := by
  unfold cost
  rw [← integral_norm_eq_lintegral_enorm hk]
  rfl

lemma cost_box_le (n : ℕ) {k : ℝ → ℝ} (hk : Integrable k unitVol) : cost (box n k) ≤ cost k := by
  rw [cost_eq (box_meas n hk.1).aestronglyMeasurable, cost_eq hk.1]
  exact ENNReal.toReal_mono hk.2.ne (box_lint n k hk.1.enorm)

lemma cost_spread_le (n : ℕ) {k : ℝ → ℝ} (hk : Integrable k unitVol) :
    ∫⁻ x, ‖spread n k x‖ₑ ∂unitVol ≤ ENNReal.ofReal (cost k) := by
  rw [cost_eq hk.1, ENNReal.ofReal_toReal hk.2.ne]
  exact spread_lint n k hk.1.enorm

/-- interior estimate -/
lemma box_interior (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) {x η : ℝ}
    (hx : Metric.closedBall x (width n) ⊆ Icc 0 1)
    (hη : ∀ t ∈ Metric.closedBall x (width n), |g x - g t| ≤ η) :
    |g x - box n g x| ≤ η := by
  have hw := width_pos n
  have hvol : volume.real (Metric.closedBall x (width n)) = 2 * width n := by
    rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  have hres : (∫ t in Metric.closedBall x (width n), g t ∂unitVol) =
      ∫ t in Metric.closedBall x (width n), g t := by
    unfold unitVol
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.mpr hx]
  have hint : IntegrableOn g (Metric.closedBall x (width n)) volume :=
    hg.continuousOn.integrableOn_compact' (isCompact_closedBall _ _) measurableSet_closedBall
  have e : g x - box n g x =
      (2 * width n)⁻¹ * ∫ t in Metric.closedBall x (width n), (g x - g t) := by
    unfold box
    have hc : IntegrableOn (fun _ => g x) (Metric.closedBall x (width n)) volume :=
      integrableOn_const (by simp [Real.volume_closedBall, ENNReal.mul_eq_top])
    rw [hres, integral_sub hc hint,
      setIntegral_const, smul_eq_mul, hvol]
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall x (width n))
    (f := fun t => g x - g t) (C := η) (by simp [Real.volume_closedBall, ENNReal.mul_lt_top]) (fun t ht => by
      rw [Real.norm_eq_abs]; exact hη t ht)
  rw [Real.norm_eq_abs, hvol] at this
  calc (2 * width n)⁻¹ * |∫ t in Metric.closedBall x (width n), (g x - g t)|
      ≤ (2 * width n)⁻¹ * (η * (2 * width n)) := by gcongr
    _ = η := by field_simp


lemma box_abs_le (n : ℕ) {g : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |g t| ≤ M) (x : ℝ) : |box n g x| ≤ M := by
  have hw := width_pos n
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  unfold box
  rw [abs_mul, abs_of_pos (by positivity)]
  have := norm_setIntegral_le_of_norm_le_const (μ := unitVol) (s := Metric.closedBall x (width n))
    (f := g) (C := M) (measure_lt_top _ _) (fun t _ => by rw [Real.norm_eq_abs]; exact hM t)
  rw [Real.norm_eq_abs] at this
  have hL : unitVol.real (Metric.closedBall x (width n)) ≤ 2 * width n := lengthAt_le n x
  calc (2 * width n)⁻¹ * |∫ t in Metric.closedBall x (width n), g t ∂unitVol|
      ≤ (2 * width n)⁻¹ * (M * unitVol.real (Metric.closedBall x (width n))) := by gcongr
    _ ≤ (2 * width n)⁻¹ * (M * (2 * width n)) := by gcongr
    _ = M := by field_simp

lemma edge_meas (w : ℝ) (hw : 0 < w) :
    unitVol.real (Icc (0:ℝ) 1 \ Icc w (1 - w)) ≤ 2 * w := by
  have hsub : Icc (0:ℝ) 1 \ Icc w (1 - w) ⊆ Ico 0 w ∪ Ioc (1 - w) 1 := by
    intro x ⟨⟨h0, h1⟩, hn⟩
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr ⟨h, h1⟩
  have h1 : unitVol (Icc (0:ℝ) 1 \ Icc w (1 - w)) ≤ ENNReal.ofReal (2 * w) := by
    calc unitVol (Icc (0:ℝ) 1 \ Icc w (1 - w)) ≤ volume (Icc (0:ℝ) 1 \ Icc w (1 - w)) := by
          unfold unitVol; exact Measure.restrict_apply_le _ _
      _ ≤ volume (Ico 0 w ∪ Ioc (1 - w) 1) := measure_mono hsub
      _ ≤ volume (Ico (0:ℝ) w) + volume (Ioc (1 - w) 1) := measure_union_le _ _
      _ = ENNReal.ofReal (2 * w) := by
          rw [Real.volume_Ico, Real.volume_Ioc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

lemma box_tendsto {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Tendsto (fun n => cost (fun x => h x - box n h x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hh0 : Integrable ((Icc (0:ℝ) 1).indicator h) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hh
  obtain ⟨g, hgc, hgε, hgcont, hgi⟩ :=
    hh0.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  have hgμ : Integrable g unitVol := hgi.integrableOn
  have hhg : cost (fun x => h x - g x) ≤ ε / 4 := by
    unfold cost unitVol
    calc ∫ x in Icc (0:ℝ) 1, |h x - g x| = ∫ x in Icc (0:ℝ) 1, ‖(Icc (0:ℝ) 1).indicator h x - g x‖ := by
          refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
          rw [indicator_of_mem hx, Real.norm_eq_abs]
      _ ≤ ∫ x, ‖(Icc (0:ℝ) 1).indicator h x - g x‖ :=
          setIntegral_le_integral (hh0.sub hgi).norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ ε / 4 := hgε
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hgcont
  have hM' : ∀ t, |g t| ≤ M := fun t => by rw [← Real.norm_eq_abs]; exact hM t
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hgcont) (ε / 4) (by positivity)
  have hwt : Tendsto width atTop (𝓝 0) := by
    unfold width; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hwt) (min δ (ε / (16 * (M + 1)))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hwn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (width_pos n), lt_min_iff] at hwn
  obtain ⟨hwδ, hwε⟩ := hwn
  have hw := width_pos n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cost_nonneg _)]
  -- pointwise estimate for g
  set E := Icc (0:ℝ) 1 \ Icc (width n) (1 - width n)
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, |g x - box n g x| ≤ ε / 4 + E.indicator (fun _ => 2 * M) x := by
    intro x hx
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]
      have := box_abs_le n hM' x
      have := hM' x
      have : |g x - box n g x| ≤ |g x| + |box n g x| := abs_sub _ _
      linarith
    · rw [indicator_of_notMem hxE, add_zero]
      have hxi : x ∈ Icc (width n) (1 - width n) := by
        by_contra hc; exact hxE ⟨hx, hc⟩
      refine box_interior n hgcont ?_ ?_
      · intro t ht
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
        exact ⟨by linarith [hxi.1, ht.1], by linarith [hxi.2, ht.2]⟩
      · intro t ht
        rw [Metric.mem_closedBall] at ht
        have := hδg (show dist x t < δ by rw [dist_comm]; linarith)
        rw [Real.dist_eq] at this; exact this.le
  have hboxg : Integrable (box n g) unitVol := box_int n hgμ
  have hboxh : Integrable (box n h) unitVol := box_int n hh
  have hgbg : cost (fun x => g x - box n g x) ≤ ε / 4 + 2 * M * (2 * width n) := by
    unfold cost
    calc ∫ x, |g x - box n g x| ∂unitVol
        ≤ ∫ x, (ε / 4 + E.indicator (fun _ => 2 * M) x) ∂unitVol := by
          refine integral_mono_ae (hgμ.sub hboxg).abs ?_ ?_
          · exact (integrable_const _).add ((integrable_const _).indicator
              (measurableSet_Icc.diff measurableSet_Icc))
          · filter_upwards [ae_mem] with x hx; exact hpt x hx
      _ = ε / 4 * unitVol.real univ + unitVol.real E * (2 * M) := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator
              (measurableSet_Icc.diff measurableSet_Icc)), integral_const,
            integral_indicator_const _ (measurableSet_Icc.diff measurableSet_Icc), smul_eq_mul,
            smul_eq_mul, mul_comm]
      _ ≤ ε / 4 + 2 * M * (2 * width n) := by
          have hu : unitVol.real univ = 1 := by
            unfold unitVol; rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter,
              Real.volume_Icc]; norm_num
          rw [hu, mul_one]
          have := edge_meas (width n) hw
          nlinarith
  have hbgh : cost (fun x => box n g x - box n h x) ≤ ε / 4 := by
    rw [← box_sub n hgμ hh]
    refine (cost_box_le n (hgμ.sub hh)).trans ?_
    have : cost (g - h) = cost (fun x => h x - g x) := by
      unfold cost; congr 1; funext x; simp only [Pi.sub_apply]; rw [abs_sub_comm]
    rw [this]; exact hhg
  have htri : cost (fun x => h x - box n h x) ≤ cost (fun x => h x - g x) +
      cost (fun x => g x - box n g x) + cost (fun x => box n g x - box n h x) := by
    unfold cost
    beta_reduce
    have i0 : Integrable (fun x => |h x - box n h x|) unitVol := (hh.sub hboxh).abs
    have i1 : Integrable (fun x => |h x - g x|) unitVol := (hh.sub hgμ).abs
    have i2 : Integrable (fun x => |g x - box n g x|) unitVol := (hgμ.sub hboxg).abs
    have i3 : Integrable (fun x => |box n g x - box n h x|) unitVol := (hboxg.sub hboxh).abs
    have i12 : Integrable (fun x => |h x - g x| + |g x - box n g x|) unitVol := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_mono i0 (i12.add i3) fun x => ?_
    have := abs_sub_le (h x) (g x) (box n h x)
    have := abs_sub_le (g x) (box n g x) (box n h x)
    simp only [Pi.add_apply]
    linarith
  have hMw : 2 * M * (2 * width n) < ε / 4 := by
    have h16 : width n * (16 * (M + 1)) < ε := by
      rwa [lt_div_iff₀ (by positivity)] at hwε
    nlinarith
  linarith


lemma box_zero_of_ae (n : ℕ) {h : ℝ → ℝ} (hz : h =ᵐ[unitVol] 0) : box n h = 0 := by
  rw [box_congr n hz]; funext x; simp [box]

lemma exists_scale {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : Integrable h unitVol) (lo : ℕ) :
    ∃ n, lo ≤ n ∧ cost (fun x => h x - box n h x) ≤ q * cost h := by
  rcases (cost_nonneg h).lt_or_eq with hpos | hzero
  · have hev := (box_tendsto hh).eventually (gt_mem_nhds (show (0:ℝ) < q * cost h by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨max lo N, le_max_left _ _, (hN _ (le_max_right _ _)).le⟩
  · have hz : h =ᵐ[unitVol] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hh.abs).mp hzero.symm
      filter_upwards [this] with x hx
      simpa using hx
    refine ⟨lo, le_rfl, ?_⟩
    rw [box_zero_of_ae lo hz]
    simp [← hzero]

lemma firstScale_spec {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : Integrable h unitVol) (lo : ℕ) :
    lo ≤ firstScale q lo h ∧
      cost (fun x => h x - box (firstScale q lo h) h x) ≤ q * cost h :=
  Nat.sInf_mem (exists_scale hq hh lo)

section iter
variable (q : ℝ) (F : ℝ → ℝ)

lemma iter_succ (j : ℕ) : iteration q F (j + 1) =
    (scale q F j + 1, fun x => residual q F j x - box (scale q F j) (residual q F j) x) := rfl

lemma res_succ (j : ℕ) : residual q F (j + 1) =
    fun x => residual q F j x - box (scale q F j) (residual q F j) x := rfl

lemma res_zero : residual q F 0 = F := rfl

variable {q F}

lemma res_int (hF : Integrable F unitVol) (j : ℕ) : Integrable (residual q F j) unitVol := by
  induction j with
  | zero => exact hF
  | succ j ih => rw [res_succ]; exact ih.sub (box_int _ ih)

lemma scale_ge (hq : 0 < q) (hF : Integrable F unitVol) (j : ℕ) :
    (iteration q F j).1 ≤ scale q F j :=
  (firstScale_spec hq (res_int hF j) _).1

lemma cost_res_succ (hq : 0 < q) (hF : Integrable F unitVol) (j : ℕ) :
    cost (residual q F (j + 1)) ≤ q * cost (residual q F j) :=
  (firstScale_spec hq (res_int hF j) _).2

lemma scale_mono (hq : 0 < q) (hF : Integrable F unitVol) : StrictMono (scale q F) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have := scale_ge hq hF (j + 1)
  rw [iter_succ] at this
  omega

lemma cost_res (hq : 0 < q) (hF : Integrable F unitVol) (j : ℕ) :
    cost (residual q F j) ≤ q ^ j * cost F := by
  induction j with
  | zero => simp [res_zero]
  | succ j ih =>
    calc cost (residual q F (j + 1)) ≤ q * cost (residual q F j) := cost_res_succ hq hF j
      _ ≤ q * (q ^ j * cost F) := by gcongr
      _ = q ^ (j + 1) * cost F := by ring

end iter


section layers
variable {q : ℝ} {F : ℝ → ℝ} (ρ : ℕ → ℝ → ℝ)

lemma lift_scale (hq : 0 < q) (hF : Integrable F unitVol) (j : ℕ) :
    lift q F ρ (scale q F j) = fun t => residual q F j t * lengthAt (scale q F j) t /
      (2 * width (scale q F j) * ρ (scale q F j) t) :=
  (scale_mono hq hF).injective.extend_apply _ _ j

lemma lift_off {n : ℕ} (hn : n ∉ range (scale q F)) : lift q F ρ n = fun _ => 0 :=
  Function.extend_apply' _ _ _ (by simpa using hn)

/-- the corrected layer -/
noncomputable def lay (q : ℝ) (F : ℝ → ℝ) (j : ℕ) : ℝ → ℝ :=
  fun t => residual q F j t * lengthAt (scale q F j) t / (2 * width (scale q F j))

lemma layer_ae (hq : 0 < q) (hF : Integrable F unitVol) (hρ : ∀ n, ∀ᵐ t ∂unitVol, 0 < ρ n t)
    (j : ℕ) : (fun t => lift q F ρ (scale q F j) t * ρ (scale q F j) t) =ᵐ[unitVol] lay q F j := by
  filter_upwards [hρ (scale q F j)] with t ht
  rw [lift_scale ρ hq hF j]
  simp only [lay]
  have := width_pos (scale q F j)
  field_simp

lemma lay_abs (j : ℕ) (t : ℝ) : |lay q F j t| ≤ |residual q F j t| := by
  simp only [lay]
  have hw := width_pos (scale q F j)
  rw [abs_div, abs_mul, abs_of_nonneg (lengthAt_nonneg _ _), abs_of_pos (by positivity : 0 < 2 * width (scale q F j))]
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (lengthAt_le _ _) (abs_nonneg _)

lemma lay_int (hF : Integrable F unitVol) (j : ℕ) : Integrable (lay q F j) unitVol := by
  refine Integrable.mono' (res_int (q := q) hF j).abs ?_ (Eventually.of_forall fun t => ?_)
  · have h1 : AEStronglyMeasurable (fun t => residual q F j t * lengthAt (scale q F j) t) unitVol :=
      (res_int (q := q) hF j).1.mul (lengthAt_cont _).aestronglyMeasurable
    exact h1.mul aestronglyMeasurable_const
  · rw [Real.norm_eq_abs]; exact lay_abs j t

lemma cost_lay (hF : Integrable F unitVol) (j : ℕ) : cost (lay q F j) ≤ cost (residual q F j) :=
  integral_mono (lay_int hF j).abs (res_int (q := q) hF j).abs fun t => lay_abs j t

lemma spread_lay (j : ℕ) : spread (scale q F j) (lay q F j) = box (scale q F j) (residual q F j) := by
  funext x
  unfold spread box
  have hw := width_pos (scale q F j)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_mem] with t ht
  have hL : 0 < lengthAt (scale q F j) t := lt_of_lt_of_le hw (lengthAt_ge ht)
  simp only [lay]
  field_simp

end layers


lemma ae_summable {fs : ℕ → ℝ → ℝ} (hm : ∀ j, AEMeasurable (fun x => ‖fs j x‖ₑ) unitVol)
    {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a)
    (hb : ∀ j, ∫⁻ x, ‖fs j x‖ₑ ∂unitVol ≤ ENNReal.ofReal (a j)) :
    ∀ᵐ x ∂unitVol, Summable (fun j => fs j x) := by
  have hlt : ∫⁻ x, ∑' j, ‖fs j x‖ₑ ∂unitVol < ⊤ := by
    rw [lintegral_tsum hm]
    calc ∑' j, ∫⁻ x, ‖fs j x‖ₑ ∂unitVol ≤ ∑' j, ENNReal.ofReal (a j) := ENNReal.tsum_le_tsum hb
      _ = ENNReal.ofReal (∑' j, a j) := (ENNReal.ofReal_tsum_of_nonneg ha0 ha).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hfin := ae_lt_top' (AEMeasurable.ennreal_tsum hm) hlt.ne
  filter_upwards [hfin] with x hx
  refine Summable.of_nnnorm ?_
  rw [← ENNReal.tsum_coe_ne_top_iff_summable]
  simpa [enorm_eq_nnnorm] using hx.ne

lemma hasSum_box {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {F : ℝ → ℝ} (hF : Integrable F unitVol) :
    ∀ᵐ x ∂unitVol, HasSum (fun j => box (scale q F j) (residual q F j) x) (F x) := by
  have hgeo : Summable (fun j => q ^ j * cost F) :=
    (summable_geometric_of_lt_one hq.le hq1).mul_right _
  have hgeo0 : ∀ j, 0 ≤ q ^ j * cost F := fun j => mul_nonneg (pow_nonneg hq.le j) (cost_nonneg F)
  have hb := ae_summable (fs := fun j => box (scale q F j) (residual q F j))
    (fun j => (box_meas _ (res_int (q := q) hF j).1).aestronglyMeasurable.enorm) hgeo0 hgeo
    (fun j => by
      rw [← ENNReal.ofReal_toReal (box_int _ (res_int (q := q) hF j)).2.ne,
        ← cost_eq (box_meas _ (res_int (q := q) hF j).1).aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal ((cost_box_le _ (res_int hF j)).trans (cost_res hq hF j)))
  have hr := ae_summable (fs := fun j => residual q F j)
    (fun j => (res_int (q := q) hF j).1.enorm) hgeo0 hgeo
    (fun j => by
      rw [← ENNReal.ofReal_toReal (res_int (q := q) hF j).2.ne, ← cost_eq (res_int (q := q) hF j).1]
      exact ENNReal.ofReal_le_ofReal (cost_res hq hF j))
  filter_upwards [hb, hr] with x hbx hrx
  have hpart : ∀ J, ∑ j ∈ Finset.range J, box (scale q F j) (residual q F j) x =
      F x - residual q F J x := by
    intro J
    have : ∀ j, box (scale q F j) (residual q F j) x = residual q F j x - residual q F (j + 1) x := by
      intro j; rw [res_succ]; ring
    simp only [this]
    rw [Finset.sum_range_sub', res_zero]
  have h1 := hbx.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun J => ∑ j ∈ Finset.range J, box (scale q F j) (residual q F j) x) atTop
      (𝓝 (F x)) := by
    simp only [hpart]
    simpa using (tendsto_const_nhds (x := F x)).sub hrx.tendsto_atTop_zero
  rw [← tendsto_nhds_unique h1 h2]
  exact hbx.hasSum


lemma aesm_div (n : ℕ) {k : ℝ → ℝ} (hk : AEStronglyMeasurable k unitVol) :
    AEStronglyMeasurable (fun t => k t / lengthAt n t) unitVol := by
  exact (hk.mul ((lengthAt_cont n).measurable.inv.aestronglyMeasurable)).congr
    (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)

lemma spread_meas (n : ℕ) {k : ℝ → ℝ} (hk : AEStronglyMeasurable k unitVol) :
    StronglyMeasurable (spread n k) :=
  ballInt_meas _ (aesm_div n hk)

lemma spread_int (n : ℕ) {k : ℝ → ℝ} (hk : Integrable k unitVol) : Integrable (spread n k) unitVol :=
  ⟨(spread_meas n hk.1).aestronglyMeasurable,
    lt_of_le_of_lt (spread_lint n k hk.1.enorm) hk.2⟩

section marginal
variable {ρ : ℕ → ℝ → ℝ} (hρ : SourceLaw ρ)
include hρ

lemma s_nonneg (n : ℕ) (x : ℝ) : 0 ≤ spread n (ρ n) x := by
  unfold spread
  refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
  filter_upwards [hρ.2.1 n] with t ht
  exact div_nonneg ht.le (lengthAt_nonneg _ _)

lemma s_lint (n : ℕ) : ∫⁻ x, ‖spread n (ρ n) x‖ₑ ∂unitVol = ENNReal.ofReal (∫ t, ρ n t ∂unitVol) := by
  rw [← spread_integral n (hρ.1 n), ofReal_integral_eq_lintegral_ofReal (spread_int n (hρ.1 n))
    (Eventually.of_forall (s_nonneg hρ n))]
  congr 1; funext x; exact Real.enorm_of_nonneg (s_nonneg hρ n x)

lemma rho_int_nonneg (n : ℕ) : 0 ≤ ∫ t, ρ n t ∂unitVol :=
  integral_nonneg_of_ae (by filter_upwards [hρ.2.1 n] with t ht; exact ht.le)

lemma s_tsum_lint : ∑' n, ∫⁻ x, ‖spread n (ρ n) x‖ₑ ∂unitVol = 1 := by
  simp only [s_lint hρ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (rho_int_nonneg hρ) hρ.2.2.summable, hρ.2.2.tsum_eq,
    ENNReal.ofReal_one]

lemma s_ae_summable : ∀ᵐ x ∂unitVol, Summable (fun n => spread n (ρ n) x) :=
  ae_summable (fun n => (spread_meas n (hρ.1 n).1).aestronglyMeasurable.enorm)
    (rho_int_nonneg hρ) hρ.2.2.summable (fun n => (s_lint hρ n).le)

lemma marginal_int : Integrable (marginal ρ) unitVol := by
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N x => ∑ n ∈ Finset.range N, spread n (ρ n) x)
      (fun N => ?_) ?_
    · exact (Finset.stronglyMeasurable_sum (Finset.range N) fun n _ =>
        spread_meas n (hρ.1 n).1).aestronglyMeasurable.congr
          (Eventually.of_forall fun x => Finset.sum_apply _ _ _)
    · filter_upwards [s_ae_summable hρ] with x hx
      exact hx.hasSum.tendsto_sum_nat
  · unfold HasFiniteIntegral marginal
    calc ∫⁻ x, ‖∑' n, spread n (ρ n) x‖ₑ ∂unitVol ≤ ∫⁻ x, ∑' n, ‖spread n (ρ n) x‖ₑ ∂unitVol :=
          lintegral_mono fun x => enorm_tsum_le_tsum_enorm
      _ = 1 := by
          rw [lintegral_tsum fun n => (spread_meas n (hρ.1 n).1).aestronglyMeasurable.enorm]
          exact s_tsum_lint hρ
      _ < ⊤ := ENNReal.one_lt_top

lemma marginal_integral : ∫ x, marginal ρ x ∂unitVol = 1 := by
  unfold marginal
  rw [integral_tsum (fun n => (spread_meas n (hρ.1 n).1).aestronglyMeasurable)
    (by rw [s_tsum_lint hρ]; exact ENNReal.one_ne_top)]
  simp only [spread_integral _ (hρ.1 _)]
  exact hρ.2.2.tsum_eq

lemma s0_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < spread 0 (ρ 0) x := by
  unfold spread
  have hw : width 0 = 1 := by simp [width]
  have hsub : ∀ᵐ t ∂unitVol, t ∈ Metric.closedBall x (width 0) := by
    filter_upwards [ae_mem] with t ht
    rw [hw, Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.2, ht.1], by linarith [hx.1, ht.2]⟩
  rw [Measure.restrict_eq_self_of_ae_mem hsub]
  set f := fun t => ρ 0 t / lengthAt 0 t
  have hpos : ∀ᵐ t ∂unitVol, 0 < f t := by
    filter_upwards [hρ.2.1 0, ae_mem] with t ht ht'
    exact div_pos ht (lt_of_lt_of_le (width_pos 0) (lengthAt_ge ht'))
  have hint : Integrable f unitVol := by
    refine Integrable.mono' (hρ.1 0).abs (aesm_div 0 (hρ.1 0).1) ?_
    filter_upwards [ae_mem] with t ht
    have hL := lengthAt_ge (n := 0) ht
    rw [hw] at hL
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < lengthAt 0 t)]
    exact div_le_self (abs_nonneg _) hL
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun t ht => ht.le) hint]
  have hae : ∀ᵐ t ∂unitVol, t ∈ Function.support f := by
    filter_upwards [hpos] with t ht; exact ht.ne'
  have hnull : unitVol (Function.support f)ᶜ = 0 := ae_iff.mp hae
  have huniv : unitVol univ = 1 := by
    unfold unitVol; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; norm_num
  have := measure_univ_le_add_compl (μ := unitVol) (Function.support f)
  rw [hnull, add_zero, huniv] at this
  exact lt_of_lt_of_le one_pos this

lemma marginal_pos : ∀ᵐ x ∂unitVol, 0 < marginal ρ x := by
  filter_upwards [s_ae_summable hρ, ae_mem] with x hx hx'
  exact lt_of_lt_of_le (s0_pos hρ hx') (hx.le_tsum 0 fun j _ => s_nonneg hρ j x)

end marginal


lemma cost_congr {k k' : ℝ → ℝ} (h : k =ᵐ[unitVol] k') : cost k = cost k' := by
  unfold cost; refine integral_congr_ae ?_; filter_upwards [h] with t ht; rw [ht]

lemma spread_zero (n : ℕ) : spread n (fun _ => (0:ℝ)) = fun _ => 0 := by
  funext x; simp [spread]

end MO503875

open OMA.S_mo_503875 MO503875 MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_503875.main := by
  intro ρ hρ f hf q hq hq1 F g
  have hF : Integrable F unitVol := hf
  have hinj := (scale_mono hq hF).injective
  set c : ℕ → ℝ → ℝ := fun n t => g n t * ρ n t with hc
  have c_scale : ∀ j, c (scale q F j) =ᵐ[unitVol] lay q F j := fun j => layer_ae ρ hq hF hρ.2.1 j
  have c_off : ∀ n, n ∉ range (scale q F) → c n = fun _ => 0 := by
    intro n hn; simp only [c, g, lift_off ρ hn, zero_mul]
  have sp_scale : ∀ j, spread (scale q F j) (c (scale q F j)) = box (scale q F j) (residual q F j) :=
    fun j => (spread_congr _ (c_scale j)).trans (spread_lay j)
  have hgeo : Summable (fun j => q ^ j * cost F) :=
    (summable_geometric_of_lt_one hq.le hq1).mul_right _
  have hcost_scale : ∀ j, cost (c (scale q F j)) ≤ q ^ j * cost F := fun j => by
    rw [cost_congr (c_scale j)]; exact (cost_lay hF j).trans (cost_res hq hF j)
  have hcost_off : ∀ n, n ∉ range (scale q F) → cost (c n) = 0 := by
    intro n hn; rw [c_off n hn]; simp [cost]
  have hSc : Summable ((fun n => cost (c n)) ∘ scale q F) :=
    Summable.of_nonneg_of_le (fun j => cost_nonneg _) hcost_scale hgeo
  have hS : Summable (fun n => cost (c n)) := (hinj.summable_iff hcost_off).mp hSc
  have hH : ∀ᵐ x ∂unitVol, HasSum (fun n => spread n (c n) x) (F x) := by
    filter_upwards [hasSum_box hq hq1 hF] with x hx
    rw [← hinj.hasSum_iff (fun n hn => by rw [c_off n hn, spread_zero])]
    have : (fun n => spread n (c n) x) ∘ scale q F = fun j => box (scale q F j) (residual q F j) x := by
      funext j; simp only [Function.comp_apply, sp_scale]
    rw [this]; exact hx
  have hI : ∀ n, Integrable (c n) unitVol := by
    intro n
    by_cases hn : n ∈ range (scale q F)
    · obtain ⟨j, rfl⟩ := hn
      exact (lay_int hF j).congr (c_scale j).symm
    · rw [c_off n hn]; exact integrable_zero _ _ _
  refine ⟨⟨marginal_int hρ, marginal_integral hρ, marginal_pos hρ⟩, scale_mono hq hF,
    cost_res hq hF, ⟨hI, hS, hH⟩, ?_, ?_, ?_⟩
  · -- input norm bound
    show ∑' n, cost (c n) ≤ cost F / (1 - q)
    rw [← hinj.tsum_eq (fun n hn => by
      by_contra h; exact hn (hcost_off n h))]
    calc ∑' j, cost (c (scale q F j)) ≤ ∑' j, q ^ j * cost F :=
          Summable.tsum_le_tsum hcost_scale hSc hgeo
      _ = cost F / (1 - q) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hq.le hq1]; field_simp
  · filter_upwards [hH, marginal_pos hρ] with x hx hm
    rw [hx.tsum_eq]
    show f x * marginal ρ x / marginal ρ x = f x
    field_simp
  · intro other ⟨hI', hS', hH'⟩
    show cost F ≤ ∑' n, cost (fun t => other n t * ρ n t)
    have h0 : 0 ≤ ∑' n, cost (fun t => other n t * ρ n t) := tsum_nonneg fun n => cost_nonneg _
    rw [← ENNReal.ofReal_le_ofReal_iff h0, cost_eq hF.1, ENNReal.ofReal_toReal hF.2.ne]
    calc ∫⁻ x, ‖F x‖ₑ ∂unitVol
        ≤ ∫⁻ x, ∑' n, ‖spread n (fun t => other n t * ρ n t) x‖ₑ ∂unitVol := by
          refine lintegral_mono_ae ?_
          filter_upwards [hH'] with x hx
          change ‖f x * marginal ρ x‖ₑ ≤ _
          rw [← hx.tsum_eq]
          exact enorm_tsum_le_tsum_enorm
      _ = ∑' n, ∫⁻ x, ‖spread n (fun t => other n t * ρ n t) x‖ₑ ∂unitVol :=
          lintegral_tsum fun n => (spread_meas n (hI' n).1).aestronglyMeasurable.enorm
      _ ≤ ∑' n, ENNReal.ofReal (cost (fun t => other n t * ρ n t)) :=
          ENNReal.tsum_le_tsum fun n => cost_spread_le n (hI' n)
      _ = ENNReal.ofReal (∑' n, cost (fun t => other n t * ρ n t)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => cost_nonneg _) hS').symm
