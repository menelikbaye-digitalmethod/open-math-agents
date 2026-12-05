import OMAStatements.S_mo_231544
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.Aux_mo_231544

abbrev H : Type := OMA.S_mo_231544.H

/-- `A` is the operator of multiplication by the function `g`. -/
def IsMul (A : H →L[ℂ] H) (g : ℝ → ℂ) : Prop :=
  ∀ f : H, (A f : ℝ → ℂ) =ᵐ[volume] fun x => g x * f x

lemma exists_isMul (g : ℝ → ℂ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    ∃ A : H →L[ℂ] H, IsMul A g := by
  have hm : MemLp g ⊤ (volume : Measure ℝ) :=
    memLp_top_of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  refine ⟨(ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (hm.toLp g), fun f => ?_⟩
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp g) f
  have h2 := hm.coeFn_toLp
  filter_upwards [h1, h2] with x hx1 hx2
  rw [ContinuousLinearMap.holderL_apply_apply, hx1, hx2]
  rfl

lemma IsMul.mul {A B : H →L[ℂ] H} {g h : ℝ → ℂ} (hA : IsMul A g) (hB : IsMul B h) :
    IsMul (A * B) (fun x => g x * h x) := by
  intro f
  filter_upwards [hA (B f), hB f] with x h1 h2
  show (A (B f) : ℝ → ℂ) x = g x * h x * f x
  rw [h1, h2, mul_assoc]

lemma IsMul.sub {A B : H →L[ℂ] H} {g h : ℝ → ℂ} (hA : IsMul A g) (hB : IsMul B h) :
    IsMul (A - B) (fun x => g x - h x) := by
  intro f
  filter_upwards [hA f, hB f, Lp.coeFn_sub (A f) (B f)] with x h1 h2 h3
  show ((A f - B f : H) : ℝ → ℂ) x = (g x - h x) * f x
  rw [h3, Pi.sub_apply, h1, h2, sub_mul]

lemma isMul_const (c : ℂ) : IsMul (c • (1 : H →L[ℂ] H)) (fun _ => c) := by
  intro f
  filter_upwards [Lp.coeFn_smul c f] with x h1
  show ((c • f : H) : ℝ → ℂ) x = c * f x
  rw [h1, Pi.smul_apply, smul_eq_mul]

lemma isMul_one_of {g : ℝ → ℂ} (h : ∀ x, g x = 1) : IsMul (1 : H →L[ℂ] H) g := by
  intro f
  refine Filter.Eventually.of_forall fun x => ?_
  show (f : ℝ → ℂ) x = g x * f x
  rw [h x, one_mul]

lemma IsMul.unique {A B : H →L[ℂ] H} {g : ℝ → ℂ} (hA : IsMul A g) (hB : IsMul B g) : A = B := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [hA f, hB f] with x h1 h2
  rw [h1, h2]

lemma IsMul.norm_le {A : H →L[ℂ] H} {g : ℝ → ℂ} (hA : IsMul A g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖g x‖ ≤ C) : ‖A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun f => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hA f] with x h1
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

lemma IsMul.le_norm {A : H →L[ℂ] H} {g : ℝ → ℂ} (hA : IsMul A g) {c : ℝ} (hc : 0 < c) (a : ℝ)
    (hg : ∀ x ∈ Set.Icc a (a + 1), c ≤ ‖g x‖) : c ≤ ‖A‖ := by
  have hS : MeasurableSet (Set.Icc a (a + 1)) := measurableSet_Icc
  have hfin : volume (Set.Icc a (a + 1)) ≠ ⊤ := by simp
  have hnf : ‖(indicatorConstLp 2 hS hfin (1 : ℂ) : H)‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real, Real.volume_Icc]
  have key : ‖(indicatorConstLp 2 hS hfin (1 : ℂ) : H)‖
      ≤ c⁻¹ * ‖A (indicatorConstLp 2 hS hfin (1 : ℂ))‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hA (indicatorConstLp 2 hS hfin (1 : ℂ)),
      (indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hfin) (c := (1 : ℂ)))] with x h1 h2
    rw [h1, h2, norm_mul]
    by_cases hx : x ∈ Set.Icc a (a + 1)
    · rw [Set.indicator_of_mem hx]
      simp only [norm_one, mul_one]
      rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]
      exact hg x hx
    · rw [Set.indicator_of_notMem hx]
      simp
  have h2 := A.le_opNorm (indicatorConstLp 2 hS hfin (1 : ℂ))
  rw [hnf] at key h2
  have h3 := mul_le_mul_of_nonneg_left key hc.le
  rw [mul_one, mul_inv_cancel_left₀ hc.ne'] at h3
  linarith

lemma IsMul.isSelfAdjoint {A : H →L[ℂ] H} {g : ℝ → ℂ} (hA : IsMul A g)
    (hreal : ∀ x, (starRingEnd ℂ) (g x) = g x) : IsSelfAdjoint A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f h
  simp only [ContinuousLinearMap.coe_coe]
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA f, hA h] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, hreal x]
  ring

/-- The weight. -/
noncomputable def wr (x : ℝ) : ℝ := (1 + |x|)⁻¹

lemma wr_pos (x : ℝ) : 0 < wr x := by unfold wr; positivity

lemma wr_le_one (x : ℝ) : wr x ≤ 1 := by
  unfold wr
  exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg x])

lemma wr_meas : Measurable wr := by
  unfold wr
  exact (measurable_const.add continuous_abs.measurable).inv

lemma z_ne (s ε : ℝ) (hε : 0 < ε) : ((s : ℂ) - (ε : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma eps_le_norm (s ε : ℝ) (hε : 0 < ε) : ε ≤ ‖(s : ℂ) - (ε : ℂ) * Complex.I‖ := by
  have := Complex.abs_im_le_norm ((s : ℂ) - (ε : ℂ) * Complex.I)
  simp at this
  rwa [abs_of_pos hε] at this

lemma s_le_norm (s ε : ℝ) (hs : 0 ≤ s) : s ≤ ‖(s : ℂ) - (ε : ℂ) * Complex.I‖ := by
  have := Complex.abs_re_le_norm ((s : ℂ) - (ε : ℂ) * Complex.I)
  simp at this
  rwa [abs_of_nonneg hs] at this

lemma norm_le_add (s ε : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) :
    ‖(s : ℂ) - (ε : ℂ) * Complex.I‖ ≤ s + ε := by
  calc ‖(s : ℂ) - (ε : ℂ) * Complex.I‖ ≤ ‖(s : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_sub_le _ _
    _ = s + ε := by simp [abs_of_nonneg hs, abs_of_nonneg hε]

/-- The multiplier of the weighted resolvent at a point where the weight equals `a`. -/
noncomputable def Gc (a ε : ℝ) : ℂ := (a : ℂ) * (((a * a : ℝ) : ℂ) - (ε : ℂ) * Complex.I)⁻¹ * (a : ℂ)

lemma Gn (a ε : ℝ) : ‖Gc a ε‖ = a * a / ‖((a * a : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖ := by
  unfold Gc
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  calc |a| * ‖((a * a : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖⁻¹ * |a|
      = (|a| * |a|) * ‖((a * a : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖⁻¹ := by ring
    _ = a * a / ‖((a * a : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖ := by
        rw [abs_mul_abs_self, div_eq_mul_inv]

lemma Gc_le_one (a ε : ℝ) (hε : 0 < ε) : ‖Gc a ε‖ ≤ 1 := by
  rw [Gn]
  have hz : 0 < ‖((a * a : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖ :=
    norm_pos_iff.mpr (z_ne _ _ hε)
  rw [div_le_one hz]
  exact s_le_norm _ _ (mul_self_nonneg a)

lemma Gc_diff (b : ℝ) (hb : 0 < b) (a : ℝ) (h1 : b / 2 ≤ a) (h2 : a ≤ b) :
    (1 / 2 : ℝ) ≤ ‖Gc a (b * b / 25) - Gc a (4 * (b * b))‖ := by
  have hs1 : b * b / 4 ≤ a * a := by nlinarith
  have hbb : 0 < b * b := mul_pos hb hb
  have hspos : 0 < a * a := by nlinarith
  have hε : 0 < 4 * (b * b) := by positivity
  have hδ : 0 < b * b / 25 := by positivity
  have hA : ‖Gc a (4 * (b * b))‖ ≤ 1 / 4 := by
    rw [Gn]
    calc a * a / ‖((a * a : ℝ) : ℂ) - ((4 * (b * b) : ℝ) : ℂ) * Complex.I‖
        ≤ a * a / (4 * (b * b)) :=
          div_le_div_of_nonneg_left hspos.le hε (eps_le_norm _ _ hε)
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ hε]
          nlinarith
  have hB : (25 / 29 : ℝ) ≤ ‖Gc a (b * b / 25)‖ := by
    rw [Gn]
    have hz : 0 < ‖((a * a : ℝ) : ℂ) - ((b * b / 25 : ℝ) : ℂ) * Complex.I‖ :=
      norm_pos_iff.mpr (z_ne _ _ hδ)
    calc (25 / 29 : ℝ) ≤ a * a / (a * a + b * b / 25) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ ≤ a * a / ‖((a * a : ℝ) : ℂ) - ((b * b / 25 : ℝ) : ℂ) * Complex.I‖ :=
          div_le_div_of_nonneg_left hspos.le hz (norm_le_add _ _ hspos.le hδ.le)
  have := norm_sub_norm_le (Gc a (b * b / 25)) (Gc a (4 * (b * b)))
  linarith

end OMA.Aux_mo_231544

open OMA.Aux_mo_231544 in
theorem OMA.solution : type_of% @OMA.S_mo_231544.main := by
  obtain ⟨W, hW⟩ := exists_isMul (fun x => (wr x : ℂ)) (Complex.measurable_ofReal.comp wr_meas) 1
    (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wr_pos x)]
      exact wr_le_one x)
  obtain ⟨T, hT⟩ := exists_isMul (fun x => ((wr x * wr x : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (wr_meas.mul wr_meas)) 1
    (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (wr_pos x) (wr_pos x))]
      nlinarith [wr_pos x, wr_le_one x])
  have key : ∀ ε : ℝ, 0 < ε →
      IsMul (W * Ring.inverse (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * W)
        (fun x => Gc (wr x) ε) := by
    intro ε hε
    obtain ⟨R, hR⟩ := exists_isMul
      (fun x => (((wr x * wr x : ℝ) : ℂ) - (ε : ℂ) * Complex.I)⁻¹)
      (((Complex.measurable_ofReal.comp (wr_meas.mul wr_meas)).sub measurable_const).inv) ε⁻¹
      (fun x => by
        rw [norm_inv]
        exact inv_anti₀ hε (eps_le_norm _ _ hε))
    have hD : IsMul (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H))
        (fun x => ((wr x * wr x : ℝ) : ℂ) - (ε : ℂ) * Complex.I) := hT.sub (isMul_const _)
    have h1 : (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * R = 1 :=
      (hD.mul hR).unique (isMul_one_of fun x => mul_inv_cancel₀ (z_ne _ _ hε))
    have h2 : R * (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) = 1 :=
      (hR.mul hD).unique (isMul_one_of fun x => inv_mul_cancel₀ (z_ne _ _ hε))
    have hu : IsUnit (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) :=
      isUnit_iff_exists.mpr ⟨R, h1, h2⟩
    have hinv : Ring.inverse (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) = R := by
      calc Ring.inverse (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H))
          = Ring.inverse (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H))
              * ((T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * R) := by rw [h1, mul_one]
        _ = R := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    rw [hinv]
    exact (hW.mul hR).mul hW
  refine ⟨T, W, hT.isSelfAdjoint (fun x => Complex.conj_ofReal _), hW, ?_, ?_⟩
  · intro ε hε _
    exact (key ε hε).norm_le zero_le_one (fun x => Gc_le_one _ _ hε)
  · rintro ⟨L, hL⟩
    have hev := Metric.tendsto_nhds.mp hL (1 / 10) (by norm_num)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη, hball⟩ := hev
    have hb : 0 < min 1 (η / 8) := lt_min one_pos (by positivity)
    have hb1 : min 1 (η / 8) ≤ 1 := min_le_left _ _
    have hb2 : min 1 (η / 8) ≤ η / 8 := min_le_right _ _
    generalize min 1 (η / 8) = b at hb hb1 hb2
    have hbb : b * b ≤ b := by nlinarith
    have hε : 0 < 4 * (b * b) := by positivity
    have hδ : 0 < b * b / 25 := by positivity
    have d1 := hball (y := 4 * (b * b))
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; linarith) hε
    have d2 := hball (y := b * b / 25)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith) hδ
    have hlt := dist_triangle_right
      (W * Ring.inverse (T - (((b * b / 25 : ℝ) : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * W)
      (W * Ring.inverse (T - (((4 * (b * b) : ℝ) : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * W) L
    rw [dist_eq_norm] at hlt
    have hinv1 : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr hb1
    have hge : (1 / 2 : ℝ) ≤ ‖W * Ring.inverse
          (T - (((b * b / 25 : ℝ) : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * W
        - W * Ring.inverse
          (T - (((4 * (b * b) : ℝ) : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * W‖ := by
      refine ((key _ hδ).sub (key _ hε)).le_norm (by norm_num) (b⁻¹ - 1) (fun x hx => ?_)
      have hx0 : 0 ≤ x := by linarith [hx.1]
      have hpos : 0 < 1 + |x| := by positivity
      refine Gc_diff b hb (wr x) ?_ ?_
      · unfold wr
        rw [abs_of_nonneg hx0]
        have h2b : 1 + x ≤ 2 * b⁻¹ := by linarith [hx.2]
        have : (2 * b⁻¹)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) h2b
        rw [mul_inv, inv_inv] at this
        linarith
      · unfold wr
        rw [abs_of_nonneg hx0]
        have : (1 + x)⁻¹ ≤ (b⁻¹)⁻¹ := inv_anti₀ (by positivity) (by linarith [hx.1])
        rwa [inv_inv] at this
    linarith
