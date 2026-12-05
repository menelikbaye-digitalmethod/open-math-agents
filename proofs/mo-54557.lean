import OMAStatements.S_mo_54557

open OMA.S_mo_54557 MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace OMA_mo_54557_Proof

private lemma probMeasure_isProb {H : ℝ → ℝ}
    (hH_prob : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-H x)) = 1) :
    IsProbabilityMeasure (probMeasure H) :=
  ⟨by simp [probMeasure, withDensity_apply, hH_prob]⟩

private lemma hasDerivAt_antideriv {h : ℝ → ℝ} (hh_cont : Continuous h) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, h t) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hh_cont.intervalIntegrable 0 x)
    (hh_cont.stronglyMeasurableAtFilter _ _)
    hh_cont.continuousAt

private lemma hasDerivAt_centeredAntideriv {H h : ℝ → ℝ} (hh_cont : Continuous h) (x : ℝ) :
    HasDerivAt (centeredAntideriv H h) (h x) x :=
  (hasDerivAt_antideriv hh_cont x).sub_const _

private lemma contDiff_centeredAntideriv {H h : ℝ → ℝ} (hh_smooth : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (centeredAntideriv H h) := by
  have hh_cont : Continuous h := hh_smooth.continuous
  have hderiv : ∀ x, HasDerivAt (centeredAntideriv H h) (h x) x :=
    hasDerivAt_centeredAntideriv hh_cont
  have hdiff : Differentiable ℝ (centeredAntideriv H h) := fun x => (hderiv x).differentiableAt
  have hderiv_eq : deriv (centeredAntideriv H h) = h := funext fun x => (hderiv x).deriv
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.2 hdiff.continuous
  | succ m =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun hm => absurd hm (by simp), ?_⟩
    rw [hderiv_eq]
    exact hh_smooth.of_le (WithTop.coe_le_coe.2 le_top)

private lemma integrable_mul_density_iff {H f : ℝ → ℝ} (hH_cont : Continuous H) :
    Integrable f (probMeasure H) ↔ Integrable (fun x => f x * Real.exp (-H x)) volume := by
  let d : ℝ → NNReal := fun x => Real.toNNReal (Real.exp (-H x))
  have hd_meas : Measurable d := (Real.continuous_exp.comp hH_cont.neg).measurable.real_toNNReal
  change Integrable f (volume.withDensity fun x => (d x : ℝ≥0∞)) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀ hd_meas.aemeasurable]
  refine integrable_congr (ae_of_all _ fun x => ?_)
  simp [d, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]

private lemma integral_probMeasure_eq {H f : ℝ → ℝ} (hH_cont : Continuous H) :
    ∫ x, f x ∂(probMeasure H) = ∫ x, f x * Real.exp (-H x) := by
  have hmeas : Measurable (fun x => ENNReal.ofReal (Real.exp (-H x))) :=
    (Real.continuous_exp.comp hH_cont.neg).measurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (Real.exp (-H x)) < (⊤ : ℝ≥0∞) :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [probMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  congr 1
  ext x
  simp [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

private lemma lintegral_probMeasure_eq {H : ℝ → ℝ} (hH_cont : Continuous H)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(probMeasure H) = ∫⁻ x, g x * ENNReal.ofReal (Real.exp (-H x)) := by
  have hmeas : Measurable (fun x => ENNReal.ofReal (Real.exp (-H x))) :=
    (Real.continuous_exp.comp hH_cont.neg).measurable.ennreal_ofReal
  rw [probMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas hg]
  congr 1
  ext x
  exact mul_comm _ _

private lemma lintegral_probMeasure_set_eq {H : ℝ → ℝ} (hH_cont : Continuous H)
    {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in s, g x ∂(probMeasure H) = ∫⁻ x in s, g x * ENNReal.ofReal (Real.exp (-H x)) := by
  rw [← lintegral_indicator hs, ← lintegral_indicator hs,
    lintegral_probMeasure_eq hH_cont (hg.indicator hs)]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

private lemma integral_pos_of_continuous_pos {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ x, 0 < g x) (hg_int : Integrable g volume) :
    0 < ∫ x, g x := by
  have h1 : 0 < ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_pos (by norm_num) hg_cont.continuousOn
      (fun x _ => (hg_pos x).le) ⟨0, by simp, hg_pos 0⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h1
  exact lt_of_lt_of_le h1 (setIntegral_le_integral hg_int (ae_of_all _ fun x => (hg_pos x).le))

private lemma exists_zero_centeredAntideriv {H h : ℝ → ℝ}
    (hH_cont : Continuous H)
    (hH_prob : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-H x)) = 1)
    (hh_cont : Continuous h)
    (hh_pos : ∀ x, 0 < h x)
    (hΦ_int : Integrable (fun x : ℝ => ∫ t in (0 : ℝ)..x, h t) (probMeasure H)) :
    ∃ x₀ : ℝ, centeredAntideriv H h x₀ = 0 := by
  have : IsProbabilityMeasure (probMeasure H) := probMeasure_isProb hH_prob
  set Φ := centeredAntideriv H h
  have hderiv : ∀ x, HasDerivAt Φ (h x) x := hasDerivAt_centeredAntideriv hh_cont
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hderiv x).continuousAt
  have hΦ_mono : StrictMono Φ :=
    strictMono_of_deriv_pos fun x => by rw [(hderiv x).deriv]; exact hh_pos x
  have hΦ_int' : Integrable Φ (probMeasure H) := hΦ_int.sub (integrable_const _)
  have hΦ_mean : ∫ x, Φ x ∂(probMeasure H) = 0 := by
    change ∫ x, ((∫ t in (0 : ℝ)..x, h t) -
      ∫ y, (∫ t in (0 : ℝ)..y, h t) ∂(probMeasure H)) ∂(probMeasure H) = 0
    rw [integral_sub hΦ_int (integrable_const _), integral_const]
    simp [probReal_univ]
  have hΦρ_int : Integrable (fun x => Φ x * Real.exp (-H x)) volume :=
    (integrable_mul_density_iff hH_cont).1 hΦ_int'
  have hΦρ_zero : ∫ x, Φ x * Real.exp (-H x) = 0 := by
    rw [← integral_probMeasure_eq hH_cont]; exact hΦ_mean
  by_contra hno
  push Not at hno
  rcases lt_or_gt_of_ne (hno 0) with h0 | h0
  · have hall : ∀ x, Φ x < 0 := by
      intro x
      by_contra hx
      push Not at hx
      have h0x : 0 ≤ x := by
        by_contra hlt
        push Not at hlt
        linarith [hΦ_mono hlt]
      have hmem : (0 : ℝ) ∈ Set.Icc (Φ 0) (Φ x) := ⟨h0.le, hx⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0x hΦ_cont.continuousOn hmem
      exact hno c hc
    have hpos : 0 < ∫ x, (-Φ x) * Real.exp (-H x) :=
      integral_pos_of_continuous_pos
        (hΦ_cont.neg.mul (Real.continuous_exp.comp hH_cont.neg))
        (fun x => mul_pos (neg_pos.2 (hall x)) (Real.exp_pos _))
        (by simpa [neg_mul] using hΦρ_int.neg)
    have hzero : ∫ x, (-Φ x) * Real.exp (-H x) = 0 := by
      simp only [neg_mul, integral_neg, hΦρ_zero, neg_zero]
    linarith
  · have hall : ∀ x, 0 < Φ x := by
      intro x
      by_contra hx
      push Not at hx
      have hx0 : x ≤ 0 := by
        by_contra hgt
        push Not at hgt
        linarith [hΦ_mono hgt]
      have hmem : (0 : ℝ) ∈ Set.Icc (Φ x) (Φ 0) := ⟨hx, h0.le⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc hx0 hΦ_cont.continuousOn hmem
      exact hno c hc
    have hpos : 0 < ∫ x, Φ x * Real.exp (-H x) :=
      integral_pos_of_continuous_pos
        (hΦ_cont.mul (Real.continuous_exp.comp hH_cont.neg))
        (fun x => mul_pos (hall x) (Real.exp_pos _))
        hΦρ_int
    linarith

private noncomputable def tailV (H h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, centeredAntideriv H h t * Real.exp (-H t)

private lemma tailV_eq_neg_Iic {H h : ℝ → ℝ}
    (hΦρ_int : Integrable (fun t => centeredAntideriv H h t * Real.exp (-H t)) volume)
    (hΦρ_zero : ∫ t, centeredAntideriv H h t * Real.exp (-H t) = 0)
    (x : ℝ) :
    tailV H h x = ∫ t in Set.Iic x, (-centeredAntideriv H h t) * Real.exp (-H t) := by
  have hsum :
      (∫ t in Set.Iic x, centeredAntideriv H h t * Real.exp (-H t)) +
        (∫ t in Set.Ioi x, centeredAntideriv H h t * Real.exp (-H t)) =
      ∫ t, centeredAntideriv H h t * Real.exp (-H t) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hΦρ_int.integrableOn hΦρ_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ t in Set.Iic x, (-centeredAntideriv H h t) * Real.exp (-H t) =
      - ∫ t in Set.Iic x, centeredAntideriv H h t * Real.exp (-H t) := by
    simp only [neg_mul, integral_neg]
  rw [tailV, hneg]
  linarith

private lemma tailV_pos {H h : ℝ → ℝ}
    (hH_cont : Continuous H) (hh_cont : Continuous h) (hh_pos : ∀ x, 0 < h x)
    (hΦρ_int : Integrable (fun t => centeredAntideriv H h t * Real.exp (-H t)) volume)
    (hΦρ_zero : ∫ t, centeredAntideriv H h t * Real.exp (-H t) = 0)
    {x₀ : ℝ} (hx₀ : centeredAntideriv H h x₀ = 0) (x : ℝ) :
    0 < tailV H h x := by
  set Φ := centeredAntideriv H h
  have hderiv : ∀ y, HasDerivAt Φ (h y) y := hasDerivAt_centeredAntideriv hh_cont
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.2 fun y => (hderiv y).continuousAt
  have hΦ_mono : StrictMono Φ :=
    strictMono_of_deriv_pos fun y => by rw [(hderiv y).deriv]; exact hh_pos y
  have hcont_g : Continuous (fun t => Φ t * Real.exp (-H t)) :=
    hΦ_cont.mul (Real.continuous_exp.comp hH_cont.neg)
  rcases le_or_gt x₀ x with hle | hlt
  · have hpos_on : ∀ t ∈ Set.Ioi x, 0 < Φ t * Real.exp (-H t) := fun t ht =>
      mul_pos (hx₀ ▸ hΦ_mono (lt_of_le_of_lt hle ht)) (Real.exp_pos _)
    have h1 : 0 < ∫ t in (x + 1)..(x + 2), Φ t * Real.exp (-H t) :=
      intervalIntegral.integral_pos (by linarith) hcont_g.continuousOn
        (fun t ht => (hpos_on t (by change x < t; linarith [ht.1])).le)
        ⟨x + 1, by simp, hpos_on (x + 1) (by change x < x + 1; linarith)⟩
    rw [intervalIntegral.integral_of_le (by linarith : x + 1 ≤ x + 2)] at h1
    have hsub : Set.Ioc (x + 1) (x + 2) ⊆ Set.Ioi x := fun t ht => by
      simp only [Set.mem_Ioc, Set.mem_Ioi] at ht ⊢; linarith
    refine lt_of_lt_of_le h1 (setIntegral_mono_set hΦρ_int.integrableOn ?_ hsub.eventuallyLE)
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => (hpos_on t ht).le)
  · rw [tailV_eq_neg_Iic hΦρ_int hΦρ_zero x]
    have hpos_on : ∀ t ∈ Set.Iic x, 0 < (-Φ t) * Real.exp (-H t) := fun t ht =>
      mul_pos (neg_pos.2 (hx₀ ▸ hΦ_mono (lt_of_le_of_lt ht hlt))) (Real.exp_pos _)
    have hcont_ng : Continuous (fun t => (-Φ t) * Real.exp (-H t)) :=
      hΦ_cont.neg.mul (Real.continuous_exp.comp hH_cont.neg)
    have h1 : 0 < ∫ t in (x - 1)..x, (-Φ t) * Real.exp (-H t) :=
      intervalIntegral.integral_pos (by linarith) hcont_ng.continuousOn
        (fun t ht => (hpos_on t (by change t ≤ x; linarith [ht.2])).le)
        ⟨x, by simp, hpos_on x (Set.mem_Iic.2 le_rfl)⟩
    rw [intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x)] at h1
    have hsub : Set.Ioc (x - 1) x ⊆ Set.Iic x := fun t ht => ht.2
    have hng_int : Integrable (fun t => (-Φ t) * Real.exp (-H t)) volume := by
      simpa [neg_mul] using hΦρ_int.neg
    refine lt_of_lt_of_le h1 (setIntegral_mono_set hng_int.integrableOn ?_ hsub.eventuallyLE)
    exact (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun t ht => (hpos_on t ht).le)

private lemma tailV_eq_sub_intervalIntegral {H h : ℝ → ℝ}
    (hΦρ_int : Integrable (fun t => centeredAntideriv H h t * Real.exp (-H t)) volume)
    (x : ℝ) :
    tailV H h x = tailV H h 0 - ∫ t in (0 : ℝ)..x, centeredAntideriv H h t * Real.exp (-H t) := by
  set g := fun t => centeredAntideriv H h t * Real.exp (-H t)
  change ∫ t in Set.Ioi x, g t = (∫ t in Set.Ioi (0 : ℝ), g t) - ∫ t in (0 : ℝ)..x, g t
  rcases le_total 0 x with h0x | hx0
  · rw [intervalIntegral.integral_of_le h0x]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi_same
    have hunion : Set.Ioc (0 : ℝ) x ∪ Set.Ioi x = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi h0x
    have hsum : (∫ t in Set.Ioc (0 : ℝ) x, g t) + (∫ t in Set.Ioi x, g t) =
        ∫ t in Set.Ioi (0 : ℝ), g t := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hΦρ_int.integrableOn hΦρ_int.integrableOn,
        hunion]
    linarith
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx0]
    have hdisj : Disjoint (Set.Ioc x (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Ioc_disjoint_Ioi_same
    have hunion : Set.Ioc x (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.Ioi x := Set.Ioc_union_Ioi_eq_Ioi hx0
    have hsum : (∫ t in Set.Ioc x (0 : ℝ), g t) + (∫ t in Set.Ioi (0 : ℝ), g t) =
        ∫ t in Set.Ioi x, g t := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hΦρ_int.integrableOn hΦρ_int.integrableOn,
        hunion]
    linarith

private lemma hasDerivAt_tailV {H h : ℝ → ℝ}
    (hH_cont : Continuous H) (hh_cont : Continuous h)
    (hΦρ_int : Integrable (fun t => centeredAntideriv H h t * Real.exp (-H t)) volume) (x : ℝ) :
    HasDerivAt (tailV H h) (-(centeredAntideriv H h x * Real.exp (-H x))) x := by
  have hΦ_cont : Continuous (centeredAntideriv H h) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_centeredAntideriv hh_cont y).continuousAt
  have hg_cont : Continuous (fun t => centeredAntideriv H h t * Real.exp (-H t)) :=
    hΦ_cont.mul (Real.continuous_exp.comp hH_cont.neg)
  have heq : tailV H h = fun y =>
      tailV H h 0 - ∫ t in (0 : ℝ)..y, centeredAntideriv H h t * Real.exp (-H t) :=
    funext (tailV_eq_sub_intervalIntegral hΦρ_int)
  rw [heq]
  exact (hasDerivAt_antideriv hg_cont x).const_sub (tailV H h 0)

private lemma hasWeightedPoincare_optimalWeight {H h : ℝ → ℝ}
    (hH_cont : Continuous H)
    (hH_prob : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-H x)) = 1)
    (hh_cont : Continuous h)
    (hh_pos : ∀ x, 0 < h x)
    {x₀ : ℝ} (hx₀ : centeredAntideriv H h x₀ = 0)
    (hV_pos : ∀ x, 0 < tailV H h x)
    (hV_deriv : ∀ x, HasDerivAt (tailV H h) (-(centeredAntideriv H h x * Real.exp (-H x))) x) :
    HasWeightedPoincare (probMeasure H) (optimalWeight H h) := by
  have : IsProbabilityMeasure (probMeasure H) := probMeasure_isProb hH_prob
  set π := probMeasure H
  set ρ := fun x => Real.exp (-H x)
  set Φ := centeredAntideriv H h
  set V := tailV H h
  set w₀ := optimalWeight H h
  have hρ_cont : Continuous ρ := Real.continuous_exp.comp hH_cont.neg
  have hρ_pos : ∀ x, 0 < ρ x := fun x => Real.exp_pos _
  have hΦ_deriv : ∀ x, HasDerivAt Φ (h x) x := hasDerivAt_centeredAntideriv hh_cont
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ_deriv x).continuousAt
  have hΦ_mono : StrictMono Φ :=
    strictMono_of_deriv_pos fun x => by rw [(hΦ_deriv x).deriv]; exact hh_pos x
  have hV_cont : Continuous V := continuous_iff_continuousAt.2 fun x => (hV_deriv x).continuousAt
  have hw₀_sq : ∀ x, (w₀ x) ^ 2 = V x / (h x * ρ x) := fun x =>
    Real.sq_sqrt (div_nonneg (hV_pos x).le (mul_pos (hh_pos x) (hρ_pos x)).le)
  have hw₀_V : ∀ x, (w₀ x) ^ 2 * h x * ρ x = V x := fun x => by
    rw [hw₀_sq x, mul_assoc, div_mul_cancel₀ _ (mul_pos (hh_pos x) (hρ_pos x)).ne']
  have hw₀_cont : Continuous w₀ :=
    Real.continuous_sqrt.comp (hV_cont.div (hh_cont.mul hρ_cont) fun x =>
      (mul_pos (hh_pos x) (hρ_pos x)).ne')
  intro φ hφ_smooth hφ_int hφ_mean
  set f := fun x => φ x - φ x₀
  have hφ_deriv : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ_smooth.differentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) x).hasDerivAt
  have hf_deriv : ∀ x, HasDerivAt f (deriv φ x) x := fun x => (hφ_deriv x).sub_const (φ x₀)
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf_deriv x).continuousAt
  have hφ'_cont : Continuous (deriv φ) :=
    (hφ_smooth.continuous_deriv (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  have hf_x₀ : f x₀ = 0 := sub_self (φ x₀)
  set B := fun x => (f x) ^ 2 / Φ x * V x
  set B' := fun x =>
    (2 * f x * deriv φ x * Φ x - (f x) ^ 2 * h x) / (Φ x) ^ 2 * V x +
      (f x) ^ 2 / Φ x * (-(Φ x * ρ x))
  have hB_deriv : ∀ x, x ≠ x₀ → HasDerivAt B (B' x) x := fun x hx => by
    have hΦne : Φ x ≠ 0 := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact (hx₀ ▸ hΦ_mono hlt).ne
      · exact (hx₀ ▸ hΦ_mono hgt).ne'
    have h1 : HasDerivAt (fun y => (f y) ^ 2) (2 * f x * deriv φ x) x := by
      have hsq : HasDerivAt (fun y => f y * f y) (deriv φ x * f x + f x * deriv φ x) x :=
        (hf_deriv x).fun_mul (hf_deriv x)
      have heq : (fun y => (f y) ^ 2) = fun y => f y * f y := funext fun y => sq (f y)
      rw [heq]
      exact hsq.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => (f y) ^ 2 / Φ y)
        ((2 * f x * deriv φ x * Φ x - (f x) ^ 2 * h x) / (Φ x) ^ 2) x :=
      h1.div (hΦ_deriv x) hΦne
    exact h2.mul (hV_deriv x)
  set D := fun x => ((deriv φ x) ^ 2 * (w₀ x) ^ 2 - (f x) ^ 2) * ρ x
  have hD_cont : Continuous D :=
    (((hφ'_cont.pow 2).mul (hw₀_cont.pow 2)).sub (hf_cont.pow 2)).mul hρ_cont
  have hB'_le : ∀ x, x ≠ x₀ → B' x ≤ D x := fun x hx => by
    have hΦne : Φ x ≠ 0 := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact (hx₀ ▸ hΦ_mono hlt).ne
      · exact (hx₀ ▸ hΦ_mono hgt).ne'
    have hsq_nonneg : 0 ≤ (deriv φ x - f x * h x / Φ x) ^ 2 * (w₀ x) ^ 2 * ρ x :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hρ_pos x).le
    have hdiff : D x - B' x = (deriv φ x - f x * h x / Φ x) ^ 2 * (w₀ x) ^ 2 * ρ x := by
      simp only [D, B']
      rw [← hw₀_V x]
      field_simp [hΦne]
      ring
    linarith
  have hB_tendsto : Tendsto B (𝓝[≠] x₀) (𝓝 0) := by
    have hslope_f : Tendsto (slope f x₀) (𝓝[≠] x₀) (𝓝 (deriv φ x₀)) :=
      hasDerivAt_iff_tendsto_slope.1 (hf_deriv x₀)
    have hslope_Φ : Tendsto (slope Φ x₀) (𝓝[≠] x₀) (𝓝 (h x₀)) :=
      hasDerivAt_iff_tendsto_slope.1 (hΦ_deriv x₀)
    have hf_lim : Tendsto f (𝓝[≠] x₀) (𝓝 0) :=
      (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hf_x₀])
    have hV_lim : Tendsto V (𝓝[≠] x₀) (𝓝 (V x₀)) :=
      hV_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun x => f x * (slope f x₀ x / slope Φ x₀ x) * V x) (𝓝[≠] x₀)
        (𝓝 (0 * (deriv φ x₀ / h x₀) * V x₀)) :=
      (hf_lim.mul (hslope_f.div hslope_Φ (hh_pos x₀).ne')).mul hV_lim
    rw [zero_mul, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxsub : x - x₀ ≠ 0 := sub_ne_zero.2 hx
    have hΦne : Φ x ≠ 0 := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact (hx₀ ▸ hΦ_mono hlt).ne
      · exact (hx₀ ▸ hΦ_mono hgt).ne'
    simp only [B, slope_def_field, hf_x₀, hx₀, sub_zero]
    field_simp [hxsub, hΦne]
  have hright : ∀ R : ℝ, x₀ < R → 0 ≤ ∫ x in x₀..R, D x := fun R hR => by
    have hineq : ∀ a ∈ Set.Ioo x₀ R, -B a ≤ ∫ x in a..R, D x := fun a ha => by
      have haR : a ≤ R := ha.2.le
      have hne_on : ∀ x ∈ Set.uIcc a R, x ≠ x₀ := fun x hx => by
        rw [Set.uIcc_of_le haR] at hx
        exact (lt_of_lt_of_le ha.1 hx.1).ne'
      have hΦne_on : ∀ x ∈ Set.uIcc a R, Φ x ≠ 0 := fun x hx => by
        rw [Set.uIcc_of_le haR] at hx
        exact (hx₀ ▸ hΦ_mono (lt_of_lt_of_le ha.1 hx.1)).ne'
      have hB'_contOn : ContinuousOn B' (Set.uIcc a R) := by
        have hnum : ContinuousOn (fun x => 2 * f x * deriv φ x * Φ x - (f x) ^ 2 * h x)
            (Set.uIcc a R) :=
          (((((continuous_const.mul hf_cont).mul hφ'_cont).mul hΦ_cont).sub
            ((hf_cont.pow 2).mul hh_cont))).continuousOn
        have hden : ContinuousOn (fun x => (Φ x) ^ 2) (Set.uIcc a R) := (hΦ_cont.pow 2).continuousOn
        have h1 : ContinuousOn (fun x => (2 * f x * deriv φ x * Φ x - (f x) ^ 2 * h x) /
            (Φ x) ^ 2 * V x) (Set.uIcc a R) :=
          (hnum.div hden fun x hx => pow_ne_zero 2 (hΦne_on x hx)).mul hV_cont.continuousOn
        have h2 : ContinuousOn (fun x => (f x) ^ 2 / Φ x * (-(Φ x * ρ x))) (Set.uIcc a R) :=
          ((hf_cont.pow 2).continuousOn.div hΦ_cont.continuousOn hΦne_on).mul
            (hΦ_cont.mul hρ_cont).neg.continuousOn
        exact h1.add h2
      have hftc : ∫ x in a..R, B' x = B R - B a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hB_deriv x (hne_on x hx))
          (hB'_contOn.intervalIntegrable)
      have hmono : ∫ x in a..R, B' x ≤ ∫ x in a..R, D x :=
        intervalIntegral.integral_mono_on haR hB'_contOn.intervalIntegrable
          (hD_cont.intervalIntegrable a R)
          fun x hx => hB'_le x (hne_on x (Set.uIcc_of_le haR ▸ hx))
      have hBR : 0 ≤ B R :=
        mul_nonneg (div_nonneg (sq_nonneg _) (hx₀ ▸ hΦ_mono hR).le) (hV_pos R).le
      linarith
    have hlhs : Tendsto (fun a => -B a) (𝓝[>] x₀) (𝓝 0) := by
      have h1 : Tendsto B (𝓝[>] x₀) (𝓝 0) :=
        hB_tendsto.mono_left (nhdsWithin_mono x₀ fun x (hx : x₀ < x) => ne_of_gt hx)
      rw [← neg_zero]
      exact h1.neg
    have hrhs : Tendsto (fun a => ∫ x in a..R, D x) (𝓝[>] x₀) (𝓝 (∫ x in x₀..R, D x)) := by
      have hcont_int : Continuous (fun a => ∫ x in a..R, D x) := by
        have heq : (fun a => ∫ x in a..R, D x) =
            fun a => (∫ x in (0 : ℝ)..R, D x) - ∫ x in (0 : ℝ)..a, D x := by
          ext a
          exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
            (hD_cont.intervalIntegrable 0 a) (hD_cont.intervalIntegrable a R))
        rw [heq]
        exact continuous_const.sub
          (continuous_iff_continuousAt.2 fun y => (hasDerivAt_antideriv hD_cont y).continuousAt)
      exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ a in 𝓝[>] x₀, -B a ≤ ∫ x in a..R, D x := by
      filter_upwards [Ioo_mem_nhdsGT hR] with a ha
      exact hineq a ha
    exact le_of_tendsto_of_tendsto hlhs hrhs hev
  have hleft : ∀ L : ℝ, L < x₀ → 0 ≤ ∫ x in L..x₀, D x := fun L hL => by
    have hineq : ∀ b ∈ Set.Ioo L x₀, B b ≤ ∫ x in L..b, D x := fun b hb => by
      have hLb : L ≤ b := hb.1.le
      have hne_on : ∀ x ∈ Set.uIcc L b, x ≠ x₀ := fun x hx => by
        rw [Set.uIcc_of_le hLb] at hx
        exact (lt_of_le_of_lt hx.2 hb.2).ne
      have hΦne_on : ∀ x ∈ Set.uIcc L b, Φ x ≠ 0 := fun x hx => by
        rw [Set.uIcc_of_le hLb] at hx
        exact (hx₀ ▸ hΦ_mono (lt_of_le_of_lt hx.2 hb.2)).ne
      have hB'_contOn : ContinuousOn B' (Set.uIcc L b) := by
        have hnum : ContinuousOn (fun x => 2 * f x * deriv φ x * Φ x - (f x) ^ 2 * h x)
            (Set.uIcc L b) :=
          (((((continuous_const.mul hf_cont).mul hφ'_cont).mul hΦ_cont).sub
            ((hf_cont.pow 2).mul hh_cont))).continuousOn
        have hden : ContinuousOn (fun x => (Φ x) ^ 2) (Set.uIcc L b) := (hΦ_cont.pow 2).continuousOn
        have h1 : ContinuousOn (fun x => (2 * f x * deriv φ x * Φ x - (f x) ^ 2 * h x) /
            (Φ x) ^ 2 * V x) (Set.uIcc L b) :=
          (hnum.div hden fun x hx => pow_ne_zero 2 (hΦne_on x hx)).mul hV_cont.continuousOn
        have h2 : ContinuousOn (fun x => (f x) ^ 2 / Φ x * (-(Φ x * ρ x))) (Set.uIcc L b) :=
          ((hf_cont.pow 2).continuousOn.div hΦ_cont.continuousOn hΦne_on).mul
            (hΦ_cont.mul hρ_cont).neg.continuousOn
        exact h1.add h2
      have hftc : ∫ x in L..b, B' x = B b - B L :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hB_deriv x (hne_on x hx))
          (hB'_contOn.intervalIntegrable)
      have hmono : ∫ x in L..b, B' x ≤ ∫ x in L..b, D x :=
        intervalIntegral.integral_mono_on hLb hB'_contOn.intervalIntegrable
          (hD_cont.intervalIntegrable L b)
          fun x hx => hB'_le x (hne_on x (Set.uIcc_of_le hLb ▸ hx))
      have hBL : B L ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hx₀ ▸ hΦ_mono hL).le) (hV_pos L).le
      linarith
    have hlhs : Tendsto B (𝓝[<] x₀) (𝓝 0) :=
      hB_tendsto.mono_left (nhdsWithin_mono x₀ fun x hx => ne_of_lt hx)
    have hrhs : Tendsto (fun b => ∫ x in L..b, D x) (𝓝[<] x₀) (𝓝 (∫ x in L..x₀, D x)) := by
      have hcont_int : Continuous (fun b => ∫ x in L..b, D x) := by
        have heq : (fun b => ∫ x in L..b, D x) =
            fun b => (∫ x in (0 : ℝ)..b, D x) - ∫ x in (0 : ℝ)..L, D x := by
          ext b
          exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
            (hD_cont.intervalIntegrable 0 L) (hD_cont.intervalIntegrable L b))
        rw [heq]
        exact (continuous_iff_continuousAt.2 fun y =>
          (hasDerivAt_antideriv hD_cont y).continuousAt).sub continuous_const
      exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ b in 𝓝[<] x₀, B b ≤ ∫ x in L..b, D x := by
      filter_upwards [Ioo_mem_nhdsLT hL] with b hb
      exact hineq b hb
    exact le_of_tendsto_of_tendsto hlhs hrhs hev
  have hinterval : ∀ n : ℕ,
      ∫⁻ x in Set.Ioc (x₀ - (n + 1 : ℝ)) (x₀ + (n + 1 : ℝ)), ENNReal.ofReal ((f x) ^ 2) ∂π ≤
        ∫⁻ x, ENNReal.ofReal ((deriv φ x) ^ 2 * (w₀ x) ^ 2) ∂π := fun n => by
    set L : ℝ := x₀ - (n + 1 : ℝ)
    set R : ℝ := x₀ + (n + 1 : ℝ)
    have hL : L < x₀ := by simp only [L]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR : x₀ < R := by simp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hLR : L ≤ R := (hL.trans hR).le
    have hD_nonneg : 0 ≤ ∫ x in L..R, D x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hD_cont.intervalIntegrable L x₀) (hD_cont.intervalIntegrable x₀ R)]
      exact add_nonneg (hleft L hL) (hright R hR)
    have hcont1 : Continuous (fun x => (deriv φ x) ^ 2 * (w₀ x) ^ 2 * ρ x) :=
      ((hφ'_cont.pow 2).mul (hw₀_cont.pow 2)).mul hρ_cont
    have hcont2 : Continuous (fun x => (f x) ^ 2 * ρ x) := (hf_cont.pow 2).mul hρ_cont
    have hsub_int :
        ∫ x in L..R, D x =
          (∫ x in L..R, (deriv φ x) ^ 2 * (w₀ x) ^ 2 * ρ x) - ∫ x in L..R, (f x) ^ 2 * ρ x := by
      rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable L R)
        (hcont2.intervalIntegrable L R)]
      congr 1; ext x; simp only [D]; ring
    have hle_real : ∫ x in Set.Ioc L R, (f x) ^ 2 * ρ x ≤
        ∫ x in Set.Ioc L R, (deriv φ x) ^ 2 * (w₀ x) ^ 2 * ρ x := by
      rw [← intervalIntegral.integral_of_le hLR, ← intervalIntegral.integral_of_le hLR]
      linarith
    have hle_enn : ENNReal.ofReal (∫ x in Set.Ioc L R, (f x) ^ 2 * ρ x) ≤
        ENNReal.ofReal (∫ x in Set.Ioc L R, (deriv φ x) ^ 2 * (w₀ x) ^ 2 * ρ x) :=
      ENNReal.ofReal_le_ofReal hle_real
    rw [ofReal_integral_eq_lintegral_ofReal hcont2.integrableOn_Ioc
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hρ_pos x).le),
      ofReal_integral_eq_lintegral_ofReal hcont1.integrableOn_Ioc
        (ae_of_all _ fun x => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hρ_pos x).le)]
      at hle_enn
    have hf2_meas : Measurable (fun x => ENNReal.ofReal ((f x) ^ 2)) :=
      (hf_cont.pow 2).measurable.ennreal_ofReal
    have hlhs_eq : ∫⁻ x in Set.Ioc L R, ENNReal.ofReal ((f x) ^ 2) ∂π =
        ∫⁻ x in Set.Ioc L R, ENNReal.ofReal ((f x) ^ 2 * ρ x) := by
      rw [lintegral_probMeasure_set_eq hH_cont measurableSet_Ioc hf2_meas]
      congr 1; ext x
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have hφw_meas : Measurable (fun x => ENNReal.ofReal ((deriv φ x) ^ 2 * (w₀ x) ^ 2)) :=
      ((hφ'_cont.pow 2).mul (hw₀_cont.pow 2)).measurable.ennreal_ofReal
    have hrhs_eq : ∫⁻ x in Set.Ioc L R, ENNReal.ofReal ((deriv φ x) ^ 2 * (w₀ x) ^ 2) ∂π =
        ∫⁻ x in Set.Ioc L R, ENNReal.ofReal ((deriv φ x) ^ 2 * (w₀ x) ^ 2 * ρ x) := by
      rw [lintegral_probMeasure_set_eq hH_cont measurableSet_Ioc hφw_meas]
      congr 1; ext x
      rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [← hlhs_eq, ← hrhs_eq] at hle_enn
    exact hle_enn.trans (setLIntegral_le_lintegral _ _)
  have hf_le : ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂π ≤
      ∫⁻ x, ENNReal.ofReal ((deriv φ x) ^ 2 * (w₀ x) ^ 2) ∂π := by
    let s : ℕ → Set ℝ := fun n => Set.Ioc (x₀ - (n + 1 : ℝ)) (x₀ + (n + 1 : ℝ))
    have hs_mono : Monotone s := fun m n hmn x hx => by
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs_union : ⋃ n : ℕ, s n = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, s, Set.mem_Ioc]
      obtain ⟨n, hn⟩ := exists_nat_gt |x - x₀|
      refine ⟨n, ?_, ?_⟩
      · have := (abs_lt.1 hn).1; linarith
      · have := (abs_lt.1 hn).2; linarith
    have hsup : (⨆ n : ℕ, ∫⁻ x in s n, ENNReal.ofReal ((f x) ^ 2) ∂π) =
        ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂π := by
      have hind : ∀ n, ∫⁻ x in s n, ENNReal.ofReal ((f x) ^ 2) ∂π =
          ∫⁻ x, (s n).indicator (fun y => ENNReal.ofReal ((f y) ^ 2)) x ∂π :=
        fun n => (lintegral_indicator measurableSet_Ioc _).symm
      simp_rw [hind]
      have hf2_meas : Measurable (fun y => ENNReal.ofReal ((f y) ^ 2)) :=
        (hf_cont.pow 2).measurable.ennreal_ofReal
      rw [← lintegral_iSup
        (fun n => hf2_meas.indicator measurableSet_Ioc)
        (fun m n hmn x => Set.indicator_le_indicator_of_subset (hs_mono hmn) (fun _ => zero_le) x)]
      congr 1; ext x
      have hx : ∃ n, x ∈ s n := by
        have : x ∈ ⋃ n, s n := by rw [hs_union]; trivial
        exact Set.mem_iUnion.1 this
      obtain ⟨n, hn⟩ := hx
      refine le_antisymm (iSup_le fun k => Set.indicator_le_self _ _ x) ?_
      exact le_iSup_of_le n (by rw [Set.indicator_of_mem hn])
    rw [← hsup]
    exact iSup_le hinterval
  refine le_trans ?_ hf_le
  by_cases htop : ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂π = (⊤ : ℝ≥0∞)
  · rw [htop]; exact le_top
  · have hf2_int : Integrable (fun x => (f x) ^ 2) π :=
      ⟨(hf_cont.pow 2).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
        exact lt_top_iff_ne_top.2 htop⟩
    have hφ2_bound : ∀ x, (φ x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (φ x₀) ^ 2 := fun x => by
      have hsq : 0 ≤ (φ x - 2 * φ x₀) ^ 2 := sq_nonneg _
      simp only [f]
      nlinarith
    have hφ2_int : Integrable (fun x => (φ x) ^ 2) π := by
      refine Integrable.mono' ((hf2_int.const_mul 2).add (integrable_const (2 * (φ x₀) ^ 2)))
        (hφ_smooth.continuous.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hφ2_bound x
    rw [← ofReal_integral_eq_lintegral_ofReal hφ2_int (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hf2_int (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hexpand : (fun x => (f x) ^ 2) = fun x => (φ x) ^ 2 - 2 * φ x₀ * φ x + (φ x₀) ^ 2 := by
      ext x; simp only [f]; ring
    have h1 : Integrable (fun x => (φ x) ^ 2 - 2 * φ x₀ * φ x) π :=
      hφ2_int.sub (hφ_int.const_mul (2 * φ x₀))
    rw [hexpand, integral_add h1 (integrable_const ((φ x₀) ^ 2)),
      integral_sub hφ2_int (hφ_int.const_mul (2 * φ x₀)), integral_const_mul, hφ_mean, mul_zero,
      sub_zero, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, le_add_iff_nonneg_right]
    exact sq_nonneg _

private lemma optimalWeight_cost_eq {H h : ℝ → ℝ}
    (hH_cont : Continuous H)
    (hh_cont : Continuous h)
    (hh_pos : ∀ x, 0 < h x)
    (hΦρ_int : Integrable (fun t => centeredAntideriv H h t * Real.exp (-H t)) volume)
    (hΦρ_zero : ∫ t, centeredAntideriv H h t * Real.exp (-H t) = 0)
    {x₀ : ℝ} (hx₀ : centeredAntideriv H h x₀ = 0)
    (hV_pos : ∀ x, 0 < tailV H h x) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((optimalWeight H h x) ^ 2 * (h x) ^ 2) ∂(probMeasure H) =
      ∫⁻ x : ℝ, ENNReal.ofReal ((centeredAntideriv H h x) ^ 2) ∂(probMeasure H) := by
  set π := probMeasure H
  set ρ := fun x => Real.exp (-H x)
  set Φ := centeredAntideriv H h
  set V := tailV H h
  set w₀ := optimalWeight H h
  have hρ_cont : Continuous ρ := Real.continuous_exp.comp hH_cont.neg
  have hρ_pos : ∀ x, 0 < ρ x := fun x => Real.exp_pos _
  have hΦ_deriv : ∀ x, HasDerivAt Φ (h x) x := hasDerivAt_centeredAntideriv hh_cont
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ_deriv x).continuousAt
  have hΦ_mono : StrictMono Φ :=
    strictMono_of_deriv_pos fun x => by rw [(hΦ_deriv x).deriv]; exact hh_pos x
  have hV_cont : Continuous V := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_tailV hH_cont hh_cont hΦρ_int x).continuousAt
  have hw₀_cont : Continuous w₀ :=
    Real.continuous_sqrt.comp (hV_cont.div (hh_cont.mul hρ_cont) fun x =>
      (mul_pos (hh_pos x) (hρ_pos x)).ne')
  have hstep1 : ∫⁻ x : ℝ, ENNReal.ofReal ((w₀ x) ^ 2 * (h x) ^ 2) ∂π =
      ∫⁻ x : ℝ, ENNReal.ofReal (h x * V x) := by
    have hwh_meas : Measurable (fun x => ENNReal.ofReal ((w₀ x) ^ 2 * (h x) ^ 2)) :=
      ((hw₀_cont.pow 2).mul (hh_cont.pow 2)).measurable.ennreal_ofReal
    rw [lintegral_probMeasure_eq hH_cont hwh_meas]
    congr 1; ext x
    rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    have hsq : (w₀ x) ^ 2 = V x / (h x * ρ x) :=
      Real.sq_sqrt (div_nonneg (hV_pos x).le (mul_pos (hh_pos x) (hρ_pos x)).le)
    change (w₀ x) ^ 2 * (h x) ^ 2 * ρ x = h x * V x
    rw [hsq]
    field_simp [(hh_pos x).ne', (hρ_pos x).ne']
  rw [hstep1]
  have hsplit_lhs : ∫⁻ x : ℝ, ENNReal.ofReal (h x * V x) =
      (∫⁻ x in Set.Iic x₀, ENNReal.ofReal (h x * V x)) +
        (∫⁻ x in Set.Ioi x₀, ENNReal.ofReal (h x * V x)) := by
    rw [← lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), Set.Iic_union_Ioi,
      Measure.restrict_univ]
  have hsplit_rhs : ∫⁻ x : ℝ, ENNReal.ofReal ((Φ x) ^ 2) ∂π =
      (∫⁻ x in Set.Iic x₀, ENNReal.ofReal ((Φ x) ^ 2) ∂π) +
        (∫⁻ x in Set.Ioi x₀, ENNReal.ofReal ((Φ x) ^ 2) ∂π) := by
    rw [← lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), Set.Iic_union_Ioi,
      Measure.restrict_univ]
  rw [hsplit_lhs, hsplit_rhs]
  have hΦ2_meas : Measurable (fun x => ENNReal.ofReal ((Φ x) ^ 2)) :=
    (hΦ_cont.pow 2).measurable.ennreal_ofReal
  congr 1
  · -- Left half: Set.Iic x₀
    let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1 ∧ p.1 ≤ x₀}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    let F : ℝ × ℝ → ℝ≥0∞ :=
      S.indicator fun p => ENNReal.ofReal (h p.1) * ENNReal.ofReal ((-Φ p.2) * ρ p.2)
    have hF_meas : Measurable F :=
      ((hh_cont.comp continuous_fst).measurable.ennreal_ofReal.mul
        (((hΦ_cont.neg.mul hρ_cont).comp continuous_snd).measurable.ennreal_ofReal)).indicator hS
    have hL : ∫⁻ x in Set.Iic x₀, ENNReal.ofReal (h x * V x) = ∫⁻ x, ∫⁻ t, F (x, t) := by
      rw [← lintegral_indicator measurableSet_Iic]
      congr 1; ext x
      by_cases hx : x ∈ Set.Iic x₀
      · simp only [Set.indicator_of_mem hx]
        have hxle : x ≤ x₀ := hx
        rw [ENNReal.ofReal_mul (hh_pos x).le, show V x = tailV H h x from rfl,
          tailV_eq_neg_Iic hΦρ_int hΦρ_zero x]
        have hng_int : Integrable (fun t => (-Φ t) * ρ t) volume := by
          simpa [neg_mul] using hΦρ_int.neg
        rw [ofReal_integral_eq_lintegral_ofReal hng_int.integrableOn
          ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun t ht =>
            mul_nonneg (neg_nonneg.2 (hx₀ ▸ hΦ_mono.monotone (ht.trans hxle))) (hρ_pos t).le))]
        have hng_meas : Measurable (fun t => ENNReal.ofReal ((-Φ t) * ρ t)) :=
          (hΦ_cont.neg.mul hρ_cont).measurable.ennreal_ofReal
        rw [← lintegral_const_mul _ hng_meas,
          ← lintegral_indicator measurableSet_Iic]
        congr 1; ext t
        by_cases htx : t ∈ Set.Iic x
        · have hmem : (x, t) ∈ S := ⟨htx, hxle⟩
          simp [F, htx, hmem]
        · have hnot : (x, t) ∉ S := fun h => htx h.1
          simp [F, htx, hnot]
      · simp only [Set.indicator_of_notMem hx]
        symm
        refine (lintegral_eq_zero_iff (hF_meas.comp (measurable_const.prodMk measurable_id))).2 ?_
        refine ae_of_all _ fun t => ?_
        have hnot : (x, t) ∉ S := fun h => hx h.2
        simp [F, hnot]
    rw [hL, lintegral_lintegral_swap (f := fun x t => F (x, t)) hF_meas.aemeasurable]
    rw [lintegral_probMeasure_set_eq hH_cont measurableSet_Iic hΦ2_meas,
      ← lintegral_indicator measurableSet_Iic]
    congr 1; ext t
    by_cases ht : t ∈ Set.Iic x₀
    · simp only [Set.indicator_of_mem ht]
      have htle : t ≤ x₀ := ht
      have hinner : ∫⁻ x, F (x, t) =
          (∫⁻ x in Set.Icc t x₀, ENNReal.ofReal (h x)) * ENNReal.ofReal ((-Φ t) * ρ t) := by
        rw [← lintegral_mul_const _ (hh_cont.measurable.ennreal_ofReal),
          ← lintegral_indicator measurableSet_Icc]
        rfl
      rw [hinner]
      have hIcc_eq : ∫⁻ x in Set.Icc t x₀, ENNReal.ofReal (h x) = ENNReal.ofReal (-Φ t) := by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← ofReal_integral_eq_lintegral_ofReal hh_cont.integrableOn_Ioc
            (ae_of_all _ fun x => (hh_pos x).le),
          ← intervalIntegral.integral_of_le htle,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΦ_deriv x)
            (hh_cont.intervalIntegrable t x₀), hx₀, zero_sub]
      rw [hIcc_eq, ← ENNReal.ofReal_mul (neg_nonneg.2 (hx₀ ▸ hΦ_mono.monotone htle)),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    · simp only [Set.indicator_of_notMem ht]
      refine (lintegral_eq_zero_iff (hF_meas.comp (measurable_id.prodMk measurable_const))).2 ?_
      refine ae_of_all _ fun x => ?_
      have hnot : (x, t) ∉ S := fun h => ht (h.1.trans h.2)
      simp [F, hnot]
  · -- Right half: Set.Ioi x₀
    let S : Set (ℝ × ℝ) := {p | x₀ < p.1 ∧ p.1 < p.2}
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    let F : ℝ × ℝ → ℝ≥0∞ :=
      S.indicator fun p => ENNReal.ofReal (h p.1) * ENNReal.ofReal (Φ p.2 * ρ p.2)
    have hF_meas : Measurable F :=
      ((hh_cont.comp continuous_fst).measurable.ennreal_ofReal.mul
        (((hΦ_cont.mul hρ_cont).comp continuous_snd).measurable.ennreal_ofReal)).indicator hS
    have hR : ∫⁻ x in Set.Ioi x₀, ENNReal.ofReal (h x * V x) = ∫⁻ x, ∫⁻ t, F (x, t) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1; ext x
      by_cases hx : x ∈ Set.Ioi x₀
      · simp only [Set.indicator_of_mem hx]
        have hxgt : x₀ < x := hx
        rw [ENNReal.ofReal_mul (hh_pos x).le,
          show V x = ∫ t in Set.Ioi x, Φ t * ρ t from rfl]
        rw [ofReal_integral_eq_lintegral_ofReal hΦρ_int.integrableOn
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
            mul_nonneg (hx₀ ▸ hΦ_mono (hxgt.trans ht)).le (hρ_pos t).le))]
        have hg_meas : Measurable (fun t => ENNReal.ofReal (Φ t * Real.exp (-H t))) :=
          (hΦ_cont.mul hρ_cont).measurable.ennreal_ofReal
        rw [← lintegral_const_mul _ hg_meas,
          ← lintegral_indicator measurableSet_Ioi]
        congr 1; ext t
        by_cases hxt : t ∈ Set.Ioi x
        · have hmem : (x, t) ∈ S := ⟨hxgt, hxt⟩
          simp [F, hxt, hmem, ρ]
        · have hnot : (x, t) ∉ S := fun h => hxt h.2
          simp [F, hxt, hnot]
      · simp only [Set.indicator_of_notMem hx]
        symm
        refine (lintegral_eq_zero_iff (hF_meas.comp (measurable_const.prodMk measurable_id))).2 ?_
        refine ae_of_all _ fun t => ?_
        have hnot : (x, t) ∉ S := fun h => hx h.1
        simp [F, hnot]
    rw [hR, lintegral_lintegral_swap (f := fun x t => F (x, t)) hF_meas.aemeasurable]
    rw [lintegral_probMeasure_set_eq hH_cont measurableSet_Ioi hΦ2_meas,
      ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioi x₀
    · simp only [Set.indicator_of_mem ht]
      have htgt : x₀ < t := ht
      have hinner : ∫⁻ x, F (x, t) =
          (∫⁻ x in Set.Ioo x₀ t, ENNReal.ofReal (h x)) * ENNReal.ofReal (Φ t * ρ t) := by
        rw [← lintegral_mul_const _ (hh_cont.measurable.ennreal_ofReal),
          ← lintegral_indicator measurableSet_Ioo]
        rfl
      rw [hinner]
      have hIoo_eq : ∫⁻ x in Set.Ioo x₀ t, ENNReal.ofReal (h x) = ENNReal.ofReal (Φ t) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hh_cont.integrableOn_Ioc
            (ae_of_all _ fun x => (hh_pos x).le),
          ← intervalIntegral.integral_of_le htgt.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΦ_deriv x)
            (hh_cont.intervalIntegrable x₀ t), hx₀, sub_zero]
      rw [hIoo_eq, ← ENNReal.ofReal_mul (hx₀ ▸ hΦ_mono htgt).le,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    · simp only [Set.indicator_of_notMem ht]
      refine (lintegral_eq_zero_iff (hF_meas.comp (measurable_id.prodMk measurable_const))).2 ?_
      refine ae_of_all _ fun x => ?_
      have hnot : (x, t) ∉ S := fun h => ht (h.1.trans h.2)
      simp [F, hnot]

end OMA_mo_54557_Proof

open OMA_mo_54557_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_54557.main := by
  intro H h hH_cont hH_prob hh_smooth hh_pos hΦ_int
  have : IsProbabilityMeasure (probMeasure H) := probMeasure_isProb hH_prob
  have hh_cont : Continuous h := hh_smooth.continuous
  have hΦ_smooth : ContDiff ℝ ∞ (centeredAntideriv H h) := contDiff_centeredAntideriv hh_smooth
  have hΦ_int' : Integrable (centeredAntideriv H h) (probMeasure H) :=
    hΦ_int.sub (integrable_const _)
  have hΦ_mean : ∫ x, centeredAntideriv H h x ∂(probMeasure H) = 0 := by
    change ∫ x, ((∫ t in (0 : ℝ)..x, h t) -
      ∫ y, (∫ t in (0 : ℝ)..y, h t) ∂(probMeasure H)) ∂(probMeasure H) = 0
    rw [integral_sub hΦ_int (integrable_const _), integral_const]
    simp [probReal_univ]
  have hΦρ_int : Integrable (fun t => centeredAntideriv H h t * Real.exp (-H t)) volume :=
    (integrable_mul_density_iff hH_cont).1 hΦ_int'
  have hΦρ_zero : ∫ t, centeredAntideriv H h t * Real.exp (-H t) = 0 := by
    rw [← integral_probMeasure_eq hH_cont]; exact hΦ_mean
  obtain ⟨x₀, hx₀⟩ := exists_zero_centeredAntideriv hH_cont hH_prob hh_cont hh_pos hΦ_int
  have hV_pos : ∀ x, 0 < tailV H h x :=
    tailV_pos hH_cont hh_cont hh_pos hΦρ_int hΦρ_zero hx₀
  have hV_deriv : ∀ x, HasDerivAt (tailV H h) (-(centeredAntideriv H h x * Real.exp (-H x))) x :=
    hasDerivAt_tailV hH_cont hh_cont hΦρ_int
  have hcost : ∫⁻ x : ℝ, ENNReal.ofReal ((optimalWeight H h x) ^ 2 * (h x) ^ 2) ∂(probMeasure H) =
      ∫⁻ x : ℝ, ENNReal.ofReal ((centeredAntideriv H h x) ^ 2) ∂(probMeasure H) :=
    optimalWeight_cost_eq hH_cont hh_cont hh_pos hΦρ_int hΦρ_zero hx₀ hV_pos
  refine ⟨fun x => Real.sqrt_pos.2 (div_pos (hV_pos x) (mul_pos (hh_pos x) (Real.exp_pos _))),
    hasWeightedPoincare_optimalWeight hH_cont hH_prob hh_cont hh_pos hx₀ hV_pos hV_deriv,
    hcost, fun w hw => ?_⟩
  rw [hcost]
  have hpoinc := hw (centeredAntideriv H h) hΦ_smooth hΦ_int' hΦ_mean
  refine hpoinc.trans_eq ?_
  congr 1; ext x
  rw [(hasDerivAt_centeredAntideriv hh_cont x).deriv, mul_comm]
