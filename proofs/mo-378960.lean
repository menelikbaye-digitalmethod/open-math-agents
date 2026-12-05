import OMAStatements.S_mo_378960

/-!
# Uniqueness for the weighted Dirichlet problem

The difference of two solutions has zero trace. The vertical Hardy inequality
controls its square with weight \(t^{a-2}\). Testing the divergence equation
against compact cutoffs of this difference and passing to the limit forces
the weighted Dirichlet energy to vanish.
-/

open OMA.S_mo_378960
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal

namespace OMA.WeightedUniqueness

private abbrev Half (n : ℕ) : Set (Ambient n) := {z | 0 < z.2}

private lemma half_open (n : ℕ) : IsOpen (Half n) :=
  isOpen_lt continuous_const continuous_snd

private noncomputable def energy {n : ℕ} (a : ℝ) (w : Ambient n → ℝ) (z : Ambient n) : ℝ :=
  z.2 ^ a * ∑ i : Option (Fin n), (coordDeriv i w z) ^ 2

private lemma energy_nonneg {n : ℕ} (a : ℝ) (w : Ambient n → ℝ) {z : Ambient n}
    (hz : z ∈ Half n) : 0 ≤ energy a w z :=
  mul_nonneg (Real.rpow_nonneg hz.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma coord_contDiff {n : ℕ} {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) (i : Option (Fin n)) :
    ContDiffOn ℝ 1 (coordDeriv i w) (Half n) := by
  exact (ContinuousLinearMap.apply ℝ ℝ (axis i)).contDiff.comp_contDiffOn
    (hw.fderiv_of_isOpen (half_open n) (by norm_num))

private lemma energy_continuous {n : ℕ} {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) (a : ℝ) :
    ContinuousOn (energy a w) (Half n) := by
  exact (continuous_snd.continuousOn.rpow_const (fun z hz => Or.inl hz.ne')).mul
    (continuousOn_finsetSum _ fun i _ => (coord_contDiff hw i).continuousOn.pow 2)

-- Young's inequality in the form used by dk8827 in DeGiorgi.DeGiorgi_two.R1.H3.lean.
private lemma young {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    2 * a * b ≤ δ * a ^ 2 + b ^ 2 / δ := by
  apply sub_nonneg.mp
  have he : δ * a ^ 2 + b ^ 2 / δ - 2 * a * b = (δ * a - b) ^ 2 / δ := by
    field_simp [hδ.ne']
    ring
  rw [he]
  exact div_nonneg (sq_nonneg _) hδ.le

private noncomputable def hardyConstant (a : ℝ) : ℝ := (((1 - a) / 2)⁻¹) ^ 2

/-- Integrating the derivative of (t^{a-1}(g(t)-g(l))^2) gives a Hardy estimate. -/
private lemma hardy_interval {a l u : ℝ} (ha : a < 1) (hl : 0 < l) (hlu : l ≤ u)
    {g d : ℝ → ℝ} (hg : ∀ t ∈ Icc l u, HasDerivAt g (d t) t)
    (hd : ContinuousOn d (Icc l u)) :
    (∫ t in Ioc l u, t ^ (a - 2) * (g t - g l) ^ 2) ≤
      hardyConstant a * (∫ t in Ioc l u, t ^ a * d t ^ 2) := by
  let c := (1 - a) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  let A := fun t : ℝ => t ^ (a - 2) * (g t - g l) ^ 2
  let E := fun t : ℝ => t ^ a * d t ^ 2
  let F := fun t : ℝ => t ^ (a - 1) * (g t - g l) ^ 2
  let D := fun t : ℝ => (a - 1) * A t + 2 * t ^ (a - 1) * (g t - g l) * d t
  have hpos (t : ℝ) (ht : t ∈ Icc l u) : 0 < t := hl.trans_le ht.1
  have hgc : ContinuousOn g (Icc l u) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hpow (b : ℝ) : ContinuousOn (fun t : ℝ => t ^ b) (Icc l u) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (hpos t ht).ne'
  have hA : ContinuousOn A (Icc l u) := (hpow _).mul ((hgc.sub continuousOn_const).pow 2)
  have hE : ContinuousOn E (Icc l u) := (hpow _).mul (hd.pow 2)
  have hD : ContinuousOn D (Icc l u) :=
    (hA.const_mul _).add ((((hpow _).const_mul _).mul (hgc.sub continuousOn_const)).mul hd)
  have hAi : IntervalIntegrable A volume l u :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hlu])
  have hEi : IntervalIntegrable E volume l u :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hlu])
  have hDi : IntervalIntegrable D volume l u :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hlu])
  have hF (t : ℝ) (ht : t ∈ Icc l u) : HasDerivAt F (D t) t := by
    have h := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl (hpos t ht).ne')).mul
      (((hg t ht).sub_const (g l)).pow 2)
    change HasDerivAt F _ t at h
    convert h using 1
    simp only [D, A, show a - 1 - 1 = a - 2 by ring, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 by decide, pow_one, Pi.pow_apply]
    ring
  have hpoint (t : ℝ) (ht : t ∈ Icc l u) : D t ≤ -c * A t + c⁻¹ * E t := by
    have h1 : t ^ (a - 2) * t = t ^ (a - 1) := by
      rw [← Real.rpow_add_one (hpos t ht).ne', show a - 2 + 1 = a - 1 by ring]
    have h2 : t ^ (a - 2) * t ^ 2 = t ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hpos t ht)]
      norm_num
    calc
      D t = (a - 1) * A t + t ^ (a - 2) * (2 * (g t - g l) * (t * d t)) := by
        dsimp [D]
        rw [← h1]
        ring
      _ ≤ (a - 1) * A t + t ^ (a - 2) *
          (c * (g t - g l) ^ 2 + (t * d t) ^ 2 / c) := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left (young hc _ _)
          (Real.rpow_nonneg (hpos t ht).le _)) _
      _ = -c * A t + c⁻¹ * E t := by
        dsimp [A, E]
        rw [← h2, div_eq_mul_inv]
        dsimp [c]
        ring
  have hFTC : (∫ t in l..u, D t) = F u - F l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF t (by rwa [uIcc_of_le hlu] at ht)) hDi
  have hle := intervalIntegral.integral_mono_on hlu hDi
    ((hAi.const_mul (-c)).add (hEi.const_mul c⁻¹)) hpoint
  rw [hFTC, show F l = 0 by simp [F], sub_zero,
    intervalIntegral.integral_add (hAi.const_mul (-c)) (hEi.const_mul c⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  have hFn : 0 ≤ F u := mul_nonneg (Real.rpow_nonneg (hl.trans_le hlu).le _) (sq_nonneg _)
  have hh : c * (∫ t in l..u, A t) ≤ c⁻¹ * (∫ t in l..u, E t) := by linarith
  have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hc.le)
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, ← mul_assoc, ← pow_two] at hh'
  simpa only [hardyConstant, c, A, E, intervalIntegral.integral_of_le hlu] using hh'

private noncomputable def radius (k : ℕ) : ℝ := (k : ℝ) + 1

private lemma radius_pos (k : ℕ) : 0 < radius k := by
  unfold radius
  positivity

private lemma radius_tendsto : Tendsto radius atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private lemma hardy_line {a : ℝ} (ha : a < 1) {g d : ℝ → ℝ}
    (hg : ∀ t > 0, HasDerivAt g (d t) t) (hd : ContinuousOn d (Ioi 0))
    (hgc : ContinuousOn g (Ici 0)) (hg0 : g 0 = 0)
    (he : IntegrableOn (fun t : ℝ => t ^ a * d t ^ 2) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => t ^ (a - 2) * g t ^ 2) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ (a - 2) * g t ^ 2) ≤
      hardyConstant a * (∫ t in Ioi (0 : ℝ), t ^ a * d t ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let l : ℕ → ℝ := fun k => (radius k)⁻¹
  let E := fun t : ℝ => t ^ a * d t ^ 2
  let A := fun t : ℝ => t ^ (a - 2) * g t ^ 2
  let G := fun k => (Ioc (l k) (radius k)).indicator
    (fun t : ℝ => t ^ (a - 2) * (g t - g (l k)) ^ 2)
  have hl (k : ℕ) : 0 < l k := inv_pos.mpr (radius_pos k)
  have hlu (k : ℕ) : l k ≤ radius k := by
    have h1 : 1 ≤ radius k := by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (inv_le_one_of_one_le₀ h1).trans h1
  have hsub (k : ℕ) : Ioc (l k) (radius k) ⊆ Ioi (0 : ℝ) :=
    fun t ht => (hl k).trans ht.1
  have hG (k : ℕ) : Integrable (G k) μ := by
    apply Integrable.integrableOn
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    have hs : Icc (l k) (radius k) ⊆ Ioi (0 : ℝ) :=
      fun t ht => (hl k).trans_le ht.1
    exact ((continuousOn_id.rpow_const (fun t ht => Or.inl (hs ht).ne')).mul
      (((hgc.mono (hs.trans Ioi_subset_Ici_self)).sub continuousOn_const).pow 2)).integrableOn_Icc
  have hμ : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hnonneg (k : ℕ) : 0 ≤ᵐ[μ] G k := by
    filter_upwards [hμ] with t ht
    by_cases h : t ∈ Ioc (l k) (radius k)
    · rw [show G k t = _ from indicator_of_mem h _]
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _)
    · simp [G, h]
  have hconv : ∀ᵐ t ∂μ, Tendsto (fun k => G k t) atTop (𝓝 (A t)) := by
    have hlt : Tendsto l atTop (𝓝 0) := tendsto_inv_atTop_zero.comp radius_tendsto
    have hgl : Tendsto (fun k => g (l k)) atTop (𝓝 0) := by
      rw [← hg0]
      exact (hgc 0 (show (0 : ℝ) ∈ Ici 0 by simp)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlt, Eventually.of_forall fun k => (hl k).le⟩)
    filter_upwards [hμ] with t ht
    have ht' : 0 < t := ht
    have h₁ : ∀ᶠ k in atTop, l k < t := hlt.eventually_lt_const ht'
    have h₂ : ∀ᶠ k in atTop, t ≤ radius k := (tendsto_atTop.1 radius_tendsto) t
    have hlim : Tendsto (fun k => t ^ (a - 2) * (g t - g (l k)) ^ 2) atTop (𝓝 (A t)) := by
      simpa only [A, sub_zero] using tendsto_const_nhds.mul ((tendsto_const_nhds.sub hgl).pow 2)
    apply hlim.congr'
    filter_upwards [h₁, h₂] with k h₁k h₂k
    simp [G, show t ∈ Ioc (l k) (radius k) from ⟨h₁k, h₂k⟩]
  have he0 : 0 ≤ᵐ[μ] E := by
    filter_upwards [hμ] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _)
  let C := hardyConstant a * ∫ t, E t ∂μ
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae he0)
  have hbound (k : ℕ) : (∫ t, G k t ∂μ) ≤ C := by
    rw [show G k = _ from rfl, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (hsub k)]
    refine (hardy_interval ha (hl k) (hlu k)
      (fun t ht => hg t ((hl k).trans_le ht.1)) (hd.mono ?_)).trans ?_
    · exact fun t ht => (hl k).trans_le ht.1
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact setIntegral_mono_set he he0 (Eventually.of_forall fun t ht => hsub k ht)
  have hliminf : liminf (fun k => ∫⁻ t, ‖G k t‖ₑ ∂μ) atTop ≤ ENNReal.ofReal C := by
    apply liminf_le_of_frequently_le'
    apply (Eventually.of_forall ?_).frequently
    intro k
    rw [lintegral_congr_ae (show (fun t => ‖G k t‖ₑ) =ᵐ[μ] (fun t => ENNReal.ofReal (G k t)) from
      (hnonneg k).mono fun t ht => Real.enorm_eq_ofReal ht),
      ← ofReal_integral_eq_lintegral_ofReal (hG k) (hnonneg k)]
    exact ENNReal.ofReal_le_ofReal (hbound k)
  have hAi : Integrable A μ :=
    integrable_of_tendsto hconv (fun k => (hG k).aestronglyMeasurable)
      (hliminf.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hAi, (ENNReal.ofReal_le_ofReal_iff hC).1 ?_⟩
  have hA0 : 0 ≤ᵐ[μ] A := hμ.mono fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hAi hA0,
    ← lintegral_congr_ae (show (fun t => ‖A t‖ₑ) =ᵐ[μ] (fun t => ENNReal.ofReal (A t)) from
      hA0.mono fun t ht => Real.enorm_eq_ofReal ht)]
  exact (lintegral_enorm_le_liminf_of_tendsto hconv
    (fun k => (hG k).aestronglyMeasurable.aemeasurable.enorm)).trans hliminf

private lemma diff_at {n : ℕ} {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) {z : Ambient n} (hz : z ∈ Half n) :
    DifferentiableAt ℝ w z :=
  (hw.differentiableOn (by norm_num)).differentiableAt ((half_open n).mem_nhds hz)

private lemma vertical_derivative {n : ℕ} {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => w (x, s)) (coordDeriv none w (x, t)) t := by
  have h : HasDerivAt (fun s : ℝ => (x, s)) ((0, 1) : Ambient n) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (diff_at hw (z := (x, t)) ht).hasFDerivAt.comp_hasDerivAt t h

private noncomputable def hardyDensity {n : ℕ} (a : ℝ) (w : Ambient n → ℝ)
    (z : Ambient n) : ℝ := z.2 ^ (a - 2) * w z ^ 2

private lemma hardyDensity_nonneg {n : ℕ} (a : ℝ) (w : Ambient n → ℝ)
    {z : Ambient n} (hz : z ∈ Half n) : 0 ≤ hardyDensity a w z :=
  mul_nonneg (Real.rpow_nonneg hz.le _) (sq_nonneg _)

private lemma hardyDensity_integrable {n : ℕ} {a : ℝ} (ha : a < 1) {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) (hc : ContinuousOn w {z | 0 ≤ z.2})
    (hzero : ∀ x, w (x, 0) = 0) (he : IntegrableOn (energy a w) (Half n)) :
    IntegrableOn (hardyDensity a w) (Half n) := by
  let D := fun z : Ambient n => z.2 ^ a * (coordDeriv none w z) ^ 2
  have hh := (half_open n).measurableSet
  have hDc : ContinuousOn D (Half n) :=
    (continuous_snd.continuousOn.rpow_const (fun z hz => Or.inl hz.ne')).mul
      ((coord_contDiff hw none).continuousOn.pow 2)
  have hDi : IntegrableOn D (Half n) := by
    refine he.mono' (hDc.aestronglyMeasurable hh) ?_
    filter_upwards [ae_restrict_mem hh] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ D z from
      mul_nonneg (Real.rpow_nonneg hz.le _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i : Option (Fin n) => (coordDeriv i w z) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ none)) (Real.rpow_nonneg hz.le _)
  have hAc : ContinuousOn (hardyDensity a w) (Half n) :=
    (continuous_snd.continuousOn.rpow_const (fun z hz => Or.inl hz.ne')).mul
      (hw.continuousOn.pow 2)
  have hAs := hAc.aestronglyMeasurable hh (μ := volume)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hProd : (volume : Measure (Ambient n)).restrict (Half n) =
      (volume : Measure (Fin n → ℝ)).prod ν := by
    have hset : Half n = (univ : Set (Fin n → ℝ)) ×ˢ Ioi 0 := by
      ext z
      simp [Half]
    rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable (hardyDensity a w) ((volume : Measure (Ambient n)).restrict (Half n))
  change Integrable D ((volume : Measure (Ambient n)).restrict (Half n)) at hDi
  rw [hProd] at hDi hAs ⊢
  have hline : ∀ᵐ x : Fin n → ℝ, Integrable (fun t => hardyDensity a w (x, t)) ν ∧
      (∫ t, hardyDensity a w (x, t) ∂ν) ≤ hardyConstant a * (∫ t, D (x, t) ∂ν) := by
    filter_upwards [hDi.prod_right_ae] with x hx
    have hlineCont : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    exact hardy_line ha (fun t ht => vertical_derivative hw x ht)
      ((coord_contDiff hw none).continuousOn.comp hlineCont.continuousOn fun t ht => ht)
      (hc.comp hlineCont.continuousOn fun t ht => ht) (hzero x) hx
  refine (integrable_prod_iff hAs).2 ⟨hline.mono fun _ hx => hx.1, ?_⟩
  refine (hDi.integral_prod_left.const_mul (hardyConstant a)).mono'
    hAs.norm.integral_prod_right' ?_
  filter_upwards [hline] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg (hardyDensity a w (x, t)))]
  change (∫ t in Ioi (0 : ℝ), ‖hardyDensity a w (x, t)‖) ≤ _
  convert hx.2 using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact Real.norm_of_nonneg (hardyDensity_nonneg a w (z := (x, t)) ht)

private lemma coord_sub {n : ℕ} {f g : Ambient n → ℝ} {z : Ambient n}
    (i : Option (Fin n)) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun y => f y - g y) z = coordDeriv i f z - coordDeriv i g z := by
  rw [coordDeriv, fderiv_fun_sub hf hg]
  rfl

private lemma coord_mul {n : ℕ} {f g : Ambient n → ℝ} {z : Ambient n}
    (i : Option (Fin n)) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun y => f y * g y) z = f z * coordDeriv i g z + g z * coordDeriv i f z := by
  rw [coordDeriv, fderiv_fun_mul hf hg]
  rfl

private lemma coord_sq {n : ℕ} {f : Ambient n → ℝ} {z : Ambient n}
    (i : Option (Fin n)) (hf : DifferentiableAt ℝ f z) :
    coordDeriv i (fun y => f y ^ 2) z = 2 * f z * coordDeriv i f z := by
  simpa only [pow_two, ← two_mul, mul_assoc] using coord_mul i hf hf

private lemma axis_norm {n : ℕ} (i : Option (Fin n)) : ‖axis i‖ = 1 := by
  cases i <;> simp [axis, Prod.norm_def, Pi.norm_single]

section Bumps

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- The dilation and derivative bounds for the bump follow DeGiorgi.DeGiorgi_two.R1.H3.lean by dk8827.
private noncomputable def baseBump : ContDiffBump (0 : E) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private lemma baseBump_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖fderiv ℝ (fun y : E => baseBump E y) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((baseBump E).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (((baseBump E).contDiff (n := 1)).continuous_fderiv one_ne_zero)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

private lemma bump_along_coord_bound {n : ℕ} (L : Ambient n →L[ℝ] E)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : E, ‖fderiv ℝ (fun y => baseBump E y) x‖ ≤ M)
    {z : Ambient n} (hz : z ∈ Half n) (i : Option (Fin n))
    (hs : z.2 * ‖L (axis i)‖ ≤ 2 ∨ baseBump E (L z) = 0) :
    |z.2 * coordDeriv i (fun y => baseBump E (L y)) z| ≤ 2 * M := by
  rcases hs with hb | hb
  · have hdiff : DifferentiableAt ℝ (fun y : E => baseBump E y) (L z) :=
      ((baseBump E).contDiff (n := 1)).differentiable one_ne_zero _
    have hcoord : coordDeriv i (fun y => baseBump E (L y)) z =
        fderiv ℝ (fun y => baseBump E y) (L z) (L (axis i)) :=
      congrArg (fun T : Ambient n →L[ℝ] ℝ => T (axis i))
        (hdiff.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    calc
      _ = z.2 * ‖fderiv ℝ (fun y => baseBump E y) (L z) (L (axis i))‖ := by
        rw [abs_mul, abs_of_pos hz, hcoord, Real.norm_eq_abs]
      _ ≤ z.2 * (M * ‖L (axis i)‖) := by
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))) hz.le
      _ = (z.2 * ‖L (axis i)‖) * M := by ring
      _ ≤ 2 * M := mul_le_mul_of_nonneg_right hb hM0
  · have hmin : IsLocalMin (fun y => baseBump E (L y)) z :=
      Eventually.of_forall fun y => by simpa only [hb] using (baseBump E).nonneg (x := L y)
    simp only [coordDeriv, hmin.fderiv_eq_zero, zero_apply, mul_zero, abs_zero]
    positivity

end Bumps

private noncomputable def outer {n : ℕ} (R : ℝ) (z : Ambient n) : ℝ :=
  baseBump (Ambient n) (R⁻¹ • z)

private noncomputable def inner {n : ℕ} (R : ℝ) (z : Ambient n) : ℝ :=
  baseBump ℝ (R * z.2)

private noncomputable def cutoff {n : ℕ} (R : ℝ) (z : Ambient n) : ℝ :=
  outer R z * (1 - inner R z)

private lemma outer_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ 1 (outer (n := n) R) :=
  (baseBump (Ambient n)).contDiff.comp (contDiff_id.const_smul _)

private lemma inner_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ 1 (inner (n := n) R) :=
  (baseBump ℝ).contDiff.comp ((R • ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).contDiff)

private lemma outer_compact {n : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (outer (n := n) R) :=
  (baseBump (Ambient n)).hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

private lemma cutoff_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ 1 (cutoff (n := n) R) :=
  (outer_smooth n R).mul (contDiff_const.sub (inner_smooth n R))

private lemma outer_one {n : ℕ} {R : ℝ} (hR : 0 < R) {z : Ambient n} (hz : ‖z‖ ≤ R) :
    outer R z = 1 := by
  apply (baseBump (Ambient n)).one_of_mem_closedBall
  change dist (R⁻¹ • z) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div,
    div_le_iff₀ hR, one_mul]
  exact hz

private lemma outer_zero {n : ℕ} {R : ℝ} (hR : 0 < R) {z : Ambient n} (hz : 2 * R ≤ ‖z‖) :
    outer R z = 0 := by
  apply (baseBump (Ambient n)).zero_of_le_dist
  change 2 ≤ dist (R⁻¹ • z) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div,
    le_div_iff₀ hR]
  exact hz

private lemma cutoff_bounds {n : ℕ} (R : ℝ) (z : Ambient n) :
    0 ≤ cutoff R z ∧ cutoff R z ≤ 1 := by
  have ho0 : 0 ≤ outer R z := (baseBump _).nonneg
  have ho1 : outer R z ≤ 1 := (baseBump _).le_one
  have hi0 : 0 ≤ inner R z := (baseBump _).nonneg
  have hi1 : inner R z ≤ 1 := (baseBump _).le_one
  exact ⟨mul_nonneg ho0 (sub_nonneg.mpr hi1),
    (mul_le_of_le_one_right ho0 (sub_le_self _ hi0)).trans ho1⟩

private lemma cutoff_zero_low {n : ℕ} {R : ℝ} (hR : 0 < R) {z : Ambient n}
    (hz : z ∈ Half n) (hlow : z.2 < R⁻¹) : cutoff R z = 0 := by
  have hb : inner R z = 1 := by
    apply (baseBump ℝ).one_of_mem_closedBall
    change dist (R * z.2) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hR hz)]
    exact le_of_lt (by
      calc
        R * z.2 < R * R⁻¹ := mul_lt_mul_of_pos_left hlow hR
        _ = 1 := mul_inv_cancel₀ hR.ne')
  simp [cutoff, hb]

private lemma cutoff_eventually_one {n : ℕ} {z : Ambient n} (hz : z ∈ Half n) :
    ∀ᶠ k : ℕ in atTop, cutoff (radius k) z = 1 := by
  filter_upwards [(tendsto_atTop.1 radius_tendsto) ‖z‖,
    (tendsto_atTop.1 radius_tendsto) (2 / z.2)] with k hk₁ hk₂
  have hb : inner (radius k) z = 0 := by
    apply (baseBump ℝ).zero_of_le_dist
    change 2 ≤ dist (radius k * z.2) 0
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (radius_pos k) hz)]
    exact (div_le_iff₀ hz).1 hk₂
  simp [cutoff, outer_one (radius_pos k) hk₁, hb]

private lemma cutoff_coord_zero_of_one {n : ℕ} {z : Ambient n} {R : ℝ}
    (h : cutoff R z = 1) (i : Option (Fin n)) : coordDeriv i (cutoff R) z = 0 := by
  have hmax : IsLocalMax (cutoff R) z :=
    Eventually.of_forall fun y => by rw [h]; exact (cutoff_bounds R y).2
  simp only [coordDeriv, hmax.fderiv_eq_zero, zero_apply]

private lemma cutoff_coord_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ z ∈ Half n, ∀ i : Option (Fin n),
      |z.2 * coordDeriv i (cutoff R) z| ≤ C := by
  obtain ⟨M, hM0, hM⟩ := baseBump_bound (Ambient n)
  obtain ⟨N, hN0, hN⟩ := baseBump_bound ℝ
  refine ⟨2 * M + 2 * N, by positivity, ?_⟩
  intro R hR z hz i
  have ho := bump_along_coord_bound (Ambient n)
    (R⁻¹ • ContinuousLinearMap.id ℝ (Ambient n)) hM0 hM hz i
  have houter : |z.2 * coordDeriv i (outer R) z| ≤ 2 * M := by
    apply ho
    by_cases h : 2 * R ≤ ‖z‖
    · exact Or.inr (outer_zero hR h)
    · left
      simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, axis_norm,
        mul_one, Real.norm_eq_abs, abs_inv, abs_of_pos hR, ← div_eq_mul_inv]
      have hsz : z.2 ≤ ‖z‖ := (le_abs_self _).trans (norm_snd_le z)
      exact (div_le_iff₀ hR).2 (hsz.trans (le_of_not_ge h))
  have hi := bump_along_coord_bound ℝ
    (R • ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) hN0 hN hz i
  have hinner : |z.2 * coordDeriv i (inner R) z| ≤ 2 * N := by
    apply hi
    by_cases h : 2 ≤ R * z.2
    · right
      apply (baseBump ℝ).zero_of_le_dist
      change 2 ≤ dist (R * z.2) 0
      rwa [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hR hz)]
    · left
      change z.2 * ‖R • (axis i).2‖ ≤ 2
      rw [norm_smul, Real.norm_eq_abs R, abs_of_pos hR]
      have hs : ‖(axis i).2‖ ≤ 1 := (norm_snd_le (axis i)).trans_eq (axis_norm i)
      calc
        z.2 * (R * ‖(axis i).2‖) ≤ z.2 * (R * 1) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hR.le) hz.le
        _ ≤ 2 := by rw [mul_one, mul_comm]; exact le_of_not_ge h
  have hd₁ := (outer_smooth n R).differentiable one_ne_zero z
  have hd₂ := (inner_smooth n R).differentiable one_ne_zero z
  have hdc : DifferentiableAt ℝ (fun _ : Ambient n => (1 : ℝ)) z := differentiableAt_const _
  have hh : coordDeriv i (fun y => 1 - inner R y) z = -coordDeriv i (inner R) z := by
    rw [coord_sub i hdc hd₂]
    simp [coordDeriv]
  have h₁ : 0 ≤ outer R z := (baseBump _).nonneg
  have h₂ : outer R z ≤ 1 := (baseBump _).le_one
  have h₃ : 0 ≤ 1 - inner R z := sub_nonneg.mpr (baseBump _).le_one
  have h₄ : 1 - inner R z ≤ 1 := sub_le_self _ (baseBump _).nonneg
  change |z.2 * coordDeriv i (fun y => outer R y * (1 - inner R y)) z| ≤ _
  have hd₃ : DifferentiableAt ℝ (fun y => 1 - inner R y) z := hdc.sub hd₂
  rw [coord_mul i hd₁ hd₃, hh]
  calc
    _ = |outer R z * (-(z.2 * coordDeriv i (inner R) z)) +
        (1 - inner R z) * (z.2 * coordDeriv i (outer R) z)| := by ring_nf
    _ ≤ |outer R z * (-(z.2 * coordDeriv i (inner R) z))| +
        |(1 - inner R z) * (z.2 * coordDeriv i (outer R) z)| := abs_add_le _ _
    _ ≤ 2 * M + 2 * N := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg h₁, abs_of_nonneg h₃, add_comm (2 * M)]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h₂).trans hinner)
        ((mul_le_of_le_one_left (abs_nonneg _) h₄).trans houter)

private noncomputable def flux {n : ℕ} (a : ℝ) (w : Ambient n → ℝ)
    (i : Option (Fin n)) (z : Ambient n) : ℝ :=
  z.2 ^ a * coordDeriv i w z

private lemma flux_smooth {n : ℕ} (a : ℝ) {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) (i : Option (Fin n)) :
    ContDiffOn ℝ 1 (flux a w i) (Half n) :=
  (contDiff_snd.contDiffOn.rpow_const_of_ne (fun _ hz => hz.ne')).mul (coord_contDiff hw i)

private noncomputable def testFlux {n : ℕ} (a : ℝ) (w : Ambient n → ℝ) (R : ℝ)
    (i : Option (Fin n)) : Ambient n → ℝ :=
  (Half n).indicator (fun z => (w z * cutoff R z ^ 2) * flux a w i z)

private lemma testFlux_eq_near {n : ℕ} (a : ℝ) (w : Ambient n → ℝ) (R : ℝ)
    (i : Option (Fin n)) {z : Ambient n} (hz : z ∈ Half n) :
    testFlux a w R i =ᶠ[𝓝 z] (fun q => (w q * cutoff R q ^ 2) * flux a w i q) :=
  (show ∀ᶠ q in 𝓝 z, q ∈ Half n from (half_open n).mem_nhds hz).mono
    fun _ hq => indicator_of_mem hq _

private lemma testFlux_zero_near {n : ℕ} (a : ℝ) (w : Ambient n → ℝ) {R : ℝ} (hR : 0 < R)
    (i : Option (Fin n)) {z : Ambient n} (hz : z ∉ Half n) :
    testFlux a w R i =ᶠ[𝓝 z] (fun _ => 0) := by
  have hlow : {q : Ambient n | q.2 < R⁻¹} ∈ 𝓝 z :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds
      (lt_of_le_of_lt (le_of_not_gt hz) (inv_pos.mpr hR))
  filter_upwards [hlow] with q hq
  by_cases hp : q ∈ Half n
  · simp [testFlux, hp, cutoff_zero_low hR hp hq]
  · exact indicator_of_notMem hp _

private lemma testFlux_smooth {n : ℕ} (a : ℝ) {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) {R : ℝ} (hR : 0 < R) (i : Option (Fin n)) :
    ContDiff ℝ 1 (testFlux a w R i) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ Half n
  · have hw' : ContDiffOn ℝ 1 w (Half n) := hw.of_le (by norm_num)
    have h : ContDiffOn ℝ 1 (fun q => (w q * cutoff R q ^ 2) * flux a w i q) (Half n) :=
      (hw'.mul ((cutoff_smooth n R).contDiffOn.pow 2)).mul (flux_smooth a hw i)
    exact (h.contDiffAt ((half_open n).mem_nhds hz)).congr_of_eventuallyEq
      (testFlux_eq_near a w R i hz)
  · exact contDiffAt_const.congr_of_eventuallyEq (testFlux_zero_near a w hR i hz)

private lemma testFlux_compact {n : ℕ} (a : ℝ) (w : Ambient n → ℝ) {R : ℝ} (hR : 0 < R)
    (i : Option (Fin n)) : HasCompactSupport (testFlux a w R i) := by
  apply (outer_compact (n := n) hR).mono'
  intro z hz
  apply subset_closure
  change outer R z ≠ 0
  intro h
  apply hz
  by_cases hp : z ∈ Half n <;> simp [testFlux, hp, cutoff, h]

private lemma coord_integrable {n : ℕ} {F : Ambient n → ℝ} (hF : ContDiff ℝ 1 F)
    (hFc : HasCompactSupport F) (i : Option (Fin n)) : Integrable (coordDeriv i F) :=
  ((ContinuousLinearMap.apply ℝ ℝ (axis i)).continuous.comp
    (hF.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hFc.fderiv_apply ℝ (axis i))

private lemma integral_coord_zero {n : ℕ} {F : Ambient n → ℝ} (hF : ContDiff ℝ 1 F)
    (hFc : HasCompactSupport F) (i : Option (Fin n)) : (∫ z, coordDeriv i F z) = 0 := by
  have h0 : Integrable (fun z => fderiv ℝ (fun _ : Ambient n => (1 : ℝ)) z (axis i) * F z) := by
    simp
  have h1 : Integrable (fun z => (1 : ℝ) * fderiv ℝ F z (axis i)) := by
    simp only [one_mul]
    change Integrable (coordDeriv i F)
    exact coord_integrable hF hFc i
  have h2 : Integrable (fun z => (1 : ℝ) * F z) := by
    simpa only [one_mul] using hF.continuous.integrable_of_hasCompactSupport hFc
  let : (volume : Measure (Ambient n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  simpa [coordDeriv] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Ambient n)))
    (f := fun _ : Ambient n => (1 : ℝ)) (g := F) (v := axis i) h0 h1 h2
    (fun _ _ => differentiableAt_const _) (fun z _ => hF.differentiable one_ne_zero z)

private noncomputable def cutoffEnergy {n : ℕ} (a : ℝ) (w : Ambient n → ℝ)
    (R : ℝ) (z : Ambient n) : ℝ :=
  cutoff R z ^ 2 * energy a w z

private noncomputable def cutoffError {n : ℕ} (a : ℝ) (w : Ambient n → ℝ)
    (R : ℝ) (z : Ambient n) : ℝ :=
  hardyDensity a w z * ∑ i : Option (Fin n), (z.2 * coordDeriv i (cutoff R) z) ^ 2

/-- The equation tested by (weta^2) bounds the cutoff energy by the cutoff error. -/
private lemma cutoff_pointwise {n : ℕ} (a : ℝ) {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n))
    (hpde : ∀ z ∈ Half n, (∑ i : Option (Fin n), coordDeriv i (flux a w i) z) = 0)
    (R : ℝ) {z : Ambient n} (hz : z ∈ Half n) :
    cutoffEnergy a w R z ≤
      2 * (∑ i : Option (Fin n), coordDeriv i (testFlux a w R i) z) +
        4 * cutoffError a w R z := by
  let A := fun i : Option (Fin n) => cutoff R z ^ 2 * coordDeriv i w z ^ 2
  let B := fun i : Option (Fin n) => w z ^ 2 * coordDeriv i (cutoff R) z ^ 2
  let T := fun i : Option (Fin n) =>
    A i + 2 * w z * cutoff R z * coordDeriv i w z * coordDeriv i (cutoff R) z
  have hη := (cutoff_smooth n R).differentiable one_ne_zero z
  have hwz := diff_at hw hz
  have hηsq : DifferentiableAt ℝ (fun q => cutoff R q ^ 2) z := hη.pow 2
  have htest : DifferentiableAt ℝ (fun q => w q * cutoff R q ^ 2) z := hwz.mul hηsq
  have hform (i : Option (Fin n)) :
      coordDeriv i (testFlux a w R i) z =
        (w z * cutoff R z ^ 2) * coordDeriv i (flux a w i) z + z.2 ^ a * T i := by
    have hf := ((flux_smooth a hw i).differentiableOn one_ne_zero).differentiableAt
      ((half_open n).mem_nhds hz)
    have heq := congrArg (fun L : Ambient n →L[ℝ] ℝ => L (axis i))
      ((testFlux_eq_near a w R i hz).fderiv_eq (𝕜 := ℝ))
    change coordDeriv i (testFlux a w R i) z =
      coordDeriv i (fun q => (w q * cutoff R q ^ 2) * flux a w i q) z at heq
    rw [heq, coord_mul i htest hf, coord_mul i hwz hηsq, coord_sq i hη]
    dsimp [T, A, flux]
    ring
  have hD : (∑ i : Option (Fin n), coordDeriv i (testFlux a w R i) z) =
      z.2 ^ a * ∑ i : Option (Fin n), T i := by
    simp only [hform, Finset.sum_add_distrib, ← Finset.mul_sum, hpde z hz, mul_zero, zero_add]
  have hA : cutoffEnergy a w R z = z.2 ^ a * ∑ i : Option (Fin n), A i := by
    simp only [cutoffEnergy, energy, A, ← Finset.mul_sum]
    ring
  have hpow : z.2 ^ (a - 2) * z.2 ^ 2 = z.2 ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hz]
    norm_num
  have hB : cutoffError a w R z = z.2 ^ a * ∑ i : Option (Fin n), B i := by
    unfold cutoffError hardyDensity
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hpow]
    dsimp [B]
    ring
  have hpoint (i : Option (Fin n)) : A i ≤ 2 * T i + 4 * B i := by
    dsimp [A, T, B]
    nlinarith only [sq_nonneg (cutoff R z * coordDeriv i w z +
      2 * w z * coordDeriv i (cutoff R) z)]
  rw [hA, hD, hB]
  calc
    _ ≤ z.2 ^ a * ∑ i : Option (Fin n), (2 * T i + 4 * B i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpoint i)
        (Real.rpow_nonneg hz.le _)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

/-- Testing with the difference times the squared cutoff gives the energy estimate. -/
private lemma cutoff_integral_estimate {n : ℕ} (a : ℝ) {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n))
    (hpde : ∀ z ∈ Half n, (∑ i : Option (Fin n), coordDeriv i (flux a w i) z) = 0)
    {R : ℝ} (hR : 0 < R) (hA : IntegrableOn (cutoffEnergy a w R) (Half n))
    (hB : IntegrableOn (cutoffError a w R) (Half n)) :
    (∫ z in Half n, cutoffEnergy a w R z) ≤ 4 * (∫ z in Half n, cutoffError a w R z) := by
  let μ := (volume : Measure (Ambient n)).restrict (Half n)
  let D := fun z => ∑ i : Option (Fin n), coordDeriv i (testFlux a w R i) z
  have hi (i : Option (Fin n)) : Integrable (coordDeriv i (testFlux a w R i)) μ :=
    (coord_integrable (testFlux_smooth a hw hR i) (testFlux_compact a w hR i) i).integrableOn
  have hD : Integrable D μ := integrable_finsetSum _ fun i _ => hi i
  have hD0 : (∫ z, D z ∂μ) = 0 := by
    unfold D
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_eq_zero
    intro i _
    have hzero (z : Ambient n) (hz : z ∉ Half n) : coordDeriv i (testFlux a w R i) z = 0 := by
      unfold coordDeriv
      rw [(testFlux_zero_near a w hR i hz).fderiv_eq]
      simp
    rw [show (∫ z, coordDeriv i (testFlux a w R i) z ∂μ) =
        ∫ z in Half n, coordDeriv i (testFlux a w R i) z from rfl,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact integral_coord_zero (testFlux_smooth a hw hR i) (testFlux_compact a w hR i) i
  have h1 : Integrable (fun z => 2 * D z) μ := hD.const_mul 2
  have h2 : Integrable (fun z => 4 * cutoffError a w R z) μ := hB.const_mul 4
  have hle := integral_mono_ae hA (h1.add h2)
    ((ae_restrict_mem (half_open n).measurableSet).mono fun z hz => cutoff_pointwise a hw hpde R hz)
  change (∫ z, cutoffEnergy a w R z ∂μ) ≤
    (∫ z, 2 * D z + 4 * cutoffError a w R z ∂μ) at hle
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hD0, mul_zero, zero_add] at hle
  exact hle

private lemma energy_zero {n : ℕ} {a : ℝ} (ha : a < 1) {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) (hc : ContinuousOn w {z | 0 ≤ z.2})
    (hzero : ∀ x, w (x, 0) = 0)
    (hpde : ∀ z ∈ Half n, (∑ i : Option (Fin n), coordDeriv i (flux a w i) z) = 0)
    (he : IntegrableOn (energy a w) (Half n)) :
    (∫ z in Half n, energy a w z) = 0 := by
  let μ := (volume : Measure (Ambient n)).restrict (Half n)
  let A := fun k => cutoffEnergy a w (radius k)
  let B := fun k => cutoffError a w (radius k)
  have hh := (half_open n).measurableSet
  have hae : ∀ᵐ z ∂μ, z ∈ Half n := ae_restrict_mem hh
  have hAm (k : ℕ) : AEStronglyMeasurable (A k) μ :=
    (((cutoff_smooth n (radius k)).continuous.continuousOn.pow 2).mul
      (energy_continuous hw a)).aestronglyMeasurable hh
  have hBm (k : ℕ) : AEStronglyMeasurable (B k) μ := by
    have hcoord (i : Option (Fin n)) : Continuous (coordDeriv i (cutoff (radius k))) :=
      (ContinuousLinearMap.apply ℝ ℝ (axis i)).continuous.comp
        ((cutoff_smooth n (radius k)).continuous_fderiv one_ne_zero)
    have hH : ContinuousOn (hardyDensity a w) (Half n) :=
      (continuous_snd.continuousOn.rpow_const (fun z hz => Or.inl hz.ne')).mul
        (hw.continuousOn.pow 2)
    exact (hH.mul (continuousOn_finsetSum _ fun i _ =>
      (continuous_snd.continuousOn.mul (hcoord i).continuousOn).pow 2)).aestronglyMeasurable hh
  obtain ⟨C, hC0, hC⟩ := cutoff_coord_bound n
  let K := ∑ _i : Option (Fin n), C ^ 2
  let majorant := fun z => K * hardyDensity a w z
  have hMajor : Integrable majorant μ :=
    (hardyDensity_integrable ha hw hc hzero he).const_mul K
  have hAb (k : ℕ) : ∀ᵐ z ∂μ, ‖A k z‖ ≤ energy a w z := by
    filter_upwards [hae] with z hz
    change ‖cutoff (radius k) z ^ 2 * energy a w z‖ ≤ energy a w z
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (energy_nonneg a w hz))]
    exact mul_le_of_le_one_left (energy_nonneg a w hz)
      (pow_le_one₀ (cutoff_bounds (radius k) z).1 (cutoff_bounds (radius k) z).2)
  have hBb (k : ℕ) : ∀ᵐ z ∂μ, ‖B k z‖ ≤ majorant z := by
    filter_upwards [hae] with z hz
    have h0 := hardyDensity_nonneg a w hz
    change ‖hardyDensity a w z * (∑ i : Option (Fin n),
      (z.2 * coordDeriv i (cutoff (radius k)) z) ^ 2)‖ ≤ K * hardyDensity a w z
    rw [Real.norm_of_nonneg (mul_nonneg h0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      mul_comm K]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr ((hC _ (radius_pos k) z hz i).trans_eq (abs_of_nonneg hC0).symm)) h0
  have hAconv : ∀ᵐ z ∂μ, Tendsto (fun k => A k z) atTop (𝓝 (energy a w z)) := by
    filter_upwards [hae] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually_one hz] with k hk
    simp [A, cutoffEnergy, hk]
  have hBconv : ∀ᵐ z ∂μ, Tendsto (fun k => B k z) atTop (𝓝 ((0 : Ambient n → ℝ) z)) := by
    filter_upwards [hae] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually_one hz] with k hk
    simp [B, cutoffError, cutoff_coord_zero_of_one hk]
  have hlimitA := tendsto_integral_of_dominated_convergence (energy a w) hAm he hAb hAconv
  have hlimitB := tendsto_integral_of_dominated_convergence majorant hBm hMajor hBb hBconv
  have hlimitB' : Tendsto (fun k => 4 * (∫ z, B k z ∂μ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Pi.zero_apply, integral_zero, mul_zero] using
      (tendsto_const_nhds (x := (4 : ℝ))).mul hlimitB
  have hle := le_of_tendsto_of_tendsto' hlimitA hlimitB' fun k =>
    cutoff_integral_estimate a hw hpde (radius_pos k)
      (he.mono' (hAm k) (hAb k)) (hMajor.mono' (hBm k) (hBb k))
  exact le_antisymm hle (integral_nonneg_of_ae (hae.mono fun _ hz => energy_nonneg a w hz))

private lemma zero_of_energy {n : ℕ} {a : ℝ} {w : Ambient n → ℝ}
    (hw : ContDiffOn ℝ 2 w (Half n)) (hc : ContinuousOn w {z | 0 ≤ z.2})
    (hzero : ∀ x, w (x, 0) = 0) (he : IntegrableOn (energy a w) (Half n))
    (hE : (∫ z in Half n, energy a w z) = 0) :
    EqOn w 0 {z | 0 ≤ z.2} := by
  have hae : energy a w =ᵐ[(volume : Measure (Ambient n)).restrict (Half n)] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae _ he).1 hE
    exact (ae_restrict_mem (half_open n).measurableSet).mono fun _ hz => energy_nonneg a w hz
  have hpoint := Measure.eqOn_open_of_ae_eq hae (half_open n) (energy_continuous hw a)
    continuousOn_const
  intro z hz
  change 0 ≤ z.2 at hz
  rcases hz.eq_or_lt with hz | hz
  · change w z = 0
    have h : (z.1, 0) = z := Prod.ext rfl hz
    rw [← h]
    exact hzero z.1
  · let g := fun t : ℝ => w (z.1, t)
    have hg (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt g (coordDeriv none w (z.1, t)) t :=
      vertical_derivative hw z.1 ht
    have hderiv : EqOn (deriv g) 0 (Ioi 0) := by
      intro t ht
      have ht' : 0 < t := ht
      have hs : (∑ i : Option (Fin n), coordDeriv i w (z.1, t) ^ 2) = 0 := by
        have h := hpoint (x := (z.1, t)) ht
        change t ^ a * (∑ i : Option (Fin n), coordDeriv i w (z.1, t) ^ 2) = 0 at h
        exact (mul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos ht' _).ne'
      have hi := Finset.single_le_sum
        (f := fun i : Option (Fin n) => coordDeriv i w (z.1, t) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ none)
      rw [hs] at hi
      rw [(hg t ht).deriv]
      exact (sq_eq_zero_iff).mp (le_antisymm hi (sq_nonneg _))
    have hgconst : EqOn g (fun _ => g z.2) (Ioi 0) := by
      intro t ht
      exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt) hderiv ht hz
    have hgc : ContinuousOn g (Ici 0) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ht
    have hgconst' := hgconst.of_subset_closure hgc continuousOn_const Ioi_subset_Ici_self
      (by rw [closure_Ioi])
    have h := hgconst' (show (0 : ℝ) ∈ Ici 0 by simp)
    change w (z.1, 0) = w (z.1, z.2) at h
    rw [hzero] at h
    exact h.symm

private lemma unique {n : ℕ} {a : ℝ} (ha : a < 1)
    {f : SchwartzMap (Fin n → ℝ) ℝ} {u v : Ambient n → ℝ}
    (hu : Solves a f u) (hv : Solves a f v) : EqOn u v {z | 0 ≤ z.2} := by
  obtain ⟨hu₂, huc, hu₀, hupde, hue⟩ := hu
  obtain ⟨hv₂, hvc, hv₀, hvpde, hve⟩ := hv
  let w := fun z => u z - v z
  have hw : ContDiffOn ℝ 2 w (Half n) := hu₂.sub hv₂
  have hc : ContinuousOn w {z | 0 ≤ z.2} := huc.sub hvc
  have hzero (x : Fin n → ℝ) : w (x, 0) = 0 :=
    sub_eq_zero.mpr ((hu₀ x).trans (hv₀ x).symm)
  have hcoord (z : Ambient n) (hz : z ∈ Half n) (i : Option (Fin n)) :
      coordDeriv i w z = coordDeriv i u z - coordDeriv i v z :=
    coord_sub i (diff_at hu₂ hz) (diff_at hv₂ hz)
  have hpde (z : Ambient n) (hz : z ∈ Half n) :
      (∑ i : Option (Fin n), coordDeriv i (flux a w i) z) = 0 := by
    have hn : ∀ᶠ q in 𝓝 z, q ∈ Half n := (half_open n).mem_nhds hz
    have hflux (i : Option (Fin n)) : flux a w i =ᶠ[𝓝 z]
        (fun q => flux a u i q - flux a v i q) :=
      hn.mono fun q hq => by rw [flux, hcoord q hq i]; exact mul_sub _ _ _
    have hdiff (i : Option (Fin n)) :
        coordDeriv i (flux a w i) z =
          coordDeriv i (flux a u i) z - coordDeriv i (flux a v i) z := by
      have hu' := ((flux_smooth a hu₂ i).differentiableOn one_ne_zero).differentiableAt hn
      have hv' := ((flux_smooth a hv₂ i).differentiableOn one_ne_zero).differentiableAt hn
      calc
        _ = coordDeriv i (fun q => flux a u i q - flux a v i q) z :=
          congrArg (fun L : Ambient n →L[ℝ] ℝ => L (axis i)) ((hflux i).fderiv_eq (𝕜 := ℝ))
        _ = _ := coord_sub i hu' hv'
    simp only [hdiff, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((hupde z hz).trans (hvpde z hz).symm)
  have he : IntegrableOn (energy a w) (Half n) := by
    have hm : IntegrableOn (fun z => 2 * (energy a u z + energy a v z)) (Half n) :=
      (hue.add hve).const_mul 2
    refine hm.mono' ((energy_continuous hw a).aestronglyMeasurable (half_open n).measurableSet) ?_
    filter_upwards [ae_restrict_mem (half_open n).measurableSet] with z hz
    rw [Real.norm_of_nonneg (energy_nonneg a w hz)]
    simp only [energy, hcoord z hz]
    calc
      _ ≤ z.2 ^ a * ∑ i : Option (Fin n),
          2 * (coordDeriv i u z ^ 2 + coordDeriv i v z ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hz.le _)
        apply Finset.sum_le_sum
        intro i _
        nlinarith only [sq_nonneg (coordDeriv i u z + coordDeriv i v z)]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        ring
  have h := zero_of_energy hw hc hzero he (energy_zero ha hw hc hzero hpde he)
  intro z hz
  exact sub_eq_zero.mp (h hz)

end OMA.WeightedUniqueness

theorem OMA.solution : type_of% @OMA.S_mo_378960.main := by
  intro n a ha f u v hu hv
  exact OMA.WeightedUniqueness.unique ha.2 hu hv
