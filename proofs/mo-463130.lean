import OMAStatements.S_mo_463130

/-!
# Proof of MathOverflow 463130

Proves `OMA.S_mo_463130.main` with `α = 1 / p` and `C = 2`.
Given densities `f, g ∈ D_p`, decompose `f = min(f, g) + (f - g)_+` and `g = min(f, g) + (g - f)_+`,
where `r = ∫ (f - g)_+ = ∫ (g - f)_+`. If `r = 0`, then `f = g` a.e. and the diagonal coupling
gives `W_p(Ψ f, Ψ g) = 0`. If `r > 0`, the explicit coupling
`π = (Id, Id)_# (min(f, g) dx) + r⁻¹ • ((f - g)_+ dx × (g - f)_+ dx)` has exact marginals
`Ψ f` and `Ψ g`, vanishes on the diagonal, and satisfies `‖x - y‖^p ≤ 2^p (‖x‖^p + ‖y‖^p)`
off the diagonal, yielding `∫ ‖x - y‖^p dπ ≤ 2^p ∫ |f(x) - g(x)| ‖x‖^p dx`.
-/

open MeasureTheory Filter
open OMA.S_mo_463130

private lemma norm_sub_rpow_le {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 ≤ p) (x y : E) :
    ‖x - y‖ ^ p ≤ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have hmax : (max ‖x‖ ‖y‖) ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [max_eq_right hxy]
      linarith [Real.rpow_nonneg (norm_nonneg x) p]
    · rw [max_eq_left hyx]
      linarith [Real.rpow_nonneg (norm_nonneg y) p]
  have hsub : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖x‖ ‖y‖ := by ring
  calc ‖x - y‖ ^ p
      ≤ (2 * max ‖x‖ ‖y‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hsub hp
    _ = (2 : ℝ) ^ p * (max ‖x‖ ‖y‖) ^ p :=
        Real.mul_rpow (by norm_num) (le_trans (norm_nonneg x) (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma withDensity_ofReal_univ {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {u : E → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hu_int : Integrable u μ) :
    (μ.withDensity (fun x => ENNReal.ofReal (u x))) Set.univ = ENNReal.ofReal (∫ x, u x ∂μ) := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hu_int (Eventually.of_forall hu_nn)).symm

private lemma integrable_norm_rpow_withDensity {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {u : E → ℝ} {p : ℝ}
    (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_mom : Integrable (fun x => u x * ‖x‖ ^ p) μ) :
    Integrable (fun x : E => ‖x‖ ^ p) (μ.withDensity (fun x => ENNReal.ofReal (u x))) ∧
      (∫ x : E, ‖x‖ ^ p ∂(μ.withDensity (fun x => ENNReal.ofReal (u x)))) =
        ∫ x : E, u x * ‖x‖ ^ p ∂μ := by
  have hlt : ∀ᵐ x : E ∂μ, ENNReal.ofReal (u x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · refine (integrable_withDensity_iff hu_meas.ennreal_ofReal hlt).mpr ?_
    refine hu_mom.congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hu_nn x), mul_comm]
  · rw [integral_withDensity_eq_integral_toReal_smul hu_meas.ennreal_ofReal hlt]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [smul_eq_mul, ENNReal.toReal_ofReal (hu_nn x)]

theorem OMA.solution : type_of% @OMA.S_mo_463130.main := by
  intro d p hp
  have hp0 : 0 < p := by linarith
  refine ⟨1 / p, 2, by positivity, div_le_one_of_le₀ (by linarith) (by positivity), by norm_num, ?_⟩
  intro f g hf hg
  rcases hf with ⟨hf_meas, hf_nn, hf_int, hf_one, hf_mom⟩
  rcases hg with ⟨hg_meas, hg_nn, hg_int, hg_one, hg_mom⟩
  let E := EuclideanSpace ℝ (Fin d)
  let μf : Measure E := densityMeasure d f
  let μg : Measure E := densityMeasure d g
  have hμf_univ : μf Set.univ = 1 := by
    dsimp [μf, densityMeasure]
    rw [withDensity_ofReal_univ hf_nn hf_int, hf_one, ENNReal.ofReal_one]
  have hμg_univ : μg Set.univ = 1 := by
    dsimp [μg, densityMeasure]
    rw [withDensity_ofReal_univ hg_nn hg_int, hg_one, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μf := ⟨hμf_univ⟩
  have : IsProbabilityMeasure μg := ⟨hμg_univ⟩
  let fplus : E → ℝ := fun x => max (f x - g x) 0
  let fminus : E → ℝ := fun x => max (g x - f x) 0
  let fmin : E → ℝ := fun x => min (f x) (g x)
  have hfplus_meas : Measurable fplus := (hf_meas.sub hg_meas).max measurable_const
  have hfminus_meas : Measurable fminus := (hg_meas.sub hf_meas).max measurable_const
  have hfmin_meas : Measurable fmin := hf_meas.min hg_meas
  have hfplus_nn : ∀ x, 0 ≤ fplus x := fun x => le_max_right _ _
  have hfminus_nn : ∀ x, 0 ≤ fminus x := fun x => le_max_right _ _
  have hfmin_nn : ∀ x, 0 ≤ fmin x := fun x => le_min (hf_nn x) (hg_nn x)
  have hf_split : ∀ x, f x = fmin x + fplus x := by
    intro x
    rcases le_total (f x) (g x) with h | h
    · simp [fmin, fplus, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    · simp [fmin, fplus, min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hg_split : ∀ x, g x = fmin x + fminus x := by
    intro x
    rcases le_total (f x) (g x) with h | h
    · simp [fmin, fminus, min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · simp [fmin, fminus, min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  have habs_split : ∀ x, |f x - g x| = fplus x + fminus x := by
    intro x
    rcases le_total (f x) (g x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      simp [fplus, fminus, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      simp [fplus, fminus, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
  have hfplus_le : ∀ x, fplus x ≤ f x := fun x =>
    max_le (by linarith [hg_nn x]) (hf_nn x)
  have hfminus_le : ∀ x, fminus x ≤ g x := fun x =>
    max_le (by linarith [hf_nn x]) (hg_nn x)
  have hfmin_le : ∀ x, fmin x ≤ f x := fun x => min_le_left _ _
  have hfplus_int : Integrable fplus volume := by
    refine hf_int.mono hfplus_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hfplus_nn x), Real.norm_of_nonneg (hf_nn x)]
    exact hfplus_le x
  have hfminus_int : Integrable fminus volume := by
    refine hg_int.mono hfminus_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hfminus_nn x), Real.norm_of_nonneg (hg_nn x)]
    exact hfminus_le x
  have hfmin_int : Integrable fmin volume := by
    refine hf_int.mono hfmin_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hfmin_nn x), Real.norm_of_nonneg (hf_nn x)]
    exact hfmin_le x
  have hnorm_p_cont : Continuous (fun x : E => ‖x‖ ^ p) :=
    continuous_norm.rpow_const fun _ => Or.inr hp0.le
  have hfplus_mom : Integrable (fun x => fplus x * ‖x‖ ^ p) volume := by
    refine hf_mom.mono (hfplus_meas.mul hnorm_p_cont.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hnn1 : 0 ≤ fplus x * ‖x‖ ^ p :=
      mul_nonneg (hfplus_nn x) (Real.rpow_nonneg (norm_nonneg _) _)
    have hnn2 : 0 ≤ f x * ‖x‖ ^ p :=
      mul_nonneg (hf_nn x) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
    exact mul_le_mul_of_nonneg_right (hfplus_le x) (Real.rpow_nonneg (norm_nonneg _) _)
  have hfminus_mom : Integrable (fun x => fminus x * ‖x‖ ^ p) volume := by
    refine hg_mom.mono (hfminus_meas.mul hnorm_p_cont.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hnn1 : 0 ≤ fminus x * ‖x‖ ^ p :=
      mul_nonneg (hfminus_nn x) (Real.rpow_nonneg (norm_nonneg _) _)
    have hnn2 : 0 ≤ g x * ‖x‖ ^ p :=
      mul_nonneg (hg_nn x) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
    exact mul_le_mul_of_nonneg_right (hfminus_le x) (Real.rpow_nonneg (norm_nonneg _) _)
  let r : ℝ := ∫ x, fplus x
  have hr_nn : 0 ≤ r := integral_nonneg hfplus_nn
  have hr_minus : ∫ x, fminus x = r := by
    have hf_sum : ∫ x, f x = (∫ x, fmin x) + ∫ x, fplus x := by
      rw [← integral_add hfmin_int hfplus_int]
      exact integral_congr_ae (Eventually.of_forall hf_split)
    have hg_sum : ∫ x, g x = (∫ x, fmin x) + ∫ x, fminus x := by
      rw [← integral_add hfmin_int hfminus_int]
      exact integral_congr_ae (Eventually.of_forall hg_split)
    dsimp only [r]
    linarith
  have hbdd : BddBelow { c : ℝ | ∃ π : Measure (E × E),
      IsProbabilityMeasure π ∧ π.map Prod.fst = μf ∧ π.map Prod.snd = μg ∧
      Integrable (fun q : E × E => ‖q.1 - q.2‖ ^ p) π ∧
      c = (∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂π) ^ (1 / p) } := by
    refine ⟨0, ?_⟩
    rintro c ⟨_, _, _, _, _, rfl⟩
    exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  let diag : E → E × E := fun x => (x, x)
  have hdiag_meas : Measurable diag := measurable_id.prodMk measurable_id
  have hfst_diag : Prod.fst ∘ diag = id := rfl
  have hsnd_diag : Prod.snd ∘ diag = id := rfl
  have hh_cont : Continuous (fun q : E × E => ‖q.1 - q.2‖ ^ p) :=
    (continuous_fst.sub continuous_snd).norm.rpow_const fun _ => Or.inr hp0.le
  by_cases hr : r = 0
  · have hfplus_ae0 : fplus =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hfplus_nn) hfplus_int).mp hr
    have hfminus_ae0 : fminus =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hfminus_nn) hfminus_int).mp
        (hr_minus.trans hr)
    have hfg_ae : f =ᵐ[volume] g := by
      filter_upwards [hfplus_ae0, hfminus_ae0] with x hx1 hx2
      have h1 : fplus x = 0 := hx1
      have h2 : fminus x = 0 := hx2
      linarith [hf_split x, hg_split x]
    have hμeq : μf = μg := withDensity_congr_ae (hfg_ae.mono fun x hx => by simp [hx])
    let π : Measure (E × E) := μf.map diag
    have hπ_prob : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map hdiag_meas.aemeasurable
    have hfst : π.map Prod.fst = μf := by
      rw [Measure.map_map measurable_fst hdiag_meas, hfst_diag]
      exact Measure.map_id
    have hsnd : π.map Prod.snd = μg := by
      rw [Measure.map_map measurable_snd hdiag_meas, hsnd_diag, hμeq]
      exact Measure.map_id
    have hπ_int : Integrable (fun q : E × E => ‖q.1 - q.2‖ ^ p) π := by
      refine (integrable_map_measure hh_cont.measurable.aestronglyMeasurable
        hdiag_meas.aemeasurable).mpr ?_
      have h0 : ((fun q : E × E => ‖q.1 - q.2‖ ^ p) ∘ diag) = 0 := by
        ext x; simp [diag, Real.zero_rpow hp0.ne']
      rw [h0]
      exact integrable_zero _ _ _
    have hπ_val : (∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂π) ^ (1 / p) = 0 := by
      have h0 : ∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂π = 0 := by
        rw [integral_map hdiag_meas.aemeasurable hh_cont.measurable.aestronglyMeasurable]
        simp [diag, Real.zero_rpow hp0.ne']
      rw [h0, Real.zero_rpow (by positivity)]
    have hw0 : wassersteinDist d p μf μg ≤ 0 := by
      rw [← hπ_val]
      exact csInf_le hbdd ⟨π, hπ_prob, hfst, hsnd, hπ_int, rfl⟩
    refine hw0.trans (mul_nonneg (by norm_num) (Real.rpow_nonneg (integral_nonneg fun x => ?_) _))
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr)
    let μ₀ : Measure E := volume.withDensity (fun x => ENNReal.ofReal (fmin x))
    let μ₁ : Measure E := volume.withDensity (fun x => ENNReal.ofReal (fplus x))
    let μ₂ : Measure E := volume.withDensity (fun x => ENNReal.ofReal (fminus x))
    have hμ₀_univ : μ₀ Set.univ = ENNReal.ofReal (∫ x, fmin x) :=
      withDensity_ofReal_univ hfmin_nn hfmin_int
    have hμ₁_univ : μ₁ Set.univ = ENNReal.ofReal r :=
      withDensity_ofReal_univ hfplus_nn hfplus_int
    have hμ₂_univ : μ₂ Set.univ = ENNReal.ofReal r := by
      rw [withDensity_ofReal_univ hfminus_nn hfminus_int, hr_minus]
    have : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀_univ]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure μ₂ := ⟨by rw [hμ₂_univ]; exact ENNReal.ofReal_lt_top⟩
    have hμ₀₁ : μ₀ + μ₁ = μf := by
      dsimp [μ₀, μ₁, μf, densityMeasure]
      rw [← withDensity_add_left hfmin_meas.ennreal_ofReal]
      congr 1
      ext x
      simp [Pi.add_apply, hf_split x, ENNReal.ofReal_add (hfmin_nn x) (hfplus_nn x)]
    have hμ₀₂ : μ₀ + μ₂ = μg := by
      dsimp [μ₀, μ₂, μg, densityMeasure]
      rw [← withDensity_add_left hfmin_meas.ennreal_ofReal]
      congr 1
      ext x
      simp [Pi.add_apply, hg_split x, ENNReal.ofReal_add (hfmin_nn x) (hfminus_nn x)]
    let c : ENNReal := ENNReal.ofReal r⁻¹
    let π : Measure (E × E) := μ₀.map diag + c • (μ₁.prod μ₂)
    have hcr : c * ENNReal.ofReal r = 1 := by
      dsimp [c]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne',
        ENNReal.ofReal_one]
    have hfst : π.map Prod.fst = μf := by
      dsimp [π]
      rw [Measure.map_add _ _ measurable_fst, Measure.map_smul,
        Measure.map_map measurable_fst hdiag_meas, hfst_diag, Measure.map_id, Measure.map_fst_prod,
        hμ₂_univ, smul_smul, hcr, one_smul, hμ₀₁]
    have hsnd : π.map Prod.snd = μg := by
      dsimp [π]
      rw [Measure.map_add _ _ measurable_snd, Measure.map_smul,
        Measure.map_map measurable_snd hdiag_meas, hsnd_diag, Measure.map_id, Measure.map_snd_prod,
        hμ₁_univ, smul_smul, hcr, one_smul, hμ₀₂]
    have hπ_prob : IsProbabilityMeasure π := by
      refine ⟨?_⟩
      have h1 : (π.map Prod.fst) Set.univ = 1 := by rw [hfst]; exact measure_univ
      simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h1
    have hπ₀_int : Integrable (fun q : E × E => ‖q.1 - q.2‖ ^ p) (μ₀.map diag) := by
      refine (integrable_map_measure hh_cont.measurable.aestronglyMeasurable
        hdiag_meas.aemeasurable).mpr ?_
      have h0 : ((fun q : E × E => ‖q.1 - q.2‖ ^ p) ∘ diag) = 0 := by
        ext x; simp [diag, Real.zero_rpow hp0.ne']
      rw [h0]
      exact integrable_zero _ _ _
    have hπ₀_val : ∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂(μ₀.map diag) = 0 := by
      rw [integral_map hdiag_meas.aemeasurable hh_cont.measurable.aestronglyMeasurable]
      simp [diag, Real.zero_rpow hp0.ne']
    obtain ⟨hμ₁_mom, hμ₁_eq⟩ := integrable_norm_rpow_withDensity hfplus_meas hfplus_nn hfplus_mom
    obtain ⟨hμ₂_mom, hμ₂_eq⟩ := integrable_norm_rpow_withDensity hfminus_meas hfminus_nn hfminus_mom
    have hprod_bound : Integrable (fun q : E × E => (2 : ℝ) ^ p * (‖q.1‖ ^ p + ‖q.2‖ ^ p))
        (μ₁.prod μ₂) :=
      ((hμ₁_mom.comp_fst μ₂).add (hμ₂_mom.comp_snd μ₁)).const_mul ((2 : ℝ) ^ p)
    have hprod_int : Integrable (fun q : E × E => ‖q.1 - q.2‖ ^ p) (μ₁.prod μ₂) := by
      refine hprod_bound.mono hh_cont.measurable.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (by positivity)]
      exact norm_sub_rpow_le hp0.le q.1 q.2
    have hπ_int : Integrable (fun q : E × E => ‖q.1 - q.2‖ ^ p) π :=
      integrable_add_measure.mpr ⟨hπ₀_int, hprod_int.smul_measure ENNReal.ofReal_ne_top⟩
    have hμ₁_real : μ₁.real Set.univ = r := by
      simp [Measure.real, hμ₁_univ, ENNReal.toReal_ofReal hr_pos.le]
    have hμ₂_real : μ₂.real Set.univ = r := by
      simp [Measure.real, hμ₂_univ, ENNReal.toReal_ofReal hr_pos.le]
    have hq1 : ∫ q : E × E, ‖q.1‖ ^ p ∂(μ₁.prod μ₂) = r * ∫ x, fplus x * ‖x‖ ^ p := by
      rw [integral_prod _ (hμ₁_mom.comp_fst μ₂)]
      simp only [integral_const, smul_eq_mul, hμ₂_real, integral_const_mul, hμ₁_eq]
    have hq2 : ∫ q : E × E, ‖q.2‖ ^ p ∂(μ₁.prod μ₂) = r * ∫ y, fminus y * ‖y‖ ^ p := by
      rw [integral_prod _ (hμ₂_mom.comp_snd μ₁)]
      simp only [hμ₂_eq, integral_const, smul_eq_mul, hμ₁_real]
    have hmom_sum : (∫ x, fplus x * ‖x‖ ^ p) + (∫ x, fminus x * ‖x‖ ^ p) =
        ∫ x, |f x - g x| * ‖x‖ ^ p := by
      rw [← integral_add hfplus_mom hfminus_mom]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [habs_split x, add_mul]
    have hprod_le : ∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂(μ₁.prod μ₂) ≤
        (2 : ℝ) ^ p * (r * ∫ x, |f x - g x| * ‖x‖ ^ p) := by
      calc ∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂(μ₁.prod μ₂)
          ≤ ∫ q : E × E, (2 : ℝ) ^ p * (‖q.1‖ ^ p + ‖q.2‖ ^ p) ∂(μ₁.prod μ₂) :=
              integral_mono hprod_int hprod_bound fun q => norm_sub_rpow_le hp0.le q.1 q.2
        _ = (2 : ℝ) ^ p *
              ((∫ q : E × E, ‖q.1‖ ^ p ∂(μ₁.prod μ₂)) +
                (∫ q : E × E, ‖q.2‖ ^ p ∂(μ₁.prod μ₂))) := by
              rw [integral_const_mul, integral_add (hμ₁_mom.comp_fst μ₂) (hμ₂_mom.comp_snd μ₁)]
        _ = (2 : ℝ) ^ p * (r * ∫ x, |f x - g x| * ‖x‖ ^ p) := by
              rw [hq1, hq2, ← mul_add, hmom_sum]
    have hπ_le : ∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂π ≤ (2 : ℝ) ^ p * ∫ x, |f x - g x| * ‖x‖ ^ p := by
      dsimp [π]
      rw [integral_add_measure hπ₀_int (hprod_int.smul_measure ENNReal.ofReal_ne_top),
        hπ₀_val, zero_add, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hr_pos.le)]
      calc r⁻¹ * ∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂(μ₁.prod μ₂)
          ≤ r⁻¹ * ((2 : ℝ) ^ p * (r * ∫ x, |f x - g x| * ‖x‖ ^ p)) :=
              mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hr_pos.le)
        _ = (2 : ℝ) ^ p * ∫ x, |f x - g x| * ‖x‖ ^ p := by
              field_simp [hr_pos.ne']
    have hrpow_le : (∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂π) ^ (1 / p) ≤
        2 * (∫ x, |f x - g x| * ‖x‖ ^ p) ^ (1 / p) := by
      calc (∫ q : E × E, ‖q.1 - q.2‖ ^ p ∂π) ^ (1 / p)
          ≤ ((2 : ℝ) ^ p * ∫ x, |f x - g x| * ‖x‖ ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
                hπ_le (by positivity)
        _ = ((2 : ℝ) ^ p) ^ (1 / p) * (∫ x, |f x - g x| * ‖x‖ ^ p) ^ (1 / p) :=
              Real.mul_rpow (by positivity) (integral_nonneg fun x =>
                mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        _ = 2 * (∫ x, |f x - g x| * ‖x‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact (csInf_le hbdd ⟨π, hπ_prob, hfst, hsnd, hπ_int, rfl⟩).trans hrpow_le
