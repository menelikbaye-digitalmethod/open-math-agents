import OMAStatements.S_mo_120509

open MeasureTheory Complex Real Filter Topology
open scoped FourierTransform ComplexInnerProductSpace ENNReal

namespace OMA_mo_120509_Proof

/-- The `L²` Fourier transform agrees a.e. with the `L¹` Fourier integral for functions in
`L¹ ∩ L²`. -/
private lemma fourier_toLp_ae_eq {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  have hloc1 : LocallyIntegrable ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) volume :=
    (Lp.memLp (𝓕 (hf2.toLp f))).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hf1
  have hloc2 : LocallyIntegrable (𝓕 f) volume := hcont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 fun g hg_diff hg_cpt => ?_
  have hg_cptC : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg_diffC : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  let gs : SchwartzMap ℝ ℂ := hg_cptC.toSchwartzMap hg_diffC
  have hgs_apply : ∀ x : ℝ, gs x = (g x : ℂ) := fun _ => rfl
  have h1 : ∫ x : ℝ, g x • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) x =
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution ℝ ℂ) gs := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hgs_apply, Complex.real_smul, smul_eq_mul]
  have h2 : ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution ℝ ℂ) gs =
      ∫ t : ℝ, (𝓕 gs) t • f t := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with t ht
    rw [ht]
  have h3 : ∫ t : ℝ, (𝓕 gs) t • f t = ∫ ξ : ℝ, gs ξ • (𝓕 f) ξ := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (L := innerₗ ℝ) Real.continuous_fourierChar (by fun_prop) hf1 gs.integrable
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
      ext
      simp [innerₗ]
    rw [hflip] at hswap
    have hgs_eq : ∀ t : ℝ, (𝓕 gs) t = 𝓕 (gs : ℝ → ℂ) t := fun _ => rfl
    calc
      ∫ t : ℝ, (𝓕 gs) t • f t
          = ∫ t : ℝ, f t • (𝓕 (gs : ℝ → ℂ)) t := by
            congr 1; ext t; rw [hgs_eq, smul_eq_mul, smul_eq_mul, mul_comm]
      _ = ∫ ξ : ℝ, (𝓕 f) ξ • gs ξ := hswap.symm
      _ = ∫ ξ : ℝ, gs ξ • (𝓕 f) ξ := by
            congr 1; ext ξ; rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h1, h2, h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hgs_apply, Complex.real_smul, smul_eq_mul]

/-- The `L¹ → L∞` bilinear bound for the `L²` Fourier transform on `L¹ ∩ L²`. -/
private lemma norm_integral_fourier_mul_le_L1 {f g : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) (hg1 : Integrable g) :
    ‖∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖ ≤ (∫ t : ℝ, ‖f t‖) * (∫ ξ : ℝ, ‖g ξ‖) := by
  calc
    ‖∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖
        ≤ ∫ ξ : ℝ, ‖((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ : ℝ, ‖(𝓕 f) ξ * g ξ‖ := by
          refine integral_congr_ae ?_
          filter_upwards [fourier_toLp_ae_eq hf1 hf2] with ξ hξ
          rw [hξ]
    _ ≤ ∫ ξ : ℝ, (∫ t : ℝ, ‖f t‖) * ‖g ξ‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hg1.norm.const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (norm_nonneg _)
    _ = (∫ t : ℝ, ‖f t‖) * (∫ ξ : ℝ, ‖g ξ‖) := integral_const_mul _ _

/-- Real part of the integral of a real-valued function coerced to `ℂ`. -/
private lemma re_integral_ofReal (f : ℝ → ℝ) :
    (∫ t : ℝ, (f t : ℂ)).re = ∫ t : ℝ, f t := by
  have h : ∫ t : ℝ, (f t : ℂ) = ((∫ t : ℝ, f t : ℝ) : ℂ) := integral_ofReal
  rw [h, Complex.ofReal_re]

/-- `‖f‖₂² = ∫ ‖f t‖²` for `f : Lp ℂ 2 volume`. -/
private lemma lp_norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have h1 : (⟪f, f⟫).re = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : ⟪f, f⟫ = ∫ t : ℝ, ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    congr 1; ext t
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h1, h2, re_integral_ofReal]

/-- `L²` norm squared of `hf2.toLp f` equals `∫ ‖f t‖²`. -/
private lemma toLp_norm_sq_eq_integral {f : ℝ → ℂ} (hf2 : MemLp f 2) :
    ‖hf2.toLp f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf2.coeFn_toLp] with t ht
  rw [ht]

/-- The `L² → L²` bilinear bound for the `L²` Fourier transform. -/
private lemma norm_integral_fourier_mul_le_L2 {f g : ℝ → ℂ}
    (hf2 : MemLp f 2) (hg2 : MemLp g 2) :
    ‖∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖ ≤ ‖hf2.toLp f‖ * ‖hg2.toLp g‖ := by
  have hsg2 : MemLp (fun ξ => star (g ξ)) 2 := by
    refine ⟨hg2.aestronglyMeasurable.star, ?_⟩
    have hEq : eLpNorm (fun ξ => star (g ξ)) 2 volume = eLpNorm g 2 volume :=
      eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun ξ => by simp)
    rw [hEq]
    exact hg2.eLpNorm_lt_top
  have hinner : ∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ =
      ⟪hsg2.toLp (fun ξ => star (g ξ)), 𝓕 (hf2.toLp f)⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hsg2.coeFn_toLp] with ξ hξ
    rw [hξ, RCLike.inner_apply, starRingEnd_apply, star_star]
  have hnorm_sg : ‖hsg2.toLp (fun ξ => star (g ξ))‖ = ‖hg2.toLp g‖ := by
    have hsq : ‖hsg2.toLp (fun ξ => star (g ξ))‖ ^ 2 = ‖hg2.toLp g‖ ^ 2 := by
      rw [toLp_norm_sq_eq_integral, toLp_norm_sq_eq_integral]
      congr 1; ext ξ; simp
    nlinarith [norm_nonneg (hsg2.toLp (fun ξ => star (g ξ))), norm_nonneg (hg2.toLp g)]
  rw [hinner]
  calc
    ‖⟪hsg2.toLp (fun ξ => star (g ξ)), 𝓕 (hf2.toLp f)⟫‖
        ≤ ‖hsg2.toLp (fun ξ => star (g ξ))‖ * ‖𝓕 (hf2.toLp f)‖ := norm_inner_le_norm _ _
    _ = ‖hg2.toLp g‖ * ‖hf2.toLp f‖ := by rw [hnorm_sg, Lp.norm_fourier_eq]
    _ = ‖hf2.toLp f‖ * ‖hg2.toLp g‖ := mul_comm _ _

/-- Every integrable simple function belongs to `L²`. -/
private lemma simpleFunc_memLp_two (f : SimpleFunc ℝ ℂ) (hf : Integrable f) : MemLp f 2 := by
  have hbdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
    use (f.range.image fun a => ‖a‖).sup' (Finset.image_nonempty.2 ⟨f 0, f.mem_range_self 0⟩) id
    intro x
    exact Finset.le_sup' (f := id) (Finset.mem_image_of_mem _ (f.mem_range_self x))
  rcases hbdd with ⟨C, hC⟩
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) := by
    refine (hf.norm.const_mul C).mono' (f.measurable.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm f.measurable.aestronglyMeasurable).2 hsq

/-- Preimage of a nonzero value under an integrable simple function has finite measure. -/
private lemma simpleFunc_measure_preimage_lt_top (f : SimpleFunc ℝ ℂ) (hf : Integrable f)
    {a : ℂ} (ha : a ≠ 0) : volume (f ⁻¹' {a}) < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hle : ∫⁻ x, ‖f x‖ₑ ∂volume ≥ ∫⁻ x in f ⁻¹' {a}, ‖f x‖ₑ ∂volume :=
    setLIntegral_le_lintegral _ _
  have hset : ∫⁻ x in f ⁻¹' {a}, ‖f x‖ₑ ∂volume = ‖a‖ₑ * volume (f ⁻¹' {a}) := by
    have : Set.EqOn (fun x => ‖f x‖ₑ) (fun _ => ‖a‖ₑ) (f ⁻¹' {a}) := by
      intro x hx
      have hfx : f x = a := Set.mem_singleton_iff.1 hx
      dsimp only
      rw [hfx]
    rw [setLIntegral_congr_fun (f.measurableSet_preimage {a}) this, setLIntegral_const]
  rw [hset, htop, ENNReal.mul_top (enorm_ne_zero.2 ha)] at hle
  exact (lt_top_iff_ne_top.1 hf.hasFiniteIntegral) (top_unique hle)

/-- Simple function decomposition into indicators of nonzero fibers. -/
private lemma simpleFunc_map_eq_sum (f : SimpleFunc ℝ ℂ) (φ : ℂ → ℂ) (hφ0 : φ 0 = 0) (x : ℝ) :
    φ (f x) = ∑ a ∈ f.range.erase 0, φ a • (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) x := by
  by_cases hfx : f x = 0
  · rw [hfx, hφ0]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
    have hx : x ∉ f ⁻¹' {a} := by simp [hfx, ha0.symm]
    simp [Set.indicator_of_notMem hx]
  · have hmem : f x ∈ f.range.erase 0 := Finset.mem_erase.2 ⟨hfx, f.mem_range_self x⟩
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro a _ hne
      have hx : x ∉ f ⁻¹' {a} := by simp [hne.symm]
      simp [Set.indicator_of_notMem hx]
    · intro hnot; exact absurd hmem hnot

/-- Mapping an integrable simple function by `φ` with `φ 0 = 0` yields an integrable simple
function. -/
private lemma simpleFunc_map_integrable (f : SimpleFunc ℝ ℂ) (hf : Integrable f)
    (φ : ℂ → ℂ) (hφ0 : φ 0 = 0) : Integrable (f.map φ) := by
  have heq : (f.map φ : ℝ → ℂ) = fun x =>
      ∑ a ∈ f.range.erase 0, φ a • (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) x := by
    ext x
    exact simpleFunc_map_eq_sum f φ hφ0 x
  rw [heq]
  refine integrable_finsetSum _ fun a ha => ?_
  have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
  have hfin : volume (f ⁻¹' {a}) < ⊤ := simpleFunc_measure_preimage_lt_top f hf ha0
  exact (integrable_indicator_iff (f.measurableSet_preimage {a})).2
    (integrableOn_const hfin.ne) |>.smul (φ a)

/-- Power family for Riesz-Thorin interpolation between `(L¹, L¹)` and `(L², L²)`. -/
private noncomputable def rtMap (p : ℝ) (z : ℂ) (a : ℂ) : ℂ :=
  if a = 0 then 0 else ((‖a‖ : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * (a / (‖a‖ : ℂ))

private lemma rtMap_zero (p : ℝ) (z : ℂ) : rtMap p z 0 = 0 := by simp [rtMap]

private lemma norm_rtMap {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z.re ≤ 1) (a : ℂ) :
    ‖rtMap p z a‖ = ‖a‖ ^ (p * (1 - z.re / 2)) := by
  by_cases ha : a = 0
  · have hexp : p * (1 - z.re / 2) ≠ 0 := by
      have : 0 < 1 - z.re / 2 := by linarith
      exact (mul_pos hp this).ne'
    simp [rtMap, ha, Real.zero_rpow hexp]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    simp only [rtMap, if_neg ha, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    congr 1
    simp [mul_re, sub_re, div_ofNat_re]

private lemma rtMap_at_theta {p : ℝ} (hp : 0 < p) (a : ℂ) :
    rtMap p ((2 - 2 / p : ℝ) : ℂ) a = a := by
  by_cases ha : a = 0
  · simp [rtMap, ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hexp : (p : ℂ) * (1 - ((2 - 2 / p : ℝ) : ℂ) / 2) = 1 := by
      have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
      push_cast
      field_simp [hp0]
      ring
    simp only [rtMap, if_neg ha, hexp, Complex.cpow_one]
    have hnorm0 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    exact mul_div_cancel₀ a hnorm0

/-- Pointwise a.e. evaluation of a finite sum in `L²`. -/
private lemma lp_coeFn_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → Lp ℂ 2 (volume : Measure ℝ)) :
    ((∑ i ∈ s, u i : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] fun x => ∑ i ∈ s, (u i : ℝ → ℂ) x := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hx1, Pi.add_apply, hx2]

/-- Bilinear Riesz-Thorin bound for normalized integrable simple functions. -/
private lemma riesz_thorin_simple_unit {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (f g : SimpleFunc ℝ ℂ) (hf : Integrable f) (hg : Integrable g)
    (hf_p : ∫ x : ℝ, ‖f x‖ ^ p = 1) (hg_p : ∫ x : ℝ, ‖g x‖ ^ p = 1) :
    ‖∫ ξ : ℝ, ((𝓕 ((simpleFunc_memLp_two f hf).toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖ ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hmemA : ∀ a ∈ f.range.erase 0,
      MemLp ((f ⁻¹' {a}).indicator (fun _ => (1 : ℂ))) 2 := fun a ha => by
    have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
    have hfin := simpleFunc_measure_preimage_lt_top f hf ha0
    exact memLp_indicator_const 2 (f.measurableSet_preimage {a}) (1 : ℂ) (Or.inr hfin.ne)
  have hmemB : ∀ b ∈ g.range.erase 0,
      MemLp ((g ⁻¹' {b}).indicator (fun _ => (1 : ℂ))) 2 := fun b hb => by
    have hb0 : b ≠ 0 := (Finset.mem_erase.1 hb).1
    have hfin := simpleFunc_measure_preimage_lt_top g hg hb0
    exact memLp_indicator_const 2 (g.measurableSet_preimage {b}) (1 : ℂ) (Or.inr hfin.ne)
  let indA : ℂ → Lp ℂ 2 volume := fun a =>
    if ha : a ∈ f.range.erase 0 then (hmemA a ha).toLp _ else 0
  let FA : ℂ → Lp ℂ 2 volume := fun a => 𝓕 (indA a)
  let c : ℂ → ℂ → ℂ := fun a b =>
    ∫ ξ : ℝ, (FA a : ℝ → ℂ) ξ * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) ξ
  let Φ : ℂ → ℂ := fun z =>
    ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0, rtMap p z a * rtMap p z b * c a b
  have hΦ_eq : ∀ z : ℂ,
      let fz := f.map (rtMap p z)
      let gz := g.map (rtMap p z)
      let hfz1 : Integrable fz := simpleFunc_map_integrable f hf (rtMap p z) (rtMap_zero p z)
      let hfz2 : MemLp fz 2 := simpleFunc_memLp_two fz hfz1
      Φ z = ∫ ξ : ℝ, ((𝓕 (hfz2.toLp fz) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gz ξ := by
    intro z fz gz hfz1 hfz2
    have htoLp_eq : hfz2.toLp fz = ∑ a ∈ f.range.erase 0, rtMap p z a • indA a := by
      have hsum_ae : ((∑ a ∈ f.range.erase 0, rtMap p z a • indA a : Lp ℂ 2 volume) : ℝ → ℂ)
          =ᵐ[volume] (fz : ℝ → ℂ) := by
        have h1 := lp_coeFn_finset_sum (f.range.erase 0) (fun a => rtMap p z a • indA a)
        have h2 : ∀ a ∈ f.range.erase 0,
            ((rtMap p z a • indA a : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            fun x => rtMap p z a • (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) x := by
          intro a ha
          filter_upwards [Lp.coeFn_smul (rtMap p z a) (indA a), (hmemA a ha).coeFn_toLp]
            with x hx1 hx2
          rw [hx1, Pi.smul_apply]
          simp only [indA, dif_pos ha, hx2]
        have h2all : ∀ᵐ x ∂volume, ∀ a ∈ f.range.erase 0,
            ((rtMap p z a • indA a : Lp ℂ 2 volume) : ℝ → ℂ) x =
            rtMap p z a • (f ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) x :=
          (ae_ball_iff (f.range.erase 0).countable_toSet).2 h2
        filter_upwards [h1, h2all] with x hx1 hx2
        rw [hx1, Finset.sum_congr rfl fun a ha => hx2 a ha]
        exact (simpleFunc_map_eq_sum f (rtMap p z) (rtMap_zero p z) x).symm
      apply Lp.ext
      exact hfz2.coeFn_toLp.trans hsum_ae.symm
    have hF_eq : 𝓕 (hfz2.toLp fz) = ∑ a ∈ f.range.erase 0, rtMap p z a • FA a := by
      rw [htoLp_eq]
      change Lp.fourierTransformₗᵢ ℝ ℂ _ = _
      simp only [map_sum, map_smul]
      rfl
    have hF_ae : ((𝓕 (hfz2.toLp fz) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] fun ξ =>
        ∑ a ∈ f.range.erase 0, rtMap p z a * (FA a : ℝ → ℂ) ξ := by
      rw [hF_eq]
      have h1 := lp_coeFn_finset_sum (f.range.erase 0) (fun a => rtMap p z a • FA a)
      have h2 : ∀ a ∈ f.range.erase 0,
          ((rtMap p z a • FA a : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
          fun ξ => rtMap p z a * (FA a : ℝ → ℂ) ξ := by
        intro a _
        filter_upwards [Lp.coeFn_smul (rtMap p z a) (FA a)] with ξ hξ
        simp [hξ, smul_eq_mul]
      have h2all := (ae_ball_iff (f.range.erase 0).countable_toSet).2 h2
      filter_upwards [h1, h2all] with ξ hξ1 hξ2
      rw [hξ1]
      exact Finset.sum_congr rfl fun a ha => hξ2 a ha
    have hterm_int : ∀ a ∈ f.range.erase 0, ∀ b ∈ g.range.erase 0,
        Integrable (fun ξ : ℝ =>
          (rtMap p z a * (FA a : ℝ → ℂ) ξ) *
            (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) ξ)) := by
      intro a _ b hb
      have h1 : MemLp (fun ξ => rtMap p z a * (FA a : ℝ → ℂ) ξ) 2 :=
        (Lp.memLp (FA a)).const_mul (rtMap p z a)
      have h2 : MemLp (fun ξ => rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) ξ) 2 :=
        (hmemB b hb).const_mul (rtMap p z b)
      exact h1.integrable_mul h2
    calc
      Φ z = ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
              ∫ ξ : ℝ, (rtMap p z a * (FA a : ℝ → ℂ) ξ) *
                (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) ξ) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [c, ← integral_const_mul]
            congr 1; ext ξ; ring
      _ = ∑ a ∈ f.range.erase 0,
            ∫ ξ : ℝ, ∑ b ∈ g.range.erase 0,
              (rtMap p z a * (FA a : ℝ → ℂ) ξ) *
                (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) ξ) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            exact (integral_finsetSum _ fun b hb => hterm_int a ha b hb).symm
      _ = ∫ ξ : ℝ, ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
            (rtMap p z a * (FA a : ℝ → ℂ) ξ) *
              (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) ξ) := by
            have hsum_int : ∀ a ∈ f.range.erase 0, Integrable (fun ξ : ℝ =>
                ∑ b ∈ g.range.erase 0,
                  (rtMap p z a * (FA a : ℝ → ℂ) ξ) *
                    (rtMap p z b * (g ⁻¹' {b}).indicator (fun _ => (1 : ℂ)) ξ)) :=
              fun a ha => integrable_finsetSum _ fun b hb => hterm_int a ha b hb
            exact (integral_finsetSum _ hsum_int).symm
      _ = ∫ ξ : ℝ, ((𝓕 (hfz2.toLp fz) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gz ξ := by
            refine integral_congr_ae ?_
            filter_upwards [hF_ae] with ξ hξ
            rw [hξ, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            have hgξ := simpleFunc_map_eq_sum g (rtMap p z) (rtMap_zero p z) ξ
            simpa only [gz, SimpleFunc.coe_map, Function.comp_apply, smul_eq_mul] using hgξ.symm
  -- Holomorphicity of Φ on ℂ
  have hΦ_diff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun a ha => Differentiable.fun_sum fun b hb => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.1 hb).1
    have hdiff_rt : ∀ {w : ℂ}, w ≠ 0 → Differentiable ℂ (fun z => rtMap p z w) := by
      intro w hw
      have hpos : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hw).ne'
      have hfun : (fun z => rtMap p z w) =
          fun z => ((‖w‖ : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * (w / (‖w‖ : ℂ)) := by
        ext z; simp [rtMap, hw]
      rw [hfun]
      refine Differentiable.mul_const ?_ _
      refine Differentiable.const_cpow ?_ (Or.inl hpos)
      exact (differentiable_const (1 : ℂ)).sub (differentiable_id.div_const 2) |>.const_mul (p : ℂ)
    exact ((hdiff_rt ha0).mul (hdiff_rt hb0)).mul_const (c a b)
  -- Boundedness of Φ on the vertical closed strip [0, 1]
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
        max 1 (‖a‖ ^ p) * max 1 (‖b‖ ^ p) * ‖c a b‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hrt_le : ∀ w : ℂ, ‖rtMap p z w‖ ≤ max 1 (‖w‖ ^ p) := by
      intro w
      rw [norm_rtMap hp0 hz1]
      have hexp0 : 0 ≤ p * (1 - z.re / 2) := by nlinarith
      have hexp_le : p * (1 - z.re / 2) ≤ p := by nlinarith
      by_cases hw : ‖w‖ ≤ 1
      · exact (Real.rpow_le_one (norm_nonneg w) hw hexp0).trans (le_max_left _ _)
      · push Not at hw
        exact (Real.rpow_le_rpow_of_exponent_le hw.le hexp_le).trans (le_max_right _ _)
    simp only [Function.comp_apply, Φ]
    calc
      ‖∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0, rtMap p z a * rtMap p z b * c a b‖
          ≤ ∑ a ∈ f.range.erase 0,
              ‖∑ b ∈ g.range.erase 0, rtMap p z a * rtMap p z b * c a b‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
            ‖rtMap p z a * rtMap p z b * c a b‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ a ∈ f.range.erase 0, ∑ b ∈ g.range.erase 0,
            max 1 (‖a‖ ^ p) * max 1 (‖b‖ ^ p) * ‖c a b‖ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hrt_le a) (hrt_le b) (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _)))
            (norm_nonneg _)
  -- Left boundary Re(z) = 0: L¹ → L∞ bound
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ 1 := by
    intro z hz
    have hre : z.re = 0 := hz
    have hz1 : z.re ≤ 1 := by linarith
    rw [hΦ_eq z]
    set fz := f.map (rtMap p z)
    set gz := g.map (rtMap p z)
    have hfz1 : Integrable fz := simpleFunc_map_integrable f hf (rtMap p z) (rtMap_zero p z)
    have hgz1 : Integrable gz := simpleFunc_map_integrable g hg (rtMap p z) (rtMap_zero p z)
    have hfz2 : MemLp fz 2 := simpleFunc_memLp_two fz hfz1
    have hnorm_fz : ∫ t : ℝ, ‖fz t‖ = 1 := by
      rw [← hf_p]
      congr 1; ext t
      simp only [fz, SimpleFunc.coe_map, Function.comp_apply, norm_rtMap hp0 hz1, hre]
      ring_nf
    have hnorm_gz : ∫ ξ : ℝ, ‖gz ξ‖ = 1 := by
      rw [← hg_p]
      congr 1; ext ξ
      simp only [gz, SimpleFunc.coe_map, Function.comp_apply, norm_rtMap hp0 hz1, hre]
      ring_nf
    calc
      ‖∫ ξ : ℝ, ((𝓕 (hfz2.toLp fz) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gz ξ‖
          ≤ (∫ t : ℝ, ‖fz t‖) * (∫ ξ : ℝ, ‖gz ξ‖) := norm_integral_fourier_mul_le_L1 hfz1 hfz2 hgz1
      _ = 1 := by rw [hnorm_fz, hnorm_gz, mul_one]
  -- Right boundary Re(z) = 1: L² → L² bound
  have hright : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ 1 := by
    intro z hz
    have hre : z.re = 1 := hz
    have hz1 : z.re ≤ 1 := by linarith
    rw [hΦ_eq z]
    set fz := f.map (rtMap p z)
    set gz := g.map (rtMap p z)
    have hfz1 : Integrable fz := simpleFunc_map_integrable f hf (rtMap p z) (rtMap_zero p z)
    have hgz1 : Integrable gz := simpleFunc_map_integrable g hg (rtMap p z) (rtMap_zero p z)
    have hfz2 : MemLp fz 2 := simpleFunc_memLp_two fz hfz1
    have hgz2 : MemLp gz 2 := simpleFunc_memLp_two gz hgz1
    have hnorm_fz_sq : ‖hfz2.toLp fz‖ ^ 2 = 1 := by
      rw [toLp_norm_sq_eq_integral, ← hf_p]
      congr 1; ext t
      simp only [fz, SimpleFunc.coe_map, Function.comp_apply, norm_rtMap hp0 hz1, hre]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hnorm_gz_sq : ‖hgz2.toLp gz‖ ^ 2 = 1 := by
      rw [toLp_norm_sq_eq_integral, ← hg_p]
      congr 1; ext ξ
      simp only [gz, SimpleFunc.coe_map, Function.comp_apply, norm_rtMap hp0 hz1, hre]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hnorm_fz : ‖hfz2.toLp fz‖ = 1 := by nlinarith [norm_nonneg (hfz2.toLp fz)]
    have hnorm_gz : ‖hgz2.toLp gz‖ = 1 := by nlinarith [norm_nonneg (hgz2.toLp gz)]
    calc
      ‖∫ ξ : ℝ, ((𝓕 (hfz2.toLp fz) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gz ξ‖
          ≤ ‖hfz2.toLp fz‖ * ‖hgz2.toLp gz‖ := norm_integral_fourier_mul_le_L2 hfz2 hgz2
      _ = 1 := by rw [hnorm_fz, hnorm_gz, mul_one]
  -- Evaluate Hadamard three-lines at z = 2 - 2 / p ∈ (0, 1)
  let θ : ℝ := 2 - 2 / p
  have hθ0 : 0 ≤ θ := by
    have : 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
    dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by
    have : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
    dsimp [θ]; linarith
  have hz_mem : ((θ : ℂ)) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0, hθ1]
  have hH := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := Φ) (z := (θ : ℂ)) (a := 1) (b := 1) (l := 0) (u := 1)
    zero_lt_one hz_mem hΦ_diff.diffContOnCl hΦ_bdd hleft hright
  simp only [Real.one_rpow, mul_one] at hH
  have hf_eq : f.map (rtMap p (θ : ℂ)) = f := by
    ext x; exact rtMap_at_theta hp0 (f x)
  have hg_eq : g.map (rtMap p (θ : ℂ)) = g := by
    ext x; exact rtMap_at_theta hp0 (g x)
  have hΦθ := hΦ_eq (θ : ℂ)
  dsimp only at hΦθ
  let hθ2 : MemLp (f.map (rtMap p (θ : ℂ))) 2 :=
    simpleFunc_memLp_two (f.map (rtMap p (θ : ℂ)))
      (simpleFunc_map_integrable f hf (rtMap p (θ : ℂ)) (rtMap_zero p (θ : ℂ)))
  have htoLp_eq' : hθ2.toLp (f.map (rtMap p (θ : ℂ))) = (simpleFunc_memLp_two f hf).toLp f := by
    apply Lp.ext
    filter_upwards [hθ2.coeFn_toLp, (simpleFunc_memLp_two f hf).coeFn_toLp]
      with x hx1 hx2
    rw [hx1, hx2, hf_eq]
  rw [htoLp_eq'] at hΦθ
  have hΦθ' : Φ (θ : ℂ) = ∫ ξ : ℝ, ((𝓕 ((simpleFunc_memLp_two f hf).toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ := by
    rw [hΦθ]
    congr 1; ext ξ; rw [hg_eq]
  rw [← hΦθ']
  exact hH

/-- For `1 ≤ p ≤ 2` and `u ≥ 0`, `u ^ p ≤ u + u ^ 2`. -/
private lemma rpow_le_add_sq {p u : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hu : 0 ≤ u) :
    u ^ p ≤ u + u ^ 2 := by
  by_cases h1 : u ≤ 1
  · calc
      u ^ p ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hu h1 (by linarith) hp1
      _ = u := Real.rpow_one u
      _ ≤ u + u ^ 2 := le_add_of_nonneg_right (sq_nonneg u)
  · push Not at h1
    calc
      u ^ p ≤ u ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hp2
      _ = u ^ 2 := Real.rpow_two u
      _ ≤ u + u ^ 2 := le_add_of_nonneg_left hu

/-- `‖f‖ ^ p` is integrable whenever `f ∈ L¹ ∩ L²` and `1 ≤ p ≤ 2`. -/
private lemma integrable_norm_rpow_of_L1_L2 {f : ℝ → ℂ} {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Integrable (fun x : ℝ => ‖f x‖ ^ p) := by
  have hsq : Integrable (fun x : ℝ => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).1 hf2
  refine (hf1.norm.add hsq).mono'
    (hf1.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact rpow_le_add_sq hp1 hp2 (norm_nonneg _)

/-- Bilinear Riesz-Thorin bound for arbitrary integrable simple functions. -/
private lemma riesz_thorin_simple {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (f g : SimpleFunc ℝ ℂ) (hf : Integrable f) (hg : Integrable g) :
    ‖∫ ξ : ℝ, ((𝓕 ((simpleFunc_memLp_two f hf).toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖ ≤
      (∫ x : ℝ, ‖f x‖ ^ p) ^ (1 / p) * (∫ ξ : ℝ, ‖g ξ‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hf2 : MemLp f 2 := simpleFunc_memLp_two f hf
  have hg2 : MemLp g 2 := simpleFunc_memLp_two g hg
  have hfp_int : Integrable (fun x => ‖f x‖ ^ p) :=
    integrable_norm_rpow_of_L1_L2 hp1.le hp2.le hf hf2
  have hgp_int : Integrable (fun ξ => ‖g ξ‖ ^ p) :=
    integrable_norm_rpow_of_L1_L2 hp1.le hp2.le hg hg2
  set If := ∫ x : ℝ, ‖f x‖ ^ p
  set Ig := ∫ ξ : ℝ, ‖g ξ‖ ^ p
  have hIf0 : 0 ≤ If := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hIg0 : 0 ≤ Ig := integral_nonneg fun ξ => Real.rpow_nonneg (norm_nonneg _) _
  by_cases hIfz : If = 0
  · have hae : ∀ᵐ x ∂volume, ‖f x‖ ^ p = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _) hfp_int).1 hIfz
    have hf0 : (f : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      have : ‖f x‖ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hx
      exact norm_eq_zero.1 this
    have htoLp0 : hf2.toLp f = 0 := by
      apply Lp.ext
      exact hf2.coeFn_toLp.trans (hf0.trans (Lp.coeFn_zero ℂ 2 volume).symm)
    have hF0 : 𝓕 (hf2.toLp f) = 0 := by rw [htoLp0]; exact map_zero (Lp.fourierTransformₗᵢ ℝ ℂ)
    have hI0 : ∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ = 0 := by
      rw [hF0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ
      rw [hξ]; simp
    rw [hI0, norm_zero]
    positivity
  · by_cases hIgz : Ig = 0
    · have hae : ∀ᵐ ξ ∂volume, ‖g ξ‖ ^ p = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ξ => Real.rpow_nonneg (norm_nonneg _) _) hgp_int).1 hIgz
      have hg0 : (g : ℝ → ℂ) =ᵐ[volume] 0 := by
        filter_upwards [hae] with ξ hξ
        have : ‖g ξ‖ = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hξ
        exact norm_eq_zero.1 this
      have hI0 : ∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hg0] with ξ hξ
        simp [hξ]
      rw [hI0, norm_zero]
      positivity
    · have hIf_pos : 0 < If := lt_of_le_of_ne hIf0 (Ne.symm hIfz)
      have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg0 (Ne.symm hIgz)
      set A := If ^ (1 / p)
      set B := Ig ^ (1 / p)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hIf_pos _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hIg_pos _
      let f' : SimpleFunc ℝ ℂ := f.map (fun a => ((A⁻¹ : ℝ) : ℂ) * a)
      let g' : SimpleFunc ℝ ℂ := g.map (fun b => ((B⁻¹ : ℝ) : ℂ) * b)
      have hf' : Integrable f' :=
        simpleFunc_map_integrable f hf (fun a => ((A⁻¹ : ℝ) : ℂ) * a) (by simp)
      have hg' : Integrable g' :=
        simpleFunc_map_integrable g hg (fun b => ((B⁻¹ : ℝ) : ℂ) * b) (by simp)
      have hAp : (A⁻¹) ^ p * If = 1 := by
        rw [Real.inv_rpow hA_pos.le, ← Real.rpow_mul hIf_pos.le, one_div_mul_cancel hp0.ne',
          Real.rpow_one, inv_mul_cancel₀ hIf_pos.ne']
      have hBp : (B⁻¹) ^ p * Ig = 1 := by
        rw [Real.inv_rpow hB_pos.le, ← Real.rpow_mul hIg_pos.le, one_div_mul_cancel hp0.ne',
          Real.rpow_one, inv_mul_cancel₀ hIg_pos.ne']
      have hf'_p : ∫ x : ℝ, ‖f' x‖ ^ p = 1 := by
        have : (fun x : ℝ => ‖f' x‖ ^ p) = fun x => (A⁻¹) ^ p * ‖f x‖ ^ p := by
          ext x
          simp only [f', SimpleFunc.coe_map, Function.comp_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)]
          rw [Real.mul_rpow (inv_nonneg.2 hA_pos.le) (norm_nonneg _)]
        rw [this, integral_const_mul, hAp]
      have hg'_p : ∫ ξ : ℝ, ‖g' ξ‖ ^ p = 1 := by
        have : (fun ξ : ℝ => ‖g' ξ‖ ^ p) = fun ξ => (B⁻¹) ^ p * ‖g ξ‖ ^ p := by
          ext ξ
          simp only [g', SimpleFunc.coe_map, Function.comp_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 hB_pos.le)]
          rw [Real.mul_rpow (inv_nonneg.2 hB_pos.le) (norm_nonneg _)]
        rw [this, integral_const_mul, hBp]
      have hunit := riesz_thorin_simple_unit hp1 hp2 f' g' hf' hg' hf'_p hg'_p
      have htoLp_scale : (simpleFunc_memLp_two f' hf').toLp f' =
          ((A⁻¹ : ℝ) : ℂ) • hf2.toLp f := by
        apply Lp.ext
        filter_upwards [(simpleFunc_memLp_two f' hf').coeFn_toLp,
          Lp.coeFn_smul ((A⁻¹ : ℝ) : ℂ) (hf2.toLp f), hf2.coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, hx3]
        simp [f', smul_eq_mul]
      have hF_scale : 𝓕 ((simpleFunc_memLp_two f' hf').toLp f') =
          ((A⁻¹ : ℝ) : ℂ) • 𝓕 (hf2.toLp f) := by
        rw [htoLp_scale]
        exact (Lp.fourierTransformₗᵢ ℝ ℂ).map_smul _ _
      have hint_scale : ∫ ξ : ℝ, ((𝓕 ((simpleFunc_memLp_two f' hf').toLp f') : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g' ξ =
          (((A⁻¹ * B⁻¹ : ℝ) : ℂ)) * ∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ := by
        rw [hF_scale, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul ((A⁻¹ : ℝ) : ℂ) (𝓕 (hf2.toLp f))] with ξ hξ
        simp only [hξ, Pi.smul_apply, smul_eq_mul, g', SimpleFunc.coe_map, Function.comp_apply,
          Complex.ofReal_mul]
        ring
      rw [hint_scale, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hA_pos.le) (inv_nonneg.2 hB_pos.le))] at hunit
      have hAB_pos : 0 < A * B := mul_pos hA_pos hB_pos
      calc
        ‖∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖
            = (A * B) * ((A⁻¹ * B⁻¹) * ‖∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖) := by
              field_simp [hA_pos.ne', hB_pos.ne']
        _ ≤ (A * B) * 1 := mul_le_mul_of_nonneg_left hunit hAB_pos.le
        _ = A * B := mul_one _

/-- Simple-function approximation of a measurable complex function with `‖s_n x‖ ≤ ‖f x‖`
everywhere and `s_n x → f x` pointwise. -/
private noncomputable def approxComplex (f : ℝ → ℂ) (n : ℕ) : SimpleFunc ℝ ℂ :=
  let rp := (SimpleFunc.eapprox (fun x => ENNReal.ofReal (max (f x).re 0)) n).map
    (fun r => (r.toReal : ℂ))
  let rn := (SimpleFunc.eapprox (fun x => ENNReal.ofReal (max (-(f x).re) 0)) n).map
    (fun r => (r.toReal : ℂ))
  let ip := (SimpleFunc.eapprox (fun x => ENNReal.ofReal (max (f x).im 0)) n).map
    (fun r => (r.toReal : ℂ))
  let in_ := (SimpleFunc.eapprox (fun x => ENNReal.ofReal (max (-(f x).im) 0)) n).map
    (fun r => (r.toReal : ℂ))
  (rp - rn) + Complex.I • (ip - in_)

private lemma eapprox_ofReal_max_le (r : ℝ) (n : ℕ) :
    ∀ x : ℝ, ∀ g : ℝ → ℝ, Measurable g → g x = r →
      (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x).toReal ≤ max r 0 := by
  intro x g hg_meas hg
  have hm : Measurable (fun y => ENNReal.ofReal (max (g y) 0)) :=
    ENNReal.measurable_ofReal.comp (hg_meas.max measurable_const)
  have hle : SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x ≤
      ENNReal.ofReal (max (g x) 0) :=
    (le_iSup (fun m => (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) m :
      SimpleFunc ℝ ℝ≥0∞) x) n).trans_eq (SimpleFunc.iSup_eapprox_apply hm x)
  rw [← hg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by
    rw [ENNReal.toReal_ofReal (le_max_right _ _)])

private lemma eapprox_ofReal_max_eq_zero {r : ℝ} (hr : r ≤ 0) (n : ℕ) (x : ℝ) (g : ℝ → ℝ)
    (hg_meas : Measurable g) (hg : g x = r) :
    (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x).toReal = 0 := by
  have hle := eapprox_ofReal_max_le r n x g hg_meas hg
  rw [max_eq_right hr] at hle
  exact le_antisymm hle ENNReal.toReal_nonneg

private lemma norm_approxComplex_le {f : ℝ → ℂ} (hf : Measurable f) (n : ℕ) (x : ℝ) :
    ‖approxComplex f n x‖ ≤ ‖f x‖ := by
  have hre_m : Measurable (fun y => (f y).re) := Complex.continuous_re.measurable.comp hf
  have him_m : Measurable (fun y => (f y).im) := Complex.continuous_im.measurable.comp hf
  set a := (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (f y).re 0)) n x).toReal
  set b := (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (-(f y).re) 0)) n x).toReal
  set c := (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (f y).im 0)) n x).toReal
  set d := (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (-(f y).im) 0)) n x).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hre_abs : |a - b| ≤ |(f x).re| := by
    by_cases h : 0 ≤ (f x).re
    · have hb : b = 0 :=
        eapprox_ofReal_max_eq_zero (by linarith) n x (fun y => -(f y).re) hre_m.neg rfl
      have ha : a ≤ max (f x).re 0 :=
        eapprox_ofReal_max_le (f x).re n x (fun y => (f y).re) hre_m rfl
      rw [max_eq_left h] at ha
      rw [hb, sub_zero, abs_of_nonneg ha0, abs_of_nonneg h]
      exact ha
    · push Not at h
      have ha : a = 0 := eapprox_ofReal_max_eq_zero h.le n x (fun y => (f y).re) hre_m rfl
      have hb : b ≤ max (-(f x).re) 0 :=
        eapprox_ofReal_max_le (-(f x).re) n x (fun y => -(f y).re) hre_m.neg rfl
      rw [max_eq_left (by linarith)] at hb
      rw [ha, zero_sub, abs_neg, abs_of_nonneg hb0, abs_of_neg h]
      exact hb
  have him_abs : |c - d| ≤ |(f x).im| := by
    by_cases h : 0 ≤ (f x).im
    · have hd : d = 0 :=
        eapprox_ofReal_max_eq_zero (by linarith) n x (fun y => -(f y).im) him_m.neg rfl
      have hc : c ≤ max (f x).im 0 :=
        eapprox_ofReal_max_le (f x).im n x (fun y => (f y).im) him_m rfl
      rw [max_eq_left h] at hc
      rw [hd, sub_zero, abs_of_nonneg hc0, abs_of_nonneg h]
      exact hc
    · push Not at h
      have hc : c = 0 := eapprox_ofReal_max_eq_zero h.le n x (fun y => (f y).im) him_m rfl
      have hd : d ≤ max (-(f x).im) 0 :=
        eapprox_ofReal_max_le (-(f x).im) n x (fun y => -(f y).im) him_m.neg rfl
      rw [max_eq_left (by linarith)] at hd
      rw [hc, zero_sub, abs_neg, abs_of_nonneg hd0, abs_of_neg h]
      exact hd
  have hval : approxComplex f n x = ((a - b : ℝ) : ℂ) + Complex.I * ((c - d : ℝ) : ℂ) := by
    simp [approxComplex, a, b, c, d, smul_eq_mul]
  rw [hval]
  have hsq : ‖((a - b : ℝ) : ℂ) + Complex.I * ((c - d : ℝ) : ℂ)‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    have h1 : (a - b) ^ 2 ≤ (f x).re ^ 2 := by
      rw [← sq_abs (a - b), ← sq_abs (f x).re]
      nlinarith [abs_nonneg (a - b), abs_nonneg (f x).re]
    have h2 : (c - d) ^ 2 ≤ (f x).im ^ 2 := by
      rw [← sq_abs (c - d), ← sq_abs (f x).im]
      nlinarith [abs_nonneg (c - d), abs_nonneg (f x).im]
    nlinarith
  nlinarith [norm_nonneg (((a - b : ℝ) : ℂ) + Complex.I * ((c - d : ℝ) : ℂ)), norm_nonneg (f x)]

private lemma tendsto_approxComplex {f : ℝ → ℂ} (hf : Measurable f) (x : ℝ) :
    Tendsto (fun n => approxComplex f n x) atTop (𝓝 (f x)) := by
  have haux : ∀ (g : ℝ → ℝ), Measurable g →
      Tendsto (fun n => (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x).toReal)
        atTop (𝓝 (max (g x) 0)) := by
    intro g hg
    have hm : Measurable (fun y => ENNReal.ofReal (max (g y) 0)) :=
      ENNReal.measurable_ofReal.comp (hg.max measurable_const)
    have ht := SimpleFunc.tendsto_eapprox hm x
    have hto : Tendsto
        (fun n => (SimpleFunc.eapprox (fun y => ENNReal.ofReal (max (g y) 0)) n x).toReal)
        atTop (𝓝 (ENNReal.ofReal (max (g x) 0)).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
    rwa [ENNReal.toReal_ofReal (le_max_right (g x) 0)] at hto
  have hrp := (Complex.continuous_ofReal.tendsto _).comp (haux (fun y => (f y).re) (Complex.continuous_re.measurable.comp hf))
  have hrn := (Complex.continuous_ofReal.tendsto _).comp (haux (fun y => -(f y).re) ((Complex.continuous_re.measurable.comp hf).neg))
  have hip := (Complex.continuous_ofReal.tendsto _).comp (haux (fun y => (f y).im) (Complex.continuous_im.measurable.comp hf))
  have hin := (Complex.continuous_ofReal.tendsto _).comp (haux (fun y => -(f y).im) ((Complex.continuous_im.measurable.comp hf).neg))
  have hcomb := (hrp.sub hrn).add ((hip.sub hin).const_smul Complex.I)
  have hlim : (((max (f x).re 0 : ℝ) : ℂ) - ((max (-(f x).re) 0 : ℝ) : ℂ)) +
      Complex.I • (((max (f x).im 0 : ℝ) : ℂ) - ((max (-(f x).im) 0 : ℝ) : ℂ)) = f x := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, smul_eq_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im, sub_self, mul_zero,
        zero_mul, add_zero]
      rcases le_total 0 (f x).re with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_self, smul_eq_mul,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.ofReal_re, one_mul,
        zero_mul, zero_add]
      rcases le_total 0 (f x).im with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  simpa only [approxComplex, SimpleFunc.coe_add, SimpleFunc.coe_sub, SimpleFunc.coe_smul,
    SimpleFunc.coe_map, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, hlim]
    using hcomb

/-- Bilinear Riesz-Thorin bound for all `f, g ∈ L¹ ∩ L²` and `1 < p < 2`. -/
private lemma riesz_thorin_L1_L2 {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f g : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ‖∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ‖ ≤
      (∫ x : ℝ, ‖f x‖ ^ p) ^ (1 / p) * (∫ ξ : ℝ, ‖g ξ‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  -- Replace f, g by strictly measurable versions agreeing a.e.
  let f₀ := hf1.aestronglyMeasurable.mk f
  let g₀ := hg1.aestronglyMeasurable.mk g
  have hf₀_meas : Measurable f₀ := hf1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_meas : Measurable g₀ := hg1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[volume] f₀ := hf1.aestronglyMeasurable.ae_eq_mk
  have hg₀_ae : g =ᵐ[volume] g₀ := hg1.aestronglyMeasurable.ae_eq_mk
  have hf₀1 : Integrable f₀ := hf1.congr hf₀_ae
  have hf₀2 : MemLp f₀ 2 := hf2.ae_eq hf₀_ae
  have hg₀1 : Integrable g₀ := hg1.congr hg₀_ae
  have hg₀2 : MemLp g₀ 2 := hg2.ae_eq hg₀_ae
  have hfp_int : Integrable (fun x => ‖f₀ x‖ ^ p) :=
    integrable_norm_rpow_of_L1_L2 hp1.le hp2.le hf₀1 hf₀2
  have hgp_int : Integrable (fun ξ => ‖g₀ ξ‖ ^ p) :=
    integrable_norm_rpow_of_L1_L2 hp1.le hp2.le hg₀1 hg₀2
  let fn : ℕ → SimpleFunc ℝ ℂ := fun n => approxComplex f₀ n
  let gn : ℕ → SimpleFunc ℝ ℂ := fun n => approxComplex g₀ n
  have hfn1 : ∀ n, Integrable (fn n) := fun n =>
    hf₀1.mono (fn n).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_approxComplex_le hf₀_meas n))
  have hgn1 : ∀ n, Integrable (gn n) := fun n =>
    hg₀1.mono (gn n).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_approxComplex_le hg₀_meas n))
  have hfn2 : ∀ n, MemLp (fn n) 2 := fun n => simpleFunc_memLp_two (fn n) (hfn1 n)
  have hgn2 : ∀ n, MemLp (gn n) 2 := fun n => simpleFunc_memLp_two (gn n) (hgn1 n)
  -- Convergence of L^p integrals
  have hfp_lim : Tendsto (fun n => ∫ x : ℝ, ‖fn n x‖ ^ p) atTop (𝓝 (∫ x : ℝ, ‖f₀ x‖ ^ p)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f₀ x‖ ^ p)
      (fun n => ((fn n).measurable.norm.pow_const p).aestronglyMeasurable) hfp_int
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_approxComplex_le hf₀_meas n x) hp0.le
    · exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp
        ((tendsto_approxComplex hf₀_meas x).norm)
  have hgp_lim : Tendsto (fun n => ∫ ξ : ℝ, ‖gn n ξ‖ ^ p) atTop (𝓝 (∫ ξ : ℝ, ‖g₀ ξ‖ ^ p)) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖g₀ ξ‖ ^ p)
      (fun n => ((gn n).measurable.norm.pow_const p).aestronglyMeasurable) hgp_int
      (fun n => Filter.Eventually.of_forall fun ξ => ?_)
      (Filter.Eventually.of_forall fun ξ => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_approxComplex_le hg₀_meas n ξ) hp0.le
    · exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp
        ((tendsto_approxComplex hg₀_meas ξ).norm)
  -- Convergence in L²
  have hfL2_lim : Tendsto (fun n => ‖(hfn2 n).toLp (fn n) - hf₀2.toLp f₀‖) atTop (𝓝 0) := by
    have hsq_int : Integrable (fun x : ℝ => 4 * ‖f₀ x‖ ^ 2) :=
      ((memLp_two_iff_integrable_sq_norm hf₀2.aestronglyMeasurable).1 hf₀2).const_mul 4
    have hsq_lim : Tendsto (fun n => ∫ x : ℝ, ‖fn n x - f₀ x‖ ^ 2) atTop (𝓝 0) := by
      rw [← integral_zero ℝ ℝ]
      refine tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f₀ x‖ ^ 2)
        (fun n => (((fn n).measurable.sub hf₀_meas).norm.pow_const 2).aestronglyMeasurable)
        hsq_int (fun n => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖fn n x - f₀ x‖ ≤ 2 * ‖f₀ x‖ := by
          calc
            ‖fn n x - f₀ x‖ ≤ ‖fn n x‖ + ‖f₀ x‖ := norm_sub_le _ _
            _ ≤ ‖f₀ x‖ + ‖f₀ x‖ := add_le_add (norm_approxComplex_le hf₀_meas n x) le_rfl
            _ = 2 * ‖f₀ x‖ := (two_mul _).symm
        nlinarith [norm_nonneg (fn n x - f₀ x), norm_nonneg (f₀ x)]
      · have h1 := ((tendsto_approxComplex hf₀_meas x).sub (tendsto_const_nhds (x := f₀ x))).norm.pow 2
        simpa using h1
    have hsq_eq : ∀ n, ‖(hfn2 n).toLp (fn n) - hf₀2.toLp f₀‖ ^ 2 = ∫ x : ℝ, ‖fn n x - f₀ x‖ ^ 2 := by
      intro n
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hfn2 n).toLp (fn n)) (hf₀2.toLp f₀),
        (hfn2 n).coeFn_toLp, hf₀2.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    have hsqrt : Tendsto (fun n => Real.sqrt (‖(hfn2 n).toLp (fn n) - hf₀2.toLp f₀‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (hsq_lim.congr fun n => (hsq_eq n).symm)
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  have hgL2_lim : Tendsto (fun n => ‖(hgn2 n).toLp (gn n) - hg₀2.toLp g₀‖) atTop (𝓝 0) := by
    have hsq_int : Integrable (fun ξ : ℝ => 4 * ‖g₀ ξ‖ ^ 2) :=
      ((memLp_two_iff_integrable_sq_norm hg₀2.aestronglyMeasurable).1 hg₀2).const_mul 4
    have hsq_lim : Tendsto (fun n => ∫ ξ : ℝ, ‖gn n ξ - g₀ ξ‖ ^ 2) atTop (𝓝 0) := by
      rw [← integral_zero ℝ ℝ]
      refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖g₀ ξ‖ ^ 2)
        (fun n => (((gn n).measurable.sub hg₀_meas).norm.pow_const 2).aestronglyMeasurable)
        hsq_int (fun n => Filter.Eventually.of_forall fun ξ => ?_)
        (Filter.Eventually.of_forall fun ξ => ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖gn n ξ - g₀ ξ‖ ≤ 2 * ‖g₀ ξ‖ := by
          calc
            ‖gn n ξ - g₀ ξ‖ ≤ ‖gn n ξ‖ + ‖g₀ ξ‖ := norm_sub_le _ _
            _ ≤ ‖g₀ ξ‖ + ‖g₀ ξ‖ := add_le_add (norm_approxComplex_le hg₀_meas n ξ) le_rfl
            _ = 2 * ‖g₀ ξ‖ := (two_mul _).symm
        nlinarith [norm_nonneg (gn n ξ - g₀ ξ), norm_nonneg (g₀ ξ)]
      · have h1 := ((tendsto_approxComplex hg₀_meas ξ).sub (tendsto_const_nhds (x := g₀ ξ))).norm.pow 2
        simpa using h1
    have hsq_eq : ∀ n, ‖(hgn2 n).toLp (gn n) - hg₀2.toLp g₀‖ ^ 2 = ∫ ξ : ℝ, ‖gn n ξ - g₀ ξ‖ ^ 2 := by
      intro n
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hgn2 n).toLp (gn n)) (hg₀2.toLp g₀),
        (hgn2 n).coeFn_toLp, hg₀2.coeFn_toLp] with ξ hξ1 hξ2 hξ3
      rw [hξ1, Pi.sub_apply, hξ2, hξ3]
    have hsqrt : Tendsto (fun n => Real.sqrt (‖(hgn2 n).toLp (gn n) - hg₀2.toLp g₀‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (hsq_lim.congr fun n => (hsq_eq n).symm)
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  -- Convergence of bilinear integrals
  have hgn_norm_le : ∀ n, ‖(hgn2 n).toLp (gn n)‖ ≤ ‖hg₀2.toLp g₀‖ := by
    intro n
    have hsq : ‖(hgn2 n).toLp (gn n)‖ ^ 2 ≤ ‖hg₀2.toLp g₀‖ ^ 2 := by
      rw [toLp_norm_sq_eq_integral, toLp_norm_sq_eq_integral]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm hg₀2.aestronglyMeasurable).1 hg₀2)
        (Filter.Eventually.of_forall fun ξ => ?_)
      nlinarith [norm_approxComplex_le hg₀_meas n ξ, norm_nonneg (gn n ξ)]
    nlinarith [norm_nonneg ((hgn2 n).toLp (gn n)), norm_nonneg (hg₀2.toLp g₀)]
  have hbilin_lim : Tendsto
      (fun n => ‖∫ ξ : ℝ, ((𝓕 ((hfn2 n).toLp (fn n)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gn n ξ‖)
      atTop (𝓝 ‖∫ ξ : ℝ, ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g₀ ξ‖) := by
    refine Tendsto.norm ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n => ‖(hfn2 n).toLp (fn n) - hf₀2.toLp f₀‖ * ‖hg₀2.toLp g₀‖ +
        ‖hf₀2.toLp f₀‖ * ‖(hgn2 n).toLp (gn n) - hg₀2.toLp g₀‖)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have hsub_eq : (∫ ξ : ℝ, ((𝓕 ((hfn2 n).toLp (fn n)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gn n ξ) -
          (∫ ξ : ℝ, ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g₀ ξ) =
          (∫ ξ : ℝ, ((𝓕 (((hfn2 n).sub hf₀2).toLp (fun x => fn n x - f₀ x)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gn n ξ) +
          (∫ ξ : ℝ, ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * (gn n ξ - g₀ ξ)) := by
        have hF_sub : 𝓕 (((hfn2 n).sub hf₀2).toLp (fun x => fn n x - f₀ x)) =
            𝓕 ((hfn2 n).toLp (fn n)) - 𝓕 (hf₀2.toLp f₀) := by
          have h1 : ((hfn2 n).sub hf₀2).toLp (⇑(fn n) - f₀) =
              (hfn2 n).toLp (fn n) - hf₀2.toLp f₀ := by
            apply Lp.ext
            filter_upwards [((hfn2 n).sub hf₀2).coeFn_toLp,
              Lp.coeFn_sub ((hfn2 n).toLp (fn n)) (hf₀2.toLp f₀),
              (hfn2 n).coeFn_toLp, hf₀2.coeFn_toLp] with x hx1 hx2 hx3 hx4
            rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, hx3, hx4]
          have h1' : ((hfn2 n).sub hf₀2).toLp (fun x => fn n x - f₀ x) =
              (hfn2 n).toLp (fn n) - hf₀2.toLp f₀ := h1
          rw [h1']
          exact (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _
        have hi1 : Integrable (fun ξ : ℝ => ((𝓕 ((hfn2 n).toLp (fn n)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gn n ξ) :=
          (Lp.memLp _).integrable_mul (hgn2 n)
        have hi2 : Integrable (fun ξ : ℝ => ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g₀ ξ) :=
          (Lp.memLp _).integrable_mul hg₀2
        have hi3 : Integrable (fun ξ : ℝ =>
            ((𝓕 (((hfn2 n).sub hf₀2).toLp (fun x => fn n x - f₀ x)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gn n ξ) :=
          (Lp.memLp _).integrable_mul (hgn2 n)
        have hi4 : Integrable (fun ξ : ℝ =>
            ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * (gn n ξ - g₀ ξ)) :=
          (Lp.memLp _).integrable_mul ((hgn2 n).sub hg₀2)
        rw [← integral_sub hi1 hi2, ← integral_add hi3 hi4]
        refine integral_congr_ae ?_
        filter_upwards [show ((𝓕 (((hfn2 n).sub hf₀2).toLp (fun x => fn n x - f₀ x)) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            fun ξ => ((𝓕 ((hfn2 n).toLp (fn n)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ - ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ by
          rw [hF_sub]; exact Lp.coeFn_sub _ _] with ξ hξ
        rw [hξ]; ring
      rw [hsub_eq]
      have hb1 := norm_integral_fourier_mul_le_L2 ((hfn2 n).sub hf₀2) (hgn2 n)
      have hb2 := norm_integral_fourier_mul_le_L2 hf₀2 ((hgn2 n).sub hg₀2)
      have h1eq : ‖((hfn2 n).sub hf₀2).toLp (fun x => fn n x - f₀ x)‖ =
          ‖(hfn2 n).toLp (fn n) - hf₀2.toLp f₀‖ := by
        refine congrArg norm ?_
        apply Lp.ext
        filter_upwards [((hfn2 n).sub hf₀2).coeFn_toLp,
          Lp.coeFn_sub ((hfn2 n).toLp (fn n)) (hf₀2.toLp f₀),
          (hfn2 n).coeFn_toLp, hf₀2.coeFn_toLp] with x hx1 hx2 hx3 hx4
        exact hx1.trans (by rw [hx2, Pi.sub_apply, Pi.sub_apply, hx3, hx4])
      have h2eq : ‖((hgn2 n).sub hg₀2).toLp (fun ξ => gn n ξ - g₀ ξ)‖ =
          ‖(hgn2 n).toLp (gn n) - hg₀2.toLp g₀‖ := by
        refine congrArg norm ?_
        apply Lp.ext
        filter_upwards [((hgn2 n).sub hg₀2).coeFn_toLp,
          Lp.coeFn_sub ((hgn2 n).toLp (gn n)) (hg₀2.toLp g₀),
          (hgn2 n).coeFn_toLp, hg₀2.coeFn_toLp] with ξ hξ1 hξ2 hξ3 hξ4
        exact hξ1.trans (by rw [hξ2, Pi.sub_apply, Pi.sub_apply, hξ3, hξ4])
      calc
        ‖(∫ ξ : ℝ, ((𝓕 (((hfn2 n).sub hf₀2).toLp (fun x => fn n x - f₀ x)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gn n ξ) +
            (∫ ξ : ℝ, ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * (gn n ξ - g₀ ξ))‖
            ≤ ‖∫ ξ : ℝ, ((𝓕 (((hfn2 n).sub hf₀2).toLp (fun x => fn n x - f₀ x)) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gn n ξ‖ +
              ‖∫ ξ : ℝ, ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * (gn n ξ - g₀ ξ)‖ := norm_add_le _ _
        _ ≤ ‖(hfn2 n).toLp (fn n) - hf₀2.toLp f₀‖ * ‖hg₀2.toLp g₀‖ +
            ‖hf₀2.toLp f₀‖ * ‖(hgn2 n).toLp (gn n) - hg₀2.toLp g₀‖ := by
              refine add_le_add ?_ ?_
              · rw [← h1eq]
                exact hb1.trans (mul_le_mul_of_nonneg_left (hgn_norm_le n) (norm_nonneg _))
              · rw [← h2eq]; exact hb2
    · have h0 : Tendsto (fun n =>
          ‖(hfn2 n).toLp (fn n) - hf₀2.toLp f₀‖ * ‖hg₀2.toLp g₀‖ +
          ‖hf₀2.toLp f₀‖ * ‖(hgn2 n).toLp (gn n) - hg₀2.toLp g₀‖)
          atTop (𝓝 (0 * ‖hg₀2.toLp g₀‖ + ‖hf₀2.toLp f₀‖ * 0)) :=
        (hfL2_lim.mul_const _).add (hgL2_lim.const_mul _)
      simpa using h0
  have hrhs_lim : Tendsto
      (fun n => (∫ x : ℝ, ‖fn n x‖ ^ p) ^ (1 / p) * (∫ ξ : ℝ, ‖gn n ξ‖ ^ p) ^ (1 / p))
      atTop (𝓝 ((∫ x : ℝ, ‖f₀ x‖ ^ p) ^ (1 / p) * (∫ ξ : ℝ, ‖g₀ ξ‖ ^ p) ^ (1 / p))) :=
    (((Real.continuous_rpow_const (one_div_nonneg.2 hp0.le)).tendsto _).comp hfp_lim).mul
      (((Real.continuous_rpow_const (one_div_nonneg.2 hp0.le)).tendsto _).comp hgp_lim)
  have hmain := le_of_tendsto_of_tendsto hbilin_lim hrhs_lim
    (Filter.Eventually.of_forall fun n => riesz_thorin_simple hp1 hp2 (fn n) (gn n) (hfn1 n) (hgn1 n))
  -- Identify f₀, g₀ with f, g
  have hL_eq : ∫ ξ : ℝ, ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g ξ =
      ∫ ξ : ℝ, ((𝓕 (hf₀2.toLp f₀) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * g₀ ξ := by
    have hto : hf2.toLp f = hf₀2.toLp f₀ := by
      apply Lp.ext
      exact hf2.coeFn_toLp.trans (hf₀_ae.trans hf₀2.coeFn_toLp.symm)
    rw [hto]
    refine integral_congr_ae ?_
    filter_upwards [hg₀_ae] with ξ hξ
    rw [hξ]
  have hR1 : ∫ x : ℝ, ‖f x‖ ^ p = ∫ x : ℝ, ‖f₀ x‖ ^ p := by
    refine integral_congr_ae ?_
    filter_upwards [hf₀_ae] with x hx
    rw [hx]
  have hR2 : ∫ ξ : ℝ, ‖g ξ‖ ^ p = ∫ ξ : ℝ, ‖g₀ ξ‖ ^ p := by
    refine integral_congr_ae ?_
    filter_upwards [hg₀_ae] with ξ hξ
    rw [hξ]
  rw [hL_eq, hR1, hR2]
  exact hmain

/-- Elementary exponential bound: `exp x ≤ 1 + x + (3/2) * x ^ 2` for `0 ≤ x ≤ 1`. -/
private lemma exp_le_one_add_add_three_halves_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + (3 / 2) * x ^ 2 := by
  have hb := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
  simp only [Nat.factorial, Nat.cast_one, pow_one, div_one, pow_zero, Nat.cast_ofNat,
    abs_of_nonneg hx0] at hb
  have hle := (abs_sub_le_iff.1 hb).1
  norm_num at hle
  nlinarith [sq_nonneg x]

/-- Key asymptotic upper bound for the truncated `L^{2 - ε}` norm of a unit `L²` function. -/
private lemma truncated_rpow_bound {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu_norm : ‖u‖ = 1)
    (hu_ent : Integrable (fun t : ℝ => ‖u t‖ ^ 2 * Real.log (‖u t‖ ^ 2)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
    let R : ℕ → ℝ := fun n => Real.exp (δ / ε n)
    let ρ : ℝ → ℝ := fun t => ‖u t‖ ^ 2
    let A : ℕ → ℝ := fun n =>
      (∫ t in {t : ℝ | 1 ≤ ρ t}, (ρ t ^ (1 - ε n / 2) - ρ t) / ε n) +
      (-(1 / 2) * ∫ t in {t : ℝ | ρ t < 1}, ρ t * Real.log (ρ t)) +
      (3 * δ / 8) * ∫ t in {t : ℝ | ρ t < 1}, |ρ t * Real.log (ρ t)|
    (∀ n : ℕ,
      ∫ t : ℝ, ‖Set.indicator {t : ℝ | (R n)⁻¹ ≤ ρ t} (fun t => u t) t‖ ^ (2 - ε n) ≤
        1 + ε n * A n) ∧
    Tendsto A atTop
      (𝓝 (-(1 / 2) * (∫ t : ℝ, ρ t * Real.log (ρ t)) +
        (3 * δ / 8) * ∫ t in {t : ℝ | ρ t < 1}, |ρ t * Real.log (ρ t)|)) := by
  intro ε R ρ A
  have hρ_meas : Measurable ρ := (Lp.stronglyMeasurable u).measurable.norm.pow_const 2
  have hρ_int : Integrable ρ := by
    have := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).1 (Lp.memLp u)
    exact this
  have hρ_one : ∫ t : ℝ, ρ t = 1 := by
    have h := lp_norm_sq_eq_integral u
    rw [hu_norm, one_pow] at h
    exact h.symm
  have hs1 : MeasurableSet {t : ℝ | 1 ≤ ρ t} := measurableSet_le measurable_const hρ_meas
  have hs2 : MeasurableSet {t : ℝ | ρ t < 1} := measurableSet_lt hρ_meas measurable_const
  constructor
  · intro n
    have hε_pos : 0 < ε n := by dsimp [ε]; positivity
    have hε_le : ε n ≤ 1 / 4 := by
      dsimp [ε]
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hp1 : 1 ≤ 2 - ε n := by linarith
    have hp2 : 2 - ε n ≤ 2 := by linarith
    have hR_pos : 0 < R n := Real.exp_pos _
    have hR_gt1 : 1 < R n := by
      dsimp [R]
      exact Real.one_lt_exp_iff.2 (div_pos hδ0 hε_pos)
    have hsR : MeasurableSet {t : ℝ | (R n)⁻¹ ≤ ρ t} := measurableSet_le measurable_const hρ_meas
    have hind_eq : (fun t : ℝ =>
        ‖Set.indicator {t : ℝ | (R n)⁻¹ ≤ ρ t} (fun t => u t) t‖ ^ (2 - ε n)) =
        Set.indicator {t : ℝ | (R n)⁻¹ ≤ ρ t} (fun t => ρ t ^ (1 - ε n / 2)) := by
      ext t
      by_cases ht : (R n)⁻¹ ≤ ρ t
      · simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | (R n)⁻¹ ≤ ρ t} from ht), ρ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      · simp only [Set.indicator_of_notMem (show t ∉ {t : ℝ | (R n)⁻¹ ≤ ρ t} from ht), norm_zero]
        exact Real.zero_rpow (by linarith)
    rw [hind_eq, integral_indicator hsR]
    -- Split {t | R⁻¹ ≤ ρ t} into {t | 1 ≤ ρ t} and {t | R⁻¹ ≤ ρ t ∧ ρ t < 1}
    have hS_eq : {t : ℝ | (R n)⁻¹ ≤ ρ t} =
        {t : ℝ | 1 ≤ ρ t} ∪ {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        by_cases h1 : 1 ≤ ρ t
        · exact Or.inl h1
        · exact Or.inr ⟨h, lt_of_not_ge h1⟩
      · rintro (h1 | ⟨h, _⟩)
        · exact (inv_le_one_of_one_le₀ hR_gt1.le).trans h1
        · exact h
    have hdisj : Disjoint {t : ℝ | 1 ≤ ρ t} {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1} := by
      rw [Set.disjoint_left]
      intro t h1 ⟨_, h2⟩
      have h1' : 1 ≤ ρ t := h1
      linarith
    have hs12 : MeasurableSet {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1} := hsR.inter hs2
    have hpow_int1 : IntegrableOn (fun t => ρ t ^ (1 - ε n / 2)) {t : ℝ | 1 ≤ ρ t} := by
      refine (hρ_int.integrableOn).mono'
        (hρ_meas.pow_const _).aestronglyMeasurable
        ((ae_restrict_iff' hs1).2 (Filter.Eventually.of_forall fun t ht => ?_))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      calc
        ρ t ^ (1 - ε n / 2) ≤ ρ t ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht (by linarith)
        _ = ρ t := Real.rpow_one _
    have hpow_int2 : IntegrableOn (fun t => ρ t ^ (1 - ε n / 2))
        {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1} := by
      refine ((hρ_int.const_mul (R n)).integrableOn).mono'
        (hρ_meas.pow_const _).aestronglyMeasurable
        ((ae_restrict_iff' hs12).2 (Filter.Eventually.of_forall fun t ⟨ht1, ht2⟩ => ?_))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      have hρpos : 0 < ρ t := lt_of_lt_of_le (inv_pos.2 hR_pos) ht1
      calc
        ρ t ^ (1 - ε n / 2) ≤ 1 := Real.rpow_le_one hρpos.le ht2.le (by linarith)
        _ = R n * (R n)⁻¹ := (mul_inv_cancel₀ hR_pos.ne').symm
        _ ≤ R n * ρ t := mul_le_mul_of_nonneg_left ht1 hR_pos.le
    have hρ_le_one : (∫ t in {t : ℝ | 1 ≤ ρ t}, ρ t) +
        (∫ t in {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1}, ρ t) ≤ 1 := by
      rw [← setIntegral_union hdisj hs12 hρ_int.integrableOn hρ_int.integrableOn, ← hS_eq, ← hρ_one]
      exact setIntegral_le_integral hρ_int (Filter.Eventually.of_forall fun t => sq_nonneg _)
    -- Bound on {R⁻¹ ≤ ρ < 1}
    have hbd2 : ∫ t in {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1}, (ρ t ^ (1 - ε n / 2) - ρ t) ≤
        ε n * (-(1 / 2) * (∫ t in {t : ℝ | ρ t < 1}, ρ t * Real.log (ρ t)) +
          (3 * δ / 8) * ∫ t in {t : ℝ | ρ t < 1}, |ρ t * Real.log (ρ t)|) := by
      have hpt : ∀ t ∈ {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1},
          ρ t ^ (1 - ε n / 2) - ρ t ≤
            ε n * (-(1 / 2) * (ρ t * Real.log (ρ t)) +
              (3 * δ / 8) * |ρ t * Real.log (ρ t)|) := by
        intro t ⟨ht1, ht2⟩
        have hρpos : 0 < ρ t := lt_of_lt_of_le (inv_pos.2 hR_pos) ht1
        have hlog_neg : Real.log (ρ t) < 0 := Real.log_neg hρpos ht2
        have hlog_ge : -(δ / ε n) ≤ Real.log (ρ t) := by
          have := Real.log_le_log (inv_pos.2 hR_pos) ht1
          rwa [Real.log_inv, Real.log_exp] at this
        set x := -(ε n / 2) * Real.log (ρ t)
        have hx0 : 0 ≤ x := by dsimp [x]; nlinarith
        have hx_le : x ≤ δ / 2 := by
          dsimp [x]
          have h1 : -Real.log (ρ t) ≤ δ / ε n := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε n / 2)
          have h3 : ε n / 2 * (δ / ε n) = δ / 2 := by field_simp [hε_pos.ne']
          linarith
        have hx1 : x ≤ 1 := by linarith
        have hexp := exp_le_one_add_add_three_halves_sq hx0 hx1
        have hpow_eq : ρ t ^ (1 - ε n / 2) = ρ t * Real.exp x := by
          rw [Real.rpow_def_of_pos hρpos]
          conv_rhs => rw [← Real.exp_log hρpos, ← Real.exp_add]
          congr 1; dsimp [x]; ring
        have hmul := mul_le_mul_of_nonneg_left hexp hρpos.le
        rw [← hpow_eq] at hmul
        have hsq_le : (3 / 2) * x ^ 2 ≤ (3 * δ / 4) * x := by nlinarith
        have habs : |ρ t * Real.log (ρ t)| = -(ρ t * Real.log (ρ t)) :=
          abs_of_neg (mul_neg_of_pos_of_neg hρpos hlog_neg)
        rw [habs]
        have hkey : ρ t * (1 + x + (3 / 2) * x ^ 2) - ρ t ≤
            ρ t * (x + (3 * δ / 4) * x) := by nlinarith
        have hsimp : ρ t * (x + (3 * δ / 4) * x) =
            ε n * (-(1 / 2) * (ρ t * Real.log (ρ t)) +
              (3 * δ / 8) * -(ρ t * Real.log (ρ t))) := by
          dsimp [x]; ring
        linarith
      have hnonneg : ∀ t ∈ {t : ℝ | ρ t < 1},
          0 ≤ -(1 / 2) * (ρ t * Real.log (ρ t)) + (3 * δ / 8) * |ρ t * Real.log (ρ t)| := by
        intro t ht
        have hρ0 : 0 ≤ ρ t := sq_nonneg _
        have hprod : ρ t * Real.log (ρ t) ≤ 0 := by
          by_cases hz : ρ t = 0
          · simp [hz]
          · exact (mul_neg_of_pos_of_neg (lt_of_le_of_ne hρ0 (Ne.symm hz))
              (Real.log_neg (lt_of_le_of_ne hρ0 (Ne.symm hz)) ht)).le
        have := abs_nonneg (ρ t * Real.log (ρ t))
        nlinarith
      have hint_rhs : IntegrableOn (fun t =>
          -(1 / 2) * (ρ t * Real.log (ρ t)) + (3 * δ / 8) * |ρ t * Real.log (ρ t)|)
          {t : ℝ | ρ t < 1} :=
        (hu_ent.const_mul (-(1 / 2))).add (hu_ent.norm.const_mul (3 * δ / 8)) |>.integrableOn
      have hsub_set : {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1} ⊆ {t : ℝ | ρ t < 1} := fun _ h => h.2
      calc
        ∫ t in {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1}, (ρ t ^ (1 - ε n / 2) - ρ t)
            ≤ ∫ t in {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1},
                ε n * (-(1 / 2) * (ρ t * Real.log (ρ t)) +
                  (3 * δ / 8) * |ρ t * Real.log (ρ t)|) := by
              refine setIntegral_mono_on (hpow_int2.sub hρ_int.integrableOn)
                ((hint_rhs.mono_set hsub_set).const_mul (ε n)) hs12 hpt
        _ = ε n * ∫ t in {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1},
              (-(1 / 2) * (ρ t * Real.log (ρ t)) +
                (3 * δ / 8) * |ρ t * Real.log (ρ t)|) := integral_const_mul _ _
        _ ≤ ε n * ∫ t in {t : ℝ | ρ t < 1},
              (-(1 / 2) * (ρ t * Real.log (ρ t)) +
                (3 * δ / 8) * |ρ t * Real.log (ρ t)|) := by
              refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
              exact setIntegral_mono_set hint_rhs
                ((ae_restrict_iff' hs2).2 (Filter.Eventually.of_forall hnonneg))
                (Filter.Eventually.of_forall hsub_set)
        _ = ε n * (-(1 / 2) * (∫ t in {t : ℝ | ρ t < 1}, ρ t * Real.log (ρ t)) +
              (3 * δ / 8) * ∫ t in {t : ℝ | ρ t < 1}, |ρ t * Real.log (ρ t)|) := by
              congr 1
              have hi1 : IntegrableOn (fun t => -(1 / 2) * (ρ t * Real.log (ρ t)))
                  {t : ℝ | ρ t < 1} := (hu_ent.const_mul _).integrableOn
              have hi2 : IntegrableOn (fun t => (3 * δ / 8) * |ρ t * Real.log (ρ t)|)
                  {t : ℝ | ρ t < 1} := (hu_ent.norm.const_mul _).integrableOn
              rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    rw [hS_eq, setIntegral_union hdisj hs12 hpow_int1 hpow_int2]
    have h1_rewrite : ∫ t in {t : ℝ | 1 ≤ ρ t}, ρ t ^ (1 - ε n / 2) =
        (∫ t in {t : ℝ | 1 ≤ ρ t}, ρ t) +
        ε n * (∫ t in {t : ℝ | 1 ≤ ρ t}, (ρ t ^ (1 - ε n / 2) - ρ t) / ε n) := by
      rw [← integral_const_mul]
      have hdiv : ∀ t : ℝ, ε n * ((ρ t ^ (1 - ε n / 2) - ρ t) / ε n) = ρ t ^ (1 - ε n / 2) - ρ t :=
        fun t => mul_div_cancel₀ _ hε_pos.ne'
      simp_rw [hdiv]
      rw [integral_sub hpow_int1 hρ_int.integrableOn]
      ring
    have h2_rewrite : ∫ t in {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1}, ρ t ^ (1 - ε n / 2) =
        (∫ t in {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1}, ρ t) +
        ∫ t in {t : ℝ | (R n)⁻¹ ≤ ρ t ∧ ρ t < 1}, (ρ t ^ (1 - ε n / 2) - ρ t) := by
      rw [integral_sub hpow_int2 hρ_int.integrableOn]; ring
    rw [h1_rewrite, h2_rewrite]
    dsimp [A]
    linarith
  · -- Limit of A n as n → ∞ via DCT on {t | 1 ≤ ρ t}
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 3 : ℕ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
      refine h.congr fun n => ?_
      dsimp [ε]
      push_cast; ring_nf
    have hdct : Tendsto
        (fun n => ∫ t in {t : ℝ | 1 ≤ ρ t}, (ρ t ^ (1 - ε n / 2) - ρ t) / ε n)
        atTop (𝓝 (∫ t in {t : ℝ | 1 ≤ ρ t}, -(1 / 2) * (ρ t * Real.log (ρ t)))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun t => (1 / 2) * |ρ t * Real.log (ρ t)|)
        (fun n => (((hρ_meas.pow_const _).sub hρ_meas).div_const _).aestronglyMeasurable)
        (hu_ent.norm.const_mul (1 / 2)).integrableOn
        (fun n => (ae_restrict_iff' hs1).2 (Filter.Eventually.of_forall fun t ht => ?_))
        ((ae_restrict_iff' hs1).2 (Filter.Eventually.of_forall fun t ht => ?_))
      · have ht' : 1 ≤ ρ t := ht
        have hε_pos : 0 < ε n := by dsimp [ε]; positivity
        have hρpos : 0 < ρ t := by linarith
        have hlog0 : 0 ≤ Real.log (ρ t) := Real.log_nonneg ht'
        have hpow_le : ρ t ^ (1 - ε n / 2) ≤ ρ t :=
          (Real.rpow_le_rpow_of_exponent_le ht' (by linarith : 1 - ε n / 2 ≤ 1)).trans
            (Real.rpow_one _).le
        have hpow_ge : ρ t - (ε n / 2) * (ρ t * Real.log (ρ t)) ≤ ρ t ^ (1 - ε n / 2) := by
          have hexp : 1 + (-(ε n / 2) * Real.log (ρ t)) ≤ Real.exp (-(ε n / 2) * Real.log (ρ t)) :=
            by linarith [Real.add_one_le_exp (-(ε n / 2) * Real.log (ρ t))]
          have hmul := mul_le_mul_of_nonneg_left hexp hρpos.le
          have heq : ρ t * Real.exp (-(ε n / 2) * Real.log (ρ t)) = ρ t ^ (1 - ε n / 2) := by
            rw [Real.rpow_def_of_pos hρpos]
            conv_lhs => rw [← Real.exp_log hρpos, ← Real.exp_add]
            congr 1; rw [Real.log_exp]; ring
          rw [heq] at hmul
          linarith
        rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε_pos.le),
          ← neg_div, div_le_iff₀ hε_pos, abs_of_nonneg (mul_nonneg hρpos.le hlog0)]
        linarith
      · have ht' : 1 ≤ ρ t := ht
        have hρpos : 0 < ρ t := by linarith
        have hderiv : HasDerivAt (fun s : ℝ => ρ t ^ (1 - s / 2))
            (-(1 / 2) * (ρ t * Real.log (ρ t))) 0 := by
          have h1 : HasDerivAt (fun s : ℝ => 1 - s / 2) (-(1 / 2)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub (1 : ℝ)
          have h2 := HasDerivAt.const_rpow (a := ρ t) hρpos h1
          convert h2 using 1
          simp [Real.rpow_one]
          ring
        have hslope := hderiv.tendsto_slope_zero
        have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
          (Filter.Eventually.of_forall fun n => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ε]
            positivity))
        refine hcomp.congr fun n => ?_
        simp [sub_zero, Real.rpow_one, div_eq_inv_mul]
    have hsplit : (∫ t in {t : ℝ | 1 ≤ ρ t}, ρ t * Real.log (ρ t)) +
        (∫ t in {t : ℝ | ρ t < 1}, ρ t * Real.log (ρ t)) =
        ∫ t : ℝ, ρ t * Real.log (ρ t) := by
      have hunion : {t : ℝ | 1 ≤ ρ t} ∪ {t : ℝ | ρ t < 1} = Set.univ := by
        ext t; simp [le_or_gt]
      have hdisj : Disjoint {t : ℝ | 1 ≤ ρ t} {t : ℝ | ρ t < 1} := by
        rw [Set.disjoint_left]; intro t h1 h2
        have h1' : 1 ≤ ρ t := h1
        have h2' : ρ t < 1 := h2
        linarith
      rw [← setIntegral_union hdisj hs2 hu_ent.integrableOn hu_ent.integrableOn, hunion,
        setIntegral_univ]
    have hlim_comb : Tendsto A atTop
        (𝓝 ((∫ t in {t : ℝ | 1 ≤ ρ t}, -(1 / 2) * (ρ t * Real.log (ρ t))) +
          (-(1 / 2) * ∫ t in {t : ℝ | ρ t < 1}, ρ t * Real.log (ρ t)) +
          (3 * δ / 8) * ∫ t in {t : ℝ | ρ t < 1}, |ρ t * Real.log (ρ t)|)) :=
      (hdct.add tendsto_const_nhds).add tendsto_const_nhds
    have heq_lim : (∫ t in {t : ℝ | 1 ≤ ρ t}, -(1 / 2) * (ρ t * Real.log (ρ t))) +
        (-(1 / 2) * ∫ t in {t : ℝ | ρ t < 1}, ρ t * Real.log (ρ t)) +
        (3 * δ / 8) * ∫ t in {t : ℝ | ρ t < 1}, |ρ t * Real.log (ρ t)| =
        -(1 / 2) * (∫ t : ℝ, ρ t * Real.log (ρ t)) +
        (3 * δ / 8) * ∫ t in {t : ℝ | ρ t < 1}, |ρ t * Real.log (ρ t)| := by
      rw [integral_const_mul, ← hsplit]; ring
    rw [heq_lim] at hlim_comb
    exact hlim_comb

/-- Tail `L²` mass on `{ρ < exp (-δ / ε)}` is `o(ε)`. -/
private lemma tail_norm_sq_div_eps_tendsto_zero {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu_ent : Integrable (fun t : ℝ => ‖u t‖ ^ 2 * Real.log (‖u t‖ ^ 2)))
    {δ : ℝ} (hδ0 : 0 < δ) :
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
    let R : ℕ → ℝ := fun n => Real.exp (δ / ε n)
    Tendsto (fun n => (∫ t in {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹}, ‖u t‖ ^ 2) / ε n)
      atTop (𝓝 0) := by
  intro ε R
  have hρ_meas : Measurable (fun t : ℝ => ‖u t‖ ^ 2) :=
    (Lp.stronglyMeasurable u).measurable.norm.pow_const 2
  have hρ_int : Integrable (fun t : ℝ => ‖u t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).1 (Lp.memLp u)
  have htail_lim : Tendsto
      (fun n => (1 / δ) * ∫ t : ℝ,
        Set.indicator {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹} (fun t => |‖u t‖ ^ 2 * Real.log (‖u t‖ ^ 2)|) t)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ∫ t : ℝ,
        Set.indicator {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹}
          (fun t => |‖u t‖ ^ 2 * Real.log (‖u t‖ ^ 2)|) t) atTop (𝓝 0) := by
      rw [← integral_zero ℝ ℝ]
      refine tendsto_integral_of_dominated_convergence
        (fun t => |‖u t‖ ^ 2 * Real.log (‖u t‖ ^ 2)|)
        (fun n => (hu_ent.norm.aestronglyMeasurable).indicator
          (measurableSet_lt hρ_meas measurable_const))
        hu_ent.norm
        (fun n => Filter.Eventually.of_forall fun t => ?_)
        (Filter.Eventually.of_forall fun t => ?_)
      · by_cases ht : ‖u t‖ ^ 2 < (R n)⁻¹
        · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹} from ht),
            Real.norm_of_nonneg (abs_nonneg _)]
        · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹} from ht),
            norm_zero]
          exact abs_nonneg _
      · by_cases hu0 : ‖u t‖ ^ 2 = 0
        · have hzero : ∀ n, Set.indicator {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹}
              (fun t => |‖u t‖ ^ 2 * Real.log (‖u t‖ ^ 2)|) t = 0 := fun n => by
            by_cases ht : ‖u t‖ ^ 2 < (R n)⁻¹
            · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹} from ht),
                hu0, zero_mul, abs_zero]
            · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹} from ht)]
          simp_rw [hzero]
          exact tendsto_const_nhds
        · have hpos : 0 < ‖u t‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu0)
          have hR_inv_lim : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := by
            have hdiv : Tendsto (fun n => δ / ε n) atTop atTop := by
              have hε_inv : Tendsto (fun n : ℕ => δ * ((n : ℝ) + 4)) atTop atTop :=
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hδ0
              refine hε_inv.congr fun n => ?_
              dsimp [ε]; field_simp
            exact tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hdiv)
          have hev : ∀ᶠ n in atTop, (R n)⁻¹ < ‖u t‖ ^ 2 :=
            (hR_inv_lim.eventually (gt_mem_nhds hpos))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹} from not_lt.2 hn.le)]
    simpa using h0.const_mul (1 / δ)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) htail_lim
  · exact div_nonneg (setIntegral_nonneg (measurableSet_lt hρ_meas measurable_const)
      fun t _ => sq_nonneg _) (by dsimp [ε]; positivity)
  · have hε_pos : 0 < ε n := by dsimp [ε]; positivity
    have hR_pos : 0 < R n := Real.exp_pos _
    have hs : MeasurableSet {t : ℝ | ‖u t‖ ^ 2 < (R n)⁻¹} :=
      measurableSet_lt hρ_meas measurable_const
    rw [integral_indicator hs, div_le_iff₀ hε_pos, mul_comm ((1 / δ) * _), ← mul_assoc,
      mul_one_div, ← integral_const_mul]
    refine setIntegral_mono_on hρ_int.integrableOn
      (hu_ent.norm.const_mul (ε n / δ)).integrableOn hs fun t ht => ?_
    by_cases hz : ‖u t‖ ^ 2 = 0
    · simp [hz]
    · have hpos : 0 < ‖u t‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
      have hlog : Real.log (‖u t‖ ^ 2) < -(δ / ε n) := by
        have := Real.log_lt_log hpos ht
        rwa [Real.log_inv, Real.log_exp] at this
      have habs : |‖u t‖ ^ 2 * Real.log (‖u t‖ ^ 2)| = -(‖u t‖ ^ 2 * Real.log (‖u t‖ ^ 2)) := by
        have hlt0 : Real.log (‖u t‖ ^ 2) < 0 := lt_trans hlog (neg_lt_zero.2 (div_pos hδ0 hε_pos))
        exact abs_of_neg (mul_neg_of_pos_of_neg hpos hlt0)
      rw [habs]
      have h1 : δ / ε n < -Real.log (‖u t‖ ^ 2) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1.le hpos.le
      have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hε_pos.le hδ0.le)
      have hsimp : ε n / δ * (‖u t‖ ^ 2 * (δ / ε n)) = ‖u t‖ ^ 2 := by
        field_simp [hδ0.ne', hε_pos.ne']
      linarith

/-- Single-step inequality at parameter `ε ∈ (0, 1/4]` and cutoff `R = exp(δ / ε)`. -/
private lemma entropy_step_ineq {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ_norm : ‖ψ‖ = 1) {ε R A B : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hR_pos : 0 < R)
    (hA_le : ∫ t : ℝ, ‖{t : ℝ | R⁻¹ ≤ ‖ψ t‖ ^ 2}.indicator (fun t => ψ t) t‖ ^ (2 - ε) ≤
      1 + ε * A)
    (hB_le : ∫ ξ : ℝ, ‖{ξ : ℝ | R⁻¹ ≤ ‖(𝓕 ψ) ξ‖ ^ 2}.indicator (fun ξ => (𝓕 ψ) ξ) ξ‖ ^ (2 - ε) ≤
      1 + ε * B)
    (ht_small : (3 / 2 : ℝ) *
      ((∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < R⁻¹}, ‖ψ t‖ ^ 2) +
       (∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < R⁻¹}, ‖(𝓕 ψ) ξ‖ ^ 2)) < 1) :
    -(3 * ((∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < R⁻¹}, ‖ψ t‖ ^ 2) / ε +
      (∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < R⁻¹}, ‖(𝓕 ψ) ξ‖ ^ 2) / ε)) ≤ A + B + ε * A * B := by
  have hFψ_norm : ‖𝓕 ψ‖ = 1 := by rw [Lp.norm_fourier_eq, hψ_norm]
  set p := 2 - ε
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp2 : p < 2 := by dsimp [p]; linarith
  have hp0 : 0 < p := by linarith
  set t1 := ∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < R⁻¹}, ‖ψ t‖ ^ 2
  set t2 := ∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < R⁻¹}, ‖(𝓕 ψ) ξ‖ ^ 2
  let sψ := {t : ℝ | R⁻¹ ≤ ‖ψ t‖ ^ 2}
  let sF := {ξ : ℝ | R⁻¹ ≤ ‖(𝓕 ψ) ξ‖ ^ 2}
  have hsψ : MeasurableSet sψ :=
    measurableSet_le measurable_const ((Lp.stronglyMeasurable ψ).measurable.norm.pow_const 2)
  have hsF : MeasurableSet sF :=
    measurableSet_le measurable_const ((Lp.stronglyMeasurable (𝓕 ψ)).measurable.norm.pow_const 2)
  let ψR : ℝ → ℂ := sψ.indicator (fun t => ψ t)
  let ηR : ℝ → ℂ := sψᶜ.indicator (fun t => ψ t)
  let gR : ℝ → ℂ := sF.indicator (fun ξ => star ((𝓕 ψ) ξ))
  let ξR : ℝ → ℂ := sFᶜ.indicator (fun ξ => (𝓕 ψ) ξ)
  have hψR2 : MemLp ψR 2 := (Lp.memLp ψ).indicator hsψ
  have hηR2 : MemLp ηR 2 := (Lp.memLp ψ).indicator hsψ.compl
  have hξR2 : MemLp ξR 2 := (Lp.memLp (𝓕 ψ)).indicator hsF.compl
  have hgR2 : MemLp gR 2 := by
    have hstar : MemLp (fun ξ => star ((𝓕 ψ) ξ)) 2 := by
      refine ⟨(Lp.memLp (𝓕 ψ)).aestronglyMeasurable.star, ?_⟩
      have : eLpNorm (fun ξ => star ((𝓕 ψ) ξ)) 2 volume =
          eLpNorm ((𝓕 ψ : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume :=
        eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun ξ => by simp)
      rw [this]; exact (Lp.memLp (𝓕 ψ)).eLpNorm_lt_top
    exact hstar.indicator hsF
  have hψ_sq : Integrable (fun t : ℝ => ‖ψ t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp ψ).aestronglyMeasurable).1 (Lp.memLp ψ)
  have hF_sq : Integrable (fun ξ : ℝ => ‖(𝓕 ψ) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (𝓕 ψ)).aestronglyMeasurable).1 (Lp.memLp (𝓕 ψ))
  have hψR1 : Integrable ψR := by
    refine (hψ_sq.const_mul (Real.sqrt R)).mono' hψR2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ sψ
    · simp only [ψR, Set.indicator_of_mem ht]
      have h1 : (Real.sqrt R)⁻¹ ≤ ‖ψ t‖ := by
        have hsq : ((Real.sqrt R)⁻¹) ^ 2 ≤ ‖ψ t‖ ^ 2 := by
          rw [inv_pow, Real.sq_sqrt hR_pos.le]; exact ht
        nlinarith [norm_nonneg (ψ t), inv_nonneg.2 (Real.sqrt_nonneg R)]
      have h2 : 1 ≤ Real.sqrt R * ‖ψ t‖ := by
        have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg R)
        rwa [mul_inv_cancel₀ (Real.sqrt_pos.2 hR_pos).ne'] at this
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (ψ t))
      linarith [show Real.sqrt R * ‖ψ t‖ * ‖ψ t‖ = Real.sqrt R * ‖ψ t‖ ^ 2 by ring]
    · simp only [ψR, Set.indicator_of_notMem ht, norm_zero]
      positivity
  have hgR1 : Integrable gR := by
    refine (hF_sq.const_mul (Real.sqrt R)).mono' hgR2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ sF
    · simp only [gR, Set.indicator_of_mem hξ, norm_star]
      have h1 : (Real.sqrt R)⁻¹ ≤ ‖(𝓕 ψ) ξ‖ := by
        have hsq : ((Real.sqrt R)⁻¹) ^ 2 ≤ ‖(𝓕 ψ) ξ‖ ^ 2 := by
          rw [inv_pow, Real.sq_sqrt hR_pos.le]; exact hξ
        nlinarith [norm_nonneg ((𝓕 ψ) ξ), inv_nonneg.2 (Real.sqrt_nonneg R)]
      have h2 : 1 ≤ Real.sqrt R * ‖(𝓕 ψ) ξ‖ := by
        have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg R)
        rwa [mul_inv_cancel₀ (Real.sqrt_pos.2 hR_pos).ne'] at this
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg ((𝓕 ψ) ξ))
      linarith [show Real.sqrt R * ‖(𝓕 ψ) ξ‖ * ‖(𝓕 ψ) ξ‖ =
        Real.sqrt R * ‖(𝓕 ψ) ξ‖ ^ 2 by ring]
    · simp only [gR, Set.indicator_of_notMem hξ, norm_zero]
      positivity
  have hψ_split : hψR2.toLp ψR = ψ - hηR2.toLp ηR := by
    apply Lp.ext
    filter_upwards [hψR2.coeFn_toLp, Lp.coeFn_sub ψ (hηR2.toLp ηR), hηR2.coeFn_toLp]
      with t ht1 ht2 ht3
    rw [ht1, ht2, Pi.sub_apply, ht3]
    by_cases ht : t ∈ sψ <;> simp [ψR, ηR, ht]
  have hgR_conj : MemLp (fun ξ => star (gR ξ)) 2 := by
    refine ⟨hgR2.aestronglyMeasurable.star, ?_⟩
    have : eLpNorm (fun ξ => star (gR ξ)) 2 volume = eLpNorm gR 2 volume :=
      eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun ξ => by simp)
    rw [this]; exact hgR2.eLpNorm_lt_top
  have hF_split : hgR_conj.toLp (fun ξ => star (gR ξ)) = 𝓕 ψ - hξR2.toLp ξR := by
    apply Lp.ext
    filter_upwards [hgR_conj.coeFn_toLp, Lp.coeFn_sub (𝓕 ψ) (hξR2.toLp ξR), hξR2.coeFn_toLp]
      with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, Pi.sub_apply, hξ3]
    by_cases hξ : ξ ∈ sF <;> simp [gR, ξR, hξ]
  have hinner_eq : ∫ ξ : ℝ, ((𝓕 (hψR2.toLp ψR) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gR ξ =
      ⟪𝓕 ψ - hξR2.toLp ξR, 𝓕 ψ - 𝓕 (hηR2.toLp ηR)⟫ := by
    rw [← hF_split, hψ_split, show 𝓕 (ψ - hηR2.toLp ηR) = 𝓕 ψ - 𝓕 (hηR2.toLp ηR) from
      (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgR_conj.coeFn_toLp] with ξ hξ
    rw [hξ, RCLike.inner_apply, starRingEnd_apply, star_star]
  have hη_sq : ‖hηR2.toLp ηR‖ ^ 2 = t1 := by
    rw [toLp_norm_sq_eq_integral]
    have hcomp : sψᶜ = {t : ℝ | ‖ψ t‖ ^ 2 < R⁻¹} := by ext t; simp [sψ]
    have heq : (fun t : ℝ => ‖ηR t‖ ^ 2) =
        {t : ℝ | ‖ψ t‖ ^ 2 < R⁻¹}.indicator (fun t => ‖ψ t‖ ^ 2) := by
      ext t; rw [← hcomp]
      by_cases ht : t ∈ sψᶜ <;> simp [ηR, ht]
    rw [heq, integral_indicator (measurableSet_lt
      ((Lp.stronglyMeasurable ψ).measurable.norm.pow_const 2) measurable_const)]
  have hξ_sq : ‖hξR2.toLp ξR‖ ^ 2 = t2 := by
    rw [toLp_norm_sq_eq_integral]
    have hcomp : sFᶜ = {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < R⁻¹} := by ext ξ; simp [sF]
    have heq : (fun ξ : ℝ => ‖ξR ξ‖ ^ 2) =
        {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < R⁻¹}.indicator (fun ξ => ‖(𝓕 ψ) ξ‖ ^ 2) := by
      ext ξ; rw [← hcomp]
      by_cases hξ : ξ ∈ sFᶜ <;> simp [ξR, hξ]
    rw [heq, integral_indicator (measurableSet_lt
      ((Lp.stronglyMeasurable (𝓕 ψ)).measurable.norm.pow_const 2) measurable_const)]
  have hterm1 : (⟪𝓕 ψ, 𝓕 ψ⟫).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hFψ_norm]; norm_num
  have hterm2 : (⟪hξR2.toLp ξR, 𝓕 ψ⟫).re = t2 := by
    rw [← hξ_sq, lp_norm_sq_eq_integral, L2.inner_def]
    have heq : ∫ ξ : ℝ, ⟪(hξR2.toLp ξR : ℝ → ℂ) ξ, (𝓕 ψ) ξ⟫ =
        ∫ ξ : ℝ, ((‖(hξR2.toLp ξR : ℝ → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hξR2.coeFn_toLp] with ξ hξ
      rw [hξ]
      by_cases h : ξ ∈ sFᶜ
      · simp only [ξR, Set.indicator_of_mem h, inner_self_eq_norm_sq_to_K]; norm_cast
      · simp [ξR, Set.indicator_of_notMem h]
    rw [heq, re_integral_ofReal]
  have hterm3 : (⟪𝓕 ψ, 𝓕 (hηR2.toLp ηR)⟫).re = t1 := by
    rw [Lp.inner_fourier_eq, ← hη_sq, lp_norm_sq_eq_integral, L2.inner_def]
    have heq : ∫ t : ℝ, ⟪ψ t, (hηR2.toLp ηR : ℝ → ℂ) t⟫ =
        ∫ t : ℝ, ((‖(hηR2.toLp ηR : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hηR2.coeFn_toLp] with t ht
      rw [ht]
      by_cases h : t ∈ sψᶜ
      · simp only [ηR, Set.indicator_of_mem h, inner_self_eq_norm_sq_to_K]; norm_cast
      · simp [ηR, Set.indicator_of_notMem h]
    rw [heq, re_integral_ofReal]
  have hterm4 : -(1 / 2) * (t1 + t2) ≤ (⟪hξR2.toLp ξR, 𝓕 (hηR2.toLp ηR)⟫).re := by
    have hcs : ‖⟪hξR2.toLp ξR, 𝓕 (hηR2.toLp ηR)⟫‖ ≤
        ‖hξR2.toLp ξR‖ * ‖hηR2.toLp ηR‖ := by
      calc
        ‖⟪hξR2.toLp ξR, 𝓕 (hηR2.toLp ηR)⟫‖
            ≤ ‖hξR2.toLp ξR‖ * ‖𝓕 (hηR2.toLp ηR)‖ := norm_inner_le_norm _ _
        _ = ‖hξR2.toLp ξR‖ * ‖hηR2.toLp ηR‖ := by rw [Lp.norm_fourier_eq]
    have habs : |(⟪hξR2.toLp ξR, 𝓕 (hηR2.toLp ηR)⟫).re| ≤
        ‖⟪hξR2.toLp ξR, 𝓕 (hηR2.toLp ηR)⟫‖ := Complex.abs_re_le_norm _
    have hamgm : ‖hξR2.toLp ξR‖ * ‖hηR2.toLp ηR‖ ≤ (t1 + t2) / 2 := by
      nlinarith [sq_nonneg (‖hξR2.toLp ξR‖ - ‖hηR2.toLp ηR‖), hη_sq, hξ_sq]
    have hle := (abs_le.1 (habs.trans (hcs.trans hamgm))).1
    linarith
  have hlow : 1 - (3 / 2) * (t1 + t2) ≤
      ‖∫ ξ : ℝ, ((𝓕 (hψR2.toLp ψR) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gR ξ‖ := by
    calc
      1 - (3 / 2) * (t1 + t2)
          ≤ (⟪𝓕 ψ - hξR2.toLp ξR, 𝓕 ψ - 𝓕 (hηR2.toLp ηR)⟫).re := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right]
            simp only [Complex.sub_re]
            linarith [hterm1, hterm2, hterm3, hterm4]
      _ = (∫ ξ : ℝ, ((𝓕 (hψR2.toLp ψR) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gR ξ).re := by
            rw [← hinner_eq]
      _ ≤ ‖∫ ξ : ℝ, ((𝓕 (hψR2.toLp ψR) : Lp ℂ 2 volume) : ℝ → ℂ) ξ * gR ξ‖ :=
            Complex.re_le_norm _
  have hrt := riesz_thorin_L1_L2 hp1 hp2 hψR1 hψR2 hgR1 hgR2
  have hcomb := hlow.trans hrt
  have hlow_nonneg : 0 ≤ 1 - (3 / 2) * (t1 + t2) := by linarith
  have hI1_0 : 0 ≤ ∫ t : ℝ, ‖ψR t‖ ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hI2_0 : 0 ≤ ∫ ξ : ℝ, ‖gR ξ‖ ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hpow_comb : (1 - (3 / 2) * (t1 + t2)) ^ p ≤
      (∫ t : ℝ, ‖ψR t‖ ^ p) * (∫ ξ : ℝ, ‖gR ξ‖ ^ p) := by
    have h1 := Real.rpow_le_rpow hlow_nonneg hcomb hp0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hI1_0 _) (Real.rpow_nonneg hI2_0 _),
      ← Real.rpow_mul hI1_0, ← Real.rpow_mul hI2_0,
      one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have hbern : 1 - 3 * (t1 + t2) ≤ (1 - (3 / 2) * (t1 + t2)) ^ p := by
    have ht10 : 0 ≤ t1 := setIntegral_nonneg (measurableSet_lt
      ((Lp.stronglyMeasurable ψ).measurable.norm.pow_const 2) measurable_const)
      fun _ _ => sq_nonneg _
    have ht20 : 0 ≤ t2 := setIntegral_nonneg (measurableSet_lt
      ((Lp.stronglyMeasurable (𝓕 ψ)).measurable.norm.pow_const 2) measurable_const)
      fun _ _ => sq_nonneg _
    have hsq_le : (1 - (3 / 2) * (t1 + t2)) ^ (2 : ℝ) ≤ (1 - (3 / 2) * (t1 + t2)) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge' hlow_nonneg (by linarith) hp0.le hp2.le
    rw [Real.rpow_two] at hsq_le
    nlinarith [sq_nonneg ((3 / 2) * (t1 + t2))]
  have hI2_le : ∫ ξ : ℝ, ‖gR ξ‖ ^ p ≤ 1 + ε * B := by
    have hnorm_g : ∀ ξ : ℝ, ‖gR ξ‖ = ‖sF.indicator (fun ξ => (𝓕 ψ) ξ) ξ‖ := by
      intro ξ; by_cases hξ : ξ ∈ sF <;> simp [gR, hξ]
    simp_rw [hnorm_g]
    exact hB_le
  have hprod_le : (∫ t : ℝ, ‖ψR t‖ ^ p) * (∫ ξ : ℝ, ‖gR ξ‖ ^ p) ≤
      (1 + ε * A) * (1 + ε * B) :=
    mul_le_mul hA_le hI2_le hI2_0 (hI1_0.trans hA_le)
  have hall : 1 - 3 * (t1 + t2) ≤ (1 + ε * A) * (1 + ε * B) :=
    hbern.trans (hpow_comb.trans hprod_le)
  have hdiv : -(3 * (t1 + t2)) / ε ≤ A + B + ε * A * B := by
    rw [div_le_iff₀ hε_pos]
    have hexpand : (1 + ε * A) * (1 + ε * B) = 1 + (A + B + ε * A * B) * ε := by ring
    linarith
  have hrew : -(3 * (t1 / ε + t2 / ε)) = -(3 * (t1 + t2)) / ε := by
    field_simp [hε_pos.ne']
  rw [hrew]
  exact hdiv

/-- For every `δ ∈ (0, 1)`, the sum of negative entropies is bounded by `(3 * δ / 4) * M`. -/
private lemma entropy_sum_le_delta {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ_norm : ‖ψ‖ = 1)
    (hψ_ent : Integrable (fun t : ℝ => ‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)))
    (hFψ_ent : Integrable (fun ξ : ℝ => ‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ t : ℝ, ‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)) +
    (∫ ξ : ℝ, ‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)) ≤
      (3 * δ / 4) *
        ((∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < 1}, |‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)|) +
         (∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < 1}, |‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)|)) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  let R : ℕ → ℝ := fun n => Real.exp (δ / ε n)
  have hFψ_norm : ‖𝓕 ψ‖ = 1 := by rw [Lp.norm_fourier_eq, hψ_norm]
  obtain ⟨hA_le, hA_lim⟩ := truncated_rpow_bound hψ_norm hψ_ent hδ0 hδ1
  obtain ⟨hB_le, hB_lim⟩ := truncated_rpow_bound hFψ_norm hFψ_ent hδ0 hδ1
  have htail1 := tail_norm_sq_div_eps_tendsto_zero hψ_ent hδ0
  have htail2 := tail_norm_sq_div_eps_tendsto_zero hFψ_ent hδ0
  set A : ℕ → ℝ := fun n =>
    (∫ t in {t : ℝ | 1 ≤ ‖ψ t‖ ^ 2}, ((‖ψ t‖ ^ 2) ^ (1 - ε n / 2) - ‖ψ t‖ ^ 2) / ε n) +
    (-(1 / 2) * ∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < 1}, ‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)) +
    (3 * δ / 8) * ∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < 1}, |‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)|
  set B : ℕ → ℝ := fun n =>
    (∫ ξ in {ξ : ℝ | 1 ≤ ‖(𝓕 ψ) ξ‖ ^ 2},
      ((‖(𝓕 ψ) ξ‖ ^ 2) ^ (1 - ε n / 2) - ‖(𝓕 ψ) ξ‖ ^ 2) / ε n) +
    (-(1 / 2) * ∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < 1}, ‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)) +
    (3 * δ / 8) * ∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < 1},
      |‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)|
  set t1 : ℕ → ℝ := fun n => ∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < (R n)⁻¹}, ‖ψ t‖ ^ 2
  set t2 : ℕ → ℝ := fun n => ∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < (R n)⁻¹}, ‖(𝓕 ψ) ξ‖ ^ 2
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 3 : ℕ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
    refine h.congr fun n => ?_
    dsimp [ε]
    push_cast; ring_nf
  have ht_sum_lim : Tendsto (fun n => (3 / 2 : ℝ) * (t1 n + t2 n)) atTop (𝓝 0) := by
    have h1 : Tendsto t1 atTop (𝓝 0) := by
      have hmul : Tendsto (fun n => t1 n / ε n * ε n) atTop (𝓝 (0 * 0)) := htail1.mul hε_lim
      rw [mul_zero] at hmul
      refine hmul.congr fun n => div_mul_cancel₀ _ (by dsimp [ε]; positivity)
    have h2 : Tendsto t2 atTop (𝓝 0) := by
      have hmul : Tendsto (fun n => t2 n / ε n * ε n) atTop (𝓝 (0 * 0)) := htail2.mul hε_lim
      rw [mul_zero] at hmul
      refine hmul.congr fun n => div_mul_cancel₀ _ (by dsimp [ε]; positivity)
    simpa using (h1.add h2).const_mul (3 / 2)
  have hkey_ev : ∀ᶠ n in atTop,
      -(3 * (t1 n / ε n + t2 n / ε n)) ≤ A n + B n + ε n * A n * B n := by
    filter_upwards [ht_sum_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hε_pos : 0 < ε n := by dsimp [ε]; positivity
    have hε_le : ε n ≤ 1 / 4 := by
      dsimp [ε]
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    exact entropy_step_ineq hψ_norm hε_pos hε_le (Real.exp_pos _) (hA_le n) (hB_le n) hn
  have hlhs_lim : Tendsto (fun n => -(3 * (t1 n / ε n + t2 n / ε n))) atTop (𝓝 0) := by
    have h := ((htail1.add htail2).const_mul (3 : ℝ)).neg
    simpa only [add_zero, mul_zero, neg_zero] using h
  have hrhs_lim : Tendsto (fun n => A n + B n + ε n * A n * B n) atTop
      (𝓝 ((-(1 / 2) * (∫ t : ℝ, ‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)) +
            (3 * δ / 8) * ∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < 1}, |‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)|) +
          (-(1 / 2) * (∫ ξ : ℝ, ‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)) +
            (3 * δ / 8) * ∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < 1},
              |‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)|))) := by
    have h3 : Tendsto (fun n => ε n * A n * B n) atTop (𝓝 0) := by
      simpa using (hε_lim.mul hA_lim).mul hB_lim
    simpa using (hA_lim.add hB_lim).add h3
  have hlim_ineq := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hkey_ev
  linarith

end OMA_mo_120509_Proof

open OMA_mo_120509_Proof

theorem OMA.solution : type_of% @OMA.S_mo_120509.main := by
  refine ⟨0, fun ψ hψ_norm hψ_ent hFψ_ent => ?_⟩
  unfold OMA.S_mo_120509.diffEntropy
  suffices hsum :
      (∫ t : ℝ, ‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)) +
      (∫ ξ : ℝ, ‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)) ≤ 0 by
    linarith
  set M : ℝ :=
    (∫ t in {t : ℝ | ‖ψ t‖ ^ 2 < 1}, |‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)|) +
    (∫ ξ in {ξ : ℝ | ‖(𝓕 ψ) ξ‖ ^ 2 < 1}, |‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)|)
  have hM0 : 0 ≤ M := add_nonneg
    (setIntegral_nonneg (measurableSet_lt ((Lp.stronglyMeasurable ψ).measurable.norm.pow_const 2)
      measurable_const) fun _ _ => abs_nonneg _)
    (setIntegral_nonneg (measurableSet_lt ((Lp.stronglyMeasurable (𝓕 ψ)).measurable.norm.pow_const 2)
      measurable_const) fun _ _ => abs_nonneg _)
  by_contra hgt
  push Not at hgt
  set S := (∫ t : ℝ, ‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)) +
    (∫ ξ : ℝ, ‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2))
  let δ := min (1 / 2 : ℝ) (S / (M + 1))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hgt (by linarith))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hS_le : S ≤ (3 * δ / 4) * M := entropy_sum_le_delta hψ_norm hψ_ent hFψ_ent hδ0 hδ1
  have hδ_le : δ ≤ S / (M + 1) := min_le_right _ _
  have h1 : δ * M ≤ S * (M / (M + 1)) := by
    have := mul_le_mul_of_nonneg_right hδ_le hM0
    linarith [show S / (M + 1) * M = S * (M / (M + 1)) by ring]
  have h2 : M / (M + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h3 : (3 / 4 : ℝ) * (S * (M / (M + 1))) < S := by nlinarith
  linarith
