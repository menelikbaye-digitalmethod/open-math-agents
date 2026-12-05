import OMAStatements.S_mo_497589

open MeasureTheory Filter Topology Set
open scoped FourierTransform Convolution RealInnerProductSpace

namespace OMA.S_mo_497589

/-! ### Section 1: Convolution algebra structure on `L1` -/

private theorem conv_ae (f g : L1) :
    (conv f g : ℝ → ℂ) =ᵐ[volume]
      convolution (f : ℝ → ℂ) (g : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume :=
  MemLp.coeFn_toLp _

private theorem norm_conv_le (f g : L1) : ‖conv f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hf : Integrable (f : ℝ → ℂ) volume := L1.integrable_coeFn f
  have hg : Integrable (g : ℝ → ℂ) volume := L1.integrable_coeFn g
  rw [L1.norm_eq_integral_norm (conv f g), L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g]
  have h1 : (∫ x : ℝ, ‖(conv f g : ℝ → ℂ) x‖) =
      ∫ x : ℝ, ‖∫ y : ℝ, (f : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [conv_ae f g] with x hx
    rw [hx]
    rfl
  rw [h1]
  have hint_prod : Integrable (fun p : ℝ × ℝ => ‖(f : ℝ → ℂ) p.2‖ * ‖(g : ℝ → ℂ) (p.1 - p.2)‖)
      (volume.prod volume) := by
    simpa [ContinuousLinearMap.mul_apply'] using
      hf.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg.norm
  have hle : (∫ x : ℝ, ‖∫ y : ℝ, (f : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)‖) ≤
      ∫ x : ℝ, ∫ y : ℝ, ‖(f : ℝ → ℂ) y‖ * ‖(g : ℝ → ℂ) (x - y)‖ := by
    refine integral_mono ?_ hint_prod.integral_prod_left (fun x => ?_)
    · exact (hf.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hg).norm
    · refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp
  refine hle.trans_eq ?_
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ y : ℝ,
      (∫ x : ℝ, ‖(f : ℝ → ℂ) y‖ * ‖(g : ℝ → ℂ) (x - y)‖) =
        ‖(f : ℝ → ℂ) y‖ * ∫ x : ℝ, ‖(g : ℝ → ℂ) x‖ := fun y => by
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖(g : ℝ → ℂ) x‖) y]
  simp_rw [hinner, integral_mul_const]

private theorem conv_comm (f g : L1) : conv f g = conv g f := by
  apply Lp.ext
  filter_upwards [conv_ae f g, conv_ae g f] with x hfg hgf
  rw [hfg, hgf]
  have hflip : (ContinuousLinearMap.mul ℂ ℂ).flip = ContinuousLinearMap.mul ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  have := congr_fun (convolution_flip (L := ContinuousLinearMap.mul ℂ ℂ)
    (f := (g : ℝ → ℂ)) (g := (f : ℝ → ℂ)) (μ := volume)) x
  rw [hflip] at this
  exact this

private theorem conv_add_left (f₁ f₂ g : L1) : conv (f₁ + f₂) g = conv f₁ g + conv f₂ g := by
  apply Lp.ext
  have hf₁ : Integrable (f₁ : ℝ → ℂ) volume := L1.integrable_coeFn f₁
  have hf₂ : Integrable (f₂ : ℝ → ℂ) volume := L1.integrable_coeFn f₂
  have hg : Integrable (g : ℝ → ℂ) volume := L1.integrable_coeFn g
  have hex₁ := hf₁.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hg
  have hex₂ := hf₂.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hg
  filter_upwards [conv_ae (f₁ + f₂) g, conv_ae f₁ g, conv_ae f₂ g,
    Lp.coeFn_add (conv f₁ g) (conv f₂ g), hex₁, hex₂] with x h12 h1 h2 hadd hEx1 hEx2
  rw [h12, hadd, Pi.add_apply, h1, h2]
  change (∫ y : ℝ, ((f₁ + f₂ : L1) : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) =
    (∫ y : ℝ, (f₁ : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) +
    (∫ y : ℝ, (f₂ : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y))
  have hcongr : (fun y : ℝ => ((f₁ + f₂ : L1) : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) =ᵐ[volume]
      fun y : ℝ => (f₁ : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y) +
        (f₂ : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y) := by
    filter_upwards [Lp.coeFn_add f₁ f₂] with y hy
    rw [hy, Pi.add_apply, add_mul]
  have hEx1' : Integrable (fun y : ℝ => (f₁ : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) volume := by
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hEx1
  have hEx2' : Integrable (fun y : ℝ => (f₂ : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) volume := by
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hEx2
  rw [integral_congr_ae hcongr, integral_add hEx1' hEx2']

private theorem conv_add_right (f g₁ g₂ : L1) : conv f (g₁ + g₂) = conv f g₁ + conv f g₂ := by
  rw [conv_comm f (g₁ + g₂), conv_add_left, conv_comm g₁ f, conv_comm g₂ f]

private theorem conv_smul_left (c : ℂ) (f g : L1) : conv (c • f) g = c • conv f g := by
  apply Lp.ext
  filter_upwards [conv_ae (c • f) g, conv_ae f g, Lp.coeFn_smul c (conv f g)] with x hcf hf hs
  rw [hcf, hs, Pi.smul_apply, hf]
  change (∫ y : ℝ, ((c • f : L1) : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) =
    c • (∫ y : ℝ, (f : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y))
  have hcongr : (fun y : ℝ => ((c • f : L1) : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) =ᵐ[volume]
      fun y : ℝ => c • ((f : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) := by
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hcongr, integral_smul]

private theorem conv_smul_right (c : ℂ) (f g : L1) : conv f (c • g) = c • conv f g := by
  rw [conv_comm f (c • g), conv_smul_left, conv_comm g f]

private theorem conv_sub_left (f₁ f₂ g : L1) : conv (f₁ - f₂) g = conv f₁ g - conv f₂ g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ f₂, conv_add_left, conv_smul_left, neg_one_smul,
    ← sub_eq_add_neg]

private theorem conv_sub_right (f g₁ g₂ : L1) : conv f (g₁ - g₂) = conv f g₁ - conv f g₂ := by
  rw [conv_comm f (g₁ - g₂), conv_sub_left, conv_comm g₁ f, conv_comm g₂ f]

private theorem conv_assoc (f g k : L1) : conv (conv f g) k = conv f (conv g k) := by
  apply Lp.ext
  have hf : Integrable (f : ℝ → ℂ) volume := L1.integrable_coeFn f
  have hg : Integrable (g : ℝ → ℂ) volume := L1.integrable_coeFn g
  have hk : Integrable (k : ℝ → ℂ) volume := L1.integrable_coeFn k
  have hfg := hf.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hg
  have hgk := hg.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hk.norm
  have hfgk := hf.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
    (hg.norm.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hk.norm)
  filter_upwards [conv_ae (conv f g) k, conv_ae f (conv g k), hfgk] with x hL hR hx
  rw [hL, hR]
  have hleft : convolution (conv f g : ℝ → ℂ) (k : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume x =
      convolution (convolution (f : ℝ → ℂ) (g : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume)
        (k : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume x := by
    refine integral_congr_ae ?_
    filter_upwards [conv_ae f g] with y hy
    rw [hy]
  have hright : convolution (f : ℝ → ℂ) (conv g k : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume x =
      convolution (f : ℝ → ℂ)
        (convolution (g : ℝ → ℂ) (k : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume)
        (ContinuousLinearMap.mul ℂ ℂ) volume x := by
    refine integral_congr_ae ?_
    have hsub := (quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae (conv_ae g k)
    filter_upwards [hsub] with y hy
    change (f : ℝ → ℂ) y * (conv g k : ℝ → ℂ) (x - y) =
      (f : ℝ → ℂ) y * convolution (g : ℝ → ℂ) (k : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume (x - y)
    rw [hy]
  rw [hleft, hright]
  exact convolution_assoc (L := ContinuousLinearMap.mul ℂ ℂ) (L₂ := ContinuousLinearMap.mul ℂ ℂ)
    (L₃ := ContinuousLinearMap.mul ℂ ℂ) (L₄ := ContinuousLinearMap.mul ℂ ℂ)
    (fun a b c => mul_assoc a b c)
    hf.aestronglyMeasurable hg.aestronglyMeasurable hk.aestronglyMeasurable hfg hgk hx

private noncomputable def convCLMRight (g : L1) : L1 →L[ℂ] L1 :=
  LinearMap.mkContinuous
    { toFun := fun f => conv f g
      map_add' := fun f₁ f₂ => conv_add_left f₁ f₂ g
      map_smul' := fun c f => conv_smul_left c f g }
    ‖g‖ (fun f => by simpa [mul_comm] using norm_conv_le f g)

private noncomputable def convCLMLeft (f : L1) : L1 →L[ℂ] L1 :=
  LinearMap.mkContinuous
    { toFun := fun g => conv f g
      map_add' := fun g₁ g₂ => conv_add_right f g₁ g₂
      map_smul' := fun c g => conv_smul_right c f g }
    ‖f‖ (fun g => norm_conv_le f g)

/-! ### Section 2: Fourier transform, involution, and `Version1Fourier ↔ Version2Ideal` -/

private noncomputable def fourierEvalCLM (ξ : ℝ) : L1 →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ ξ).comp (Real.Lp.fourierTransformCLM ℝ ℂ)

private theorem mem_fourierKernel_iff (ξ : ℝ) (f : L1) :
    f ∈ fourierKernel ξ ↔ fourierL1 f ξ = 0 := Iff.rfl

private theorem fourierL1_continuous (f : L1) : Continuous (fourierL1 f) :=
  (Real.Lp.fourierTransform f).continuous

private theorem fourierL1_conv (f g : L1) (ξ : ℝ) :
    fourierL1 (conv f g) ξ = fourierL1 f ξ * fourierL1 g ξ := by
  simp only [fourierL1, Real.Lp.fourierTransform_apply]
  rw [Real.fourier_congr_ae (conv_ae f g)]
  exact Real.fourier_mul_convolution_eq (L1.integrable_coeFn f) (L1.integrable_coeFn g) ξ

private theorem isClosedIdeal_fourierKernel (ξ : ℝ) : IsClosedIdeal (fourierKernel ξ) := by
  refine ⟨?_, fun f hf g => ?_⟩
  · change IsClosed ((fourierEvalCLM ξ) ⁻¹' {(0 : ℂ)})
    exact isClosed_singleton.preimage (fourierEvalCLM ξ).continuous
  · rw [mem_fourierKernel_iff] at hf ⊢
    rw [fourierL1_conv, hf, zero_mul]

private noncomputable def invol (g : L1) : L1 :=
  (memLp_one_iff_integrable.mpr
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (L1.integrable_coeFn g).comp_neg)).toLp
    (fun x : ℝ => starRingEnd ℂ ((g : ℝ → ℂ) (-x)))

private theorem invol_ae (g : L1) :
    (invol g : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => starRingEnd ℂ ((g : ℝ → ℂ) (-x)) :=
  MemLp.coeFn_toLp _

private theorem fourierL1_invol (g : L1) (ξ : ℝ) :
    fourierL1 (invol g) ξ = starRingEnd ℂ (fourierL1 g ξ) := by
  simp only [fourierL1, Real.Lp.fourierTransform_apply]
  rw [Real.fourier_congr_ae (invol_ae g), Real.fourier_eq', Real.fourier_eq']
  have h1 : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) •
      starRingEnd ℂ ((g : ℝ → ℂ) (-x))) =
      ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪-y, ξ⟫) * Complex.I) •
      starRingEnd ℂ ((g : ℝ → ℂ) y) := by
    simpa [neg_neg] using integral_neg_eq_self (fun y : ℝ =>
      Complex.exp (↑(-2 * Real.pi * ⟪-y, ξ⟫) * Complex.I) •
        starRingEnd ℂ ((g : ℝ → ℂ) y)) volume
  rw [h1, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_left, mul_neg]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat, mul_comm]

private theorem fourierL1_conv_invol (g : L1) (ξ : ℝ) :
    fourierL1 (conv g (invol g)) ξ = ((‖fourierL1 g ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fourierL1_conv, fourierL1_invol, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem isClosedIdeal_closedIdealGenerated (f : L1) :
    IsClosedIdeal (closedIdealGenerated f) := by
  refine ⟨?_, fun h hh g => ?_⟩
  · change IsClosed (⋂ I ∈ {I : Submodule ℂ L1 | IsClosedIdeal I ∧ f ∈ I}, (I : Set L1))
    exact isClosed_biInter fun I hI => hI.1.1
  · rw [closedIdealGenerated, Submodule.mem_sInf] at hh ⊢
    intro I hI
    exact hI.1.2 h (hh I hI) g

private theorem mem_closedIdealGenerated_self (f : L1) : f ∈ closedIdealGenerated f := by
  rw [closedIdealGenerated, Submodule.mem_sInf]
  intro I hI
  exact hI.2

private theorem closedIdealGenerated_le {f : L1} {I : Submodule ℂ L1}
    (hI : IsClosedIdeal I) (hf : f ∈ I) : closedIdealGenerated f ≤ I :=
  sInf_le ⟨hI, hf⟩

private theorem version1Fourier_imp_version2Ideal : Version1Fourier → Version2Ideal := by
  intro hV1 f hf
  by_contra hne
  obtain ⟨ξ, hξ⟩ := hV1 (closedIdealGenerated f) (isClosedIdeal_closedIdealGenerated f) hne
  have hmem : f ∈ fourierKernel ξ := hξ (mem_closedIdealGenerated_self f)
  exact hf ξ hmem

private theorem version2Ideal_imp_version1Fourier : Version2Ideal → Version1Fourier := by
  intro hV2 I hI hI_ne
  by_contra hno
  push Not at hno
  have hex : ∀ ξ : ℝ, ∃ g ∈ I, fourierL1 g ξ ≠ 0 := by
    intro ξ
    have hnotle := hno ξ
    rw [SetLike.not_le_iff_exists] at hnotle
    obtain ⟨g, hgI, hgK⟩ := hnotle
    exact ⟨g, hgI, hgK⟩
  choose g hgI hgne using hex
  let h : ℝ → L1 := fun ξ => conv (g ξ) (invol (g ξ))
  have hhI : ∀ ξ, h ξ ∈ I := fun ξ => hI.2 (g ξ) (hgI ξ) (invol (g ξ))
  have hh_re_nonneg : ∀ ξ η, 0 ≤ (fourierL1 (h ξ) η).re := fun ξ η => by
    rw [fourierL1_conv_invol, Complex.ofReal_re]
    exact sq_nonneg _
  have hh_re_pos : ∀ ξ, 0 < (fourierL1 (h ξ) ξ).re := fun ξ => by
    rw [fourierL1_conv_invol, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hgne ξ))
  let U : ℝ → Set ℝ := fun ξ => {η : ℝ | 0 < (fourierL1 (h ξ) η).re}
  have hU_open : ∀ ξ, IsOpen (U ξ) := fun ξ =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (fourierL1_continuous (h ξ)))
  have hU_cover : (⋃ ξ : ℝ, U ξ) = Set.univ := by
    ext η
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨η, hh_re_pos η⟩
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  rw [hU_cover] at hT_cov
  have hT_nonempty : T.Nonempty := by
    by_contra hTe
    rw [Set.not_nonempty_iff_eq_empty] at hTe
    rw [hTe] at hT_cov
    have h0 : (0 : ℝ) ∈ (Set.univ : Set ℝ) := trivial
    rw [← hT_cov] at h0
    simp at h0
  obtain ⟨seq, hseq⟩ := hT_count.exists_eq_range hT_nonempty
  let w : ℕ → ℝ := fun k => 1 / ((2 : ℝ) ^ k * (1 + ‖h (seq k)‖))
  have hw_pos : ∀ k, 0 < w k := fun k => by positivity
  let F : ℕ → L1 := fun k => (w k : ℂ) • h (seq k)
  have hF_mem : ∀ k, F k ∈ I := fun k => I.smul_mem _ (hhI (seq k))
  have hF_norm : ∀ k, ‖F k‖ ≤ (1 / 2 : ℝ) ^ k := fun k => by
    have hden : 0 < (2 : ℝ) ^ k * (1 + ‖h (seq k)‖) := by positivity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_pos k).le]
    dsimp [w]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hden, one_div_pow]
    have h1 : ‖h (seq k)‖ ≤ 1 + ‖h (seq k)‖ := by linarith
    calc ‖h (seq k)‖ = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * ‖h (seq k)‖) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (1 + ‖h (seq k)‖)) := by gcongr
      _ = 1 / (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (1 + ‖h (seq k)‖)) := by rw [one_div]
  have hF_summable : Summable F :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hF_norm
  let fsum : L1 := ∑' k : ℕ, F k
  have hfsum_mem : fsum ∈ I := by
    have hlim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, F k) atTop (𝓝 fsum) :=
      hF_summable.hasSum.tendsto_sum_nat
    exact hI.1.mem_of_tendsto hlim (Eventually.of_forall fun n =>
      Submodule.sum_mem I fun k _ => hF_mem k)
  have hfsum_ne : ∀ η : ℝ, fourierL1 fsum η ≠ 0 := by
    intro η
    have hη : η ∈ ⋃ ξ ∈ T, U ξ := by rw [hT_cov]; trivial
    rw [mem_iUnion₂] at hη
    obtain ⟨ξ₀, hξ₀T, hηU⟩ := hη
    rw [hseq, mem_range] at hξ₀T
    obtain ⟨k₀, rfl⟩ := hξ₀T
    have hsum_eval : HasSum (fun k => fourierEvalCLM η (F k)) (fourierEvalCLM η fsum) :=
      (fourierEvalCLM η).hasSum hF_summable.hasSum
    have hsum_re : HasSum (fun k => (fourierL1 (F k) η).re) (fourierL1 fsum η).re :=
      Complex.reCLM.hasSum hsum_eval
    have hterm_re : ∀ k, (fourierL1 (F k) η).re = w k * (fourierL1 (h (seq k)) η).re := fun k => by
      change (fourierEvalCLM η ((w k : ℂ) • h (seq k))).re = _
      rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rfl
    have hterm_nonneg : ∀ k, 0 ≤ (fourierL1 (F k) η).re := fun k => by
      rw [hterm_re]
      exact mul_nonneg (hw_pos k).le (hh_re_nonneg (seq k) η)
    have hpos_k0 : 0 < (fourierL1 (F k₀) η).re := by
      rw [hterm_re]
      exact mul_pos (hw_pos k₀) hηU
    have hle_sum : (fourierL1 (F k₀) η).re ≤ (fourierL1 fsum η).re := by
      rw [← hsum_re.tsum_eq]
      exact hsum_re.summable.le_tsum k₀ (fun j _ => hterm_nonneg j)
    intro hzero
    have hre0 : (fourierL1 fsum η).re = 0 := by simp [hzero]
    linarith
  have htop : closedIdealGenerated fsum = ⊤ := hV2 fsum hfsum_ne
  have hle : (⊤ : Submodule ℂ L1) ≤ I := htop ▸ closedIdealGenerated_le hI hfsum_mem
  exact hI_ne (top_le_iff.mp hle)

/-! ### Section 3: Translation invariance, Bochner integral, and `Version2Ideal ↔ Version2Translate` -/

private theorem translate_ae (τ : ℝ) (f : L1) :
    (translate τ f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => (f : ℝ → ℂ) (x - τ) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume τ)

private theorem norm_translate (τ : ℝ) (f : L1) : ‖translate τ f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_sub_right volume τ)

private theorem translate_zero (f : L1) : translate 0 f = f := by
  apply Lp.ext
  filter_upwards [translate_ae 0 f] with x hx
  simpa using hx

private theorem translate_add (s t : ℝ) (f : L1) :
    translate (s + t) f = translate s (translate t f) := by
  apply Lp.ext
  have hsub := (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae (translate_ae t f)
  filter_upwards [translate_ae (s + t) f, translate_ae s (translate t f), hsub] with x h1 h2 h3
  rw [h1, h2, h3, sub_add_eq_sub_sub, sub_right_comm]

private theorem translate_smul (τ : ℝ) (c : ℂ) (f : L1) :
    translate τ (c • f) = c • translate τ f := by
  apply Lp.ext
  have hsub := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)
  filter_upwards [translate_ae τ (c • f), Lp.coeFn_smul c (translate τ f),
    translate_ae τ f, hsub] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]

private theorem translate_add_fun (τ : ℝ) (f g : L1) :
    translate τ (f + g) = translate τ f + translate τ g := by
  apply Lp.ext
  have hsub := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae (Lp.coeFn_add f g)
  filter_upwards [translate_ae τ (f + g), Lp.coeFn_add (translate τ f) (translate τ g),
    translate_ae τ f, translate_ae τ g, hsub] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]

private noncomputable def translateCLM (τ : ℝ) : L1 →L[ℂ] L1 :=
  LinearMap.mkContinuous
    { toFun := translate τ
      map_add' := translate_add_fun τ
      map_smul' := translate_smul τ }
    1 (fun f => by dsimp; rw [one_mul, norm_translate])

private theorem translate_continuous (f : L1) : Continuous (fun τ : ℝ => translate τ f) := by
  let g : ℝ → C(ℝ, ℝ) := fun τ => ⟨fun x => x - τ, continuous_id.sub continuous_const⟩
  have hg : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry g ?_
    exact continuous_snd.sub continuous_fst
  have hgm : ∀ τ : ℝ, MeasurePreserving (g τ) volume volume := fun τ =>
    measurePreserving_sub_right volume τ
  exact Continuous.compMeasurePreservingLp (continuous_const (y := f)) hg hgm (by simp)

private theorem translate_conv_right (τ : ℝ) (f g : L1) :
    translate τ (conv f g) = conv f (translate τ g) := by
  apply Lp.ext
  have hsub := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae (conv_ae f g)
  filter_upwards [translate_ae τ (conv f g), conv_ae f (translate τ g), hsub] with x h1 h2 h3
  rw [h1, h2, h3]
  change (∫ y : ℝ, (f : ℝ → ℂ) y * (g : ℝ → ℂ) (x - τ - y)) =
    ∫ y : ℝ, (f : ℝ → ℂ) y * (translate τ g : ℝ → ℂ) (x - y)
  refine integral_congr_ae ?_
  have hsub2 := (quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae
    (translate_ae τ g)
  filter_upwards [hsub2] with y hy
  rw [hy, sub_right_comm]

private theorem integrable_smul_translate (f g : L1) :
    Integrable (fun y : ℝ => (g : ℝ → ℂ) y • translate y f) volume := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ => (g : ℝ → ℂ) y • translate y f) volume :=
    (L1.integrable_coeFn g).aestronglyMeasurable.smul
      (translate_continuous f).aestronglyMeasurable
  have hdom : Integrable (fun y : ℝ => ‖(g : ℝ → ℂ) y‖ * ‖f‖) volume :=
    (L1.integrable_coeFn g).norm.mul_const ‖f‖
  refine hdom.mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [norm_smul, norm_translate]

private noncomputable def setIntegralCLM (s : Set ℝ) : L1 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ x in s, (h : ℝ → ℂ) x
      map_add' := fun h₁ h₂ => by
        rw [← integral_add (L1.integrable_coeFn h₁).integrableOn
          (L1.integrable_coeFn h₂).integrableOn]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_add h₁ h₂)] with x hx
        rw [hx, Pi.add_apply]
      map_smul' := fun c h => by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c h)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul] }
    1 (fun h => by
      rw [one_mul, L1.norm_eq_integral_norm h]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral (L1.integrable_coeFn h).norm
          (Eventually.of_forall fun x => norm_nonneg _)))

private theorem conv_eq_integral_translate (f g : L1) :
    conv f g = ∫ y : ℝ, (g : ℝ → ℂ) y • translate y f := by
  let B : L1 := ∫ y : ℝ, (g : ℝ → ℂ) y • translate y f
  apply Lp.ext
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => (L1.integrable_coeFn (conv f g)).integrableOn)
    (fun s _ _ => (L1.integrable_coeFn B).integrableOn) ?_
  intro s _ _
  have hB : (∫ x in s, (B : ℝ → ℂ) x) =
      ∫ y : ℝ, (g : ℝ → ℂ) y * ∫ x in s, (f : ℝ → ℂ) (x - y) := by
    change setIntegralCLM s B = _
    rw [← ContinuousLinearMap.integral_comp_comm (setIntegralCLM s) (integrable_smul_translate f g)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_smul, smul_eq_mul]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae (translate_ae y f))
  rw [hB, conv_comm f g]
  have hA : (∫ x in s, (conv g f : ℝ → ℂ) x) =
      ∫ x in s, ∫ y : ℝ, (g : ℝ → ℂ) y * (f : ℝ → ℂ) (x - y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (conv_ae g f)] with x hx
    rw [hx]
    rfl
  rw [hA]
  have hint_prod : Integrable (fun p : ℝ × ℝ => (g : ℝ → ℂ) p.2 * (f : ℝ → ℂ) (p.1 - p.2))
      ((volume.restrict s).prod volume) := by
    have hfull := (L1.integrable_coeFn g).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn f)
    have hle : ((volume : Measure ℝ).restrict s).prod (volume : Measure ℝ) ≤
        (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    exact hfull.mono_measure hle
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_const_mul]

private noncomputable def approxId (n : ℕ) : L1 :=
  indicatorConstLp 1 (measurableSet_Icc (a := (0 : ℝ)) (b := 1 / (n + 1 : ℝ)))
    (by simp [Real.volume_Icc]) ((n + 1 : ℝ) : ℂ)

private theorem approxId_ae (n : ℕ) :
    (approxId n : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (0 : ℝ) (1 / (n + 1 : ℝ))).indicator (fun _ => ((n + 1 : ℝ) : ℂ)) :=
  indicatorConstLp_coeFn

private theorem tendsto_conv_approxId (f : L1) :
    Tendsto (fun n : ℕ => conv f (approxId n)) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun y : ℝ => translate y f) 0 := (translate_continuous f).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hlen_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have hlen_lt : 1 / (n + 1 : ℝ) < δ := by
    have h1 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
    exact h1.trans_lt hN
  have hint_approx : (∫ y : ℝ, (approxId n : ℝ → ℂ) y) = 1 := by
    rw [integral_congr_ae (approxId_ae n), integral_indicator measurableSet_Icc,
      setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hlen_pos.le, Complex.real_smul]
    have hne : ((n + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp
  have hdiff : conv f (approxId n) - f =
      ∫ y : ℝ, (approxId n : ℝ → ℂ) y • (translate y f - f) := by
    have hf_eq : f = ∫ y : ℝ, (approxId n : ℝ → ℂ) y • f := by
      rw [integral_smul_const, hint_approx, one_smul]
    calc conv f (approxId n) - f
        = (∫ y : ℝ, (approxId n : ℝ → ℂ) y • translate y f) -
            (∫ y : ℝ, (approxId n : ℝ → ℂ) y • f) := by
          rw [conv_eq_integral_translate f (approxId n), ← hf_eq]
      _ = ∫ y : ℝ, ((approxId n : ℝ → ℂ) y • translate y f - (approxId n : ℝ → ℂ) y • f) :=
          (integral_sub (integrable_smul_translate f (approxId n))
            ((L1.integrable_coeFn (approxId n)).smul_const f)).symm
      _ = ∫ y : ℝ, (approxId n : ℝ → ℂ) y • (translate y f - f) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [smul_sub]
  rw [hdiff]
  have hcont_norm : Continuous (fun y : ℝ => (n + 1 : ℝ) * ‖translate y f - f‖) :=
    continuous_const.mul (((translate_continuous f).sub continuous_const).norm)
  have hnorm_le : ‖∫ y : ℝ, (approxId n : ℝ → ℂ) y • (translate y f - f)‖ ≤
      ∫ y in Set.Icc (0 : ℝ) (1 / (n + 1 : ℝ)), ((n + 1 : ℝ) * (ε / 2)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : (∫ y : ℝ, ‖(approxId n : ℝ → ℂ) y • (translate y f - f)‖) =
        ∫ y in Set.Icc (0 : ℝ) (1 / (n + 1 : ℝ)),
          (n + 1 : ℝ) * ‖translate y f - f‖ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [approxId_ae n] with y hy
      rw [hy, norm_smul]
      by_cases hmem : y ∈ Set.Icc (0 : ℝ) (1 / (n + 1 : ℝ))
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero, zero_mul]
    rw [h1]
    refine setIntegral_mono_on hcont_norm.integrableOn_Icc
      (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc ?_
    intro y hy
    have hyd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      exact hy.2.trans_lt hlen_lt
    have htr : ‖translate y f - f‖ < ε / 2 := by
      have := hδ hyd
      rw [translate_zero, dist_eq_norm] at this
      exact this
    exact mul_le_mul_of_nonneg_left htr.le (by positivity)
  have hval : (∫ _y in Set.Icc (0 : ℝ) (1 / (n + 1 : ℝ)), ((n + 1 : ℝ) * (ε / 2))) = ε / 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hlen_pos.le]
    field_simp
  linarith

private theorem closedIdeal_iff_translationInvariant (I : Submodule ℂ L1)
    (hI_closed : IsClosed (I : Set L1)) :
    IsConvIdeal I ↔ ∀ f ∈ I, ∀ τ : ℝ, translate τ f ∈ I := by
  constructor
  · intro hI f hf τ
    have hlim : Tendsto (fun n : ℕ => conv f (translate τ (approxId n))) atTop (𝓝 (translate τ f)) := by
      have h1 : Tendsto (fun n : ℕ => translate τ (conv f (approxId n))) atTop (𝓝 (translate τ f)) :=
        (translateCLM τ).continuous.tendsto f |>.comp (tendsto_conv_approxId f)
      simpa only [translate_conv_right] using h1
    exact hI_closed.mem_of_tendsto hlim
      (Eventually.of_forall fun n => hI f hf (translate τ (approxId n)))
  · intro htr f hf g
    let : NormedAddCommGroup (L1 ⧸ I) := Submodule.Quotient.normedAddCommGroup I
    let : NormedSpace ℂ (L1 ⧸ I) := Submodule.Quotient.normedSpace I ℂ
    let π : L1 →L[ℂ] L1 ⧸ I :=
      LinearMap.mkContinuous I.mkQ 1 (fun h => by rw [one_mul]; exact Submodule.Quotient.norm_mk_le I h)
    have hker : π (conv f g) = 0 := by
      rw [conv_eq_integral_translate f g,
        ← ContinuousLinearMap.integral_comp_comm π (integrable_smul_translate f g)]
      have hzero : ∀ y : ℝ, π ((g : ℝ → ℂ) y • translate y f) = 0 := fun y => by
        change Submodule.Quotient.mk ((g : ℝ → ℂ) y • translate y f) = (0 : L1 ⧸ I)
        rw [Submodule.Quotient.mk_eq_zero]
        exact I.smul_mem _ (htr f hf y)
      simp [hzero]
    exact (Submodule.Quotient.mk_eq_zero I).mp hker

private theorem closedIdealGenerated_eq_closedTranslateSpan (f : L1) :
    closedIdealGenerated f = closedTranslateSpan f := by
  apply le_antisymm
  · have hclosed : IsClosed (closedTranslateSpan f : Set L1) :=
      Submodule.isClosed_topologicalClosure _
    refine closedIdealGenerated_le ⟨hclosed, ?_⟩ ?_
    · rw [closedIdeal_iff_translationInvariant _ hclosed]
      intro h hh τ
      let S := Submodule.span ℂ {g : L1 | ∃ s : ℝ, g = translate s f}
      have hS_inv : ∀ k ∈ S, translate τ k ∈ S := by
        intro k hk
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hk
        · rintro _ ⟨s, rfl⟩
          exact Submodule.subset_span ⟨τ + s, (translate_add τ s f).symm⟩
        · change translateCLM τ 0 ∈ S
          simp
        · intro x y _ _ hx hy
          rw [translate_add_fun]
          exact S.add_mem hx hy
        · intro c x _ hx
          rw [translate_smul]
          exact S.smul_mem c hx
      have hpre : (S : Set L1) ⊆ (translateCLM τ) ⁻¹' (S.topologicalClosure : Set L1) := fun k hk =>
        Submodule.le_topologicalClosure S (hS_inv k hk)
      have hcl : (S.topologicalClosure : Set L1) ⊆
          (translateCLM τ) ⁻¹' (S.topologicalClosure : Set L1) :=
        closure_minimal hpre (S.isClosed_topologicalClosure.preimage (translateCLM τ).continuous)
      exact hcl hh
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, (translate_zero f).symm⟩)
  · have hI := isClosedIdeal_closedIdealGenerated f
    have htr := (closedIdeal_iff_translationInvariant _ hI.1).mp hI.2
    refine Submodule.topologicalClosure_minimal _ ?_ hI.1
    rw [Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    exact htr f (mem_closedIdealGenerated_self f) τ

private theorem version2Ideal_iff_version2Translate : Version2Ideal ↔ Version2Translate := by
  simp only [Version2Ideal, Version2Translate, closedIdealGenerated_eq_closedTranslateSpan]

/-! ### Section 4: Maximal modular ideals = Fourier kernels (`Version1Modular ↔ Version1Fourier`) -/

private theorem exists_fourierL1_eq_one (ξ : ℝ) : ∃ u : L1, fourierL1 u ξ = 1 := by
  let e : ℝ → ℂ := fun x => Complex.exp ((↑(2 * Real.pi * (x * ξ))) * Complex.I)
  have he_cont : Continuous e := by fun_prop
  let g : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator e
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr he_cont.integrableOn_Icc
  let u : L1 := (memLp_one_iff_integrable.mpr hg_int).toLp g
  refine ⟨u, ?_⟩
  simp only [fourierL1, Real.Lp.fourierTransform_apply]
  rw [Real.fourier_congr_ae (MemLp.coeFn_toLp _), Real.fourier_eq']
  have hintegrand : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) • g x) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [g, e, Set.indicator_of_mem hx, smul_eq_mul, ← Complex.exp_add,
        RCLike.inner_apply, conj_trivial]
      have h0 : (↑(-2 * Real.pi * (ξ * x)) * Complex.I) +
          (↑(2 * Real.pi * (x * ξ)) * Complex.I) = 0 := by
        push_cast
        ring
      rw [h0, Complex.exp_zero]
    · simp [g, Set.indicator_of_notMem hx]
  rw [hintegrand, integral_indicator measurableSet_Icc, setIntegral_const]
  simp [Measure.real_def, Real.volume_Icc]

private theorem isMaximalModularIdeal_fourierKernel (ξ : ℝ) :
    IsMaximalModularIdeal (fourierKernel ξ) := by
  obtain ⟨u, hu⟩ := exists_fourierL1_eq_one ξ
  refine ⟨?_, (isClosedIdeal_fourierKernel ξ).2, ⟨u, ?_⟩, ?_⟩
  · intro htop
    have hu_mem : u ∈ fourierKernel ξ := htop ▸ Submodule.mem_top
    rw [mem_fourierKernel_iff, hu] at hu_mem
    exact one_ne_zero hu_mem
  · intro f
    rw [mem_fourierKernel_iff]
    change fourierEvalCLM ξ (conv f u - f) = 0
    rw [map_sub]
    change fourierL1 (conv f u) ξ - fourierL1 f ξ = 0
    rw [fourierL1_conv, hu, mul_one, sub_self]
  · intro J _ hle
    by_cases hEq : J = fourierKernel ξ
    · exact Or.inl hEq
    · right
      have hnotle : ¬ (J ≤ fourierKernel ξ) := fun h => hEq (le_antisymm h hle)
      rw [SetLike.not_le_iff_exists] at hnotle
      obtain ⟨g, hgJ, hgK⟩ := hnotle
      have hcg : fourierL1 g ξ ≠ 0 := hgK
      rw [eq_top_iff]
      intro f _
      let c : ℂ := fourierL1 f ξ / fourierL1 g ξ
      have hdiff : f - c • g ∈ fourierKernel ξ := by
        rw [mem_fourierKernel_iff]
        change fourierEvalCLM ξ (f - c • g) = 0
        rw [map_sub, map_smul, smul_eq_mul]
        change fourierL1 f ξ - c * fourierL1 g ξ = 0
        dsimp [c]
        rw [div_mul_cancel₀ _ hcg, sub_self]
      have h1 : f - c • g ∈ J := hle hdiff
      have h2 : c • g ∈ J := J.smul_mem c hgJ
      simpa using J.add_mem h1 h2

private noncomputable def convPow (w : L1) : ℕ → L1
  | 0 => w
  | n + 1 => conv (convPow w n) w

private theorem norm_convPow_le (w : L1) : ∀ n : ℕ, ‖convPow w n‖ ≤ ‖w‖ ^ (n + 1)
  | 0 => by simp [convPow]
  | n + 1 => by
    simp only [convPow]
    calc ‖conv (convPow w n) w‖ ≤ ‖convPow w n‖ * ‖w‖ := norm_conv_le _ _
      _ ≤ ‖w‖ ^ (n + 1) * ‖w‖ := mul_le_mul_of_nonneg_right (norm_convPow_le w n) (norm_nonneg w)
      _ = ‖w‖ ^ (n + 2) := by ring

private theorem isClosed_of_isMaximalModularIdeal {M : Submodule ℂ L1}
    (hM : IsMaximalModularIdeal M) : IsClosed (M : Set L1) := by
  obtain ⟨hM_ne, hM_ideal, ⟨u, hu⟩, hM_max⟩ := hM
  have hcl_ideal : IsConvIdeal M.topologicalClosure := by
    intro f hf g
    have hpre : (M : Set L1) ⊆ (convCLMRight g) ⁻¹' (M.topologicalClosure : Set L1) := fun h hh =>
      Submodule.le_topologicalClosure M (hM_ideal h hh g)
    have hcl : (M.topologicalClosure : Set L1) ⊆
        (convCLMRight g) ⁻¹' (M.topologicalClosure : Set L1) :=
      closure_minimal hpre (M.isClosed_topologicalClosure.preimage (convCLMRight g).continuous)
    exact hcl hf
  rcases hM_max M.topologicalClosure hcl_ideal (Submodule.le_topologicalClosure M) with hEq | hTop
  · rw [← hEq]
    exact M.isClosed_topologicalClosure
  · exfalso
    have hu_cl : u ∈ closure (M : Set L1) := by
      change u ∈ (M.topologicalClosure : Set L1)
      rw [hTop]
      trivial
    rw [Metric.mem_closure_iff] at hu_cl
    obtain ⟨m, hmM, hm_dist⟩ := hu_cl 1 one_pos
    let w : L1 := u - m
    have hw_lt : ‖w‖ < 1 := by
      simpa [w, dist_eq_norm] using hm_dist
    have hsum_norm : Summable (fun n : ℕ => ‖w‖ ^ (n + 1)) := by
      have hgeom := summable_geometric_of_lt_one (norm_nonneg w) hw_lt
      simpa only [pow_succ] using hgeom.mul_right ‖w‖
    have hsum_w : Summable (convPow w) :=
      Summable.of_norm_bounded hsum_norm (norm_convPow_le w)
    let v : L1 := ∑' n : ℕ, convPow w n
    have hconv_v : conv v w = v - w := by
      have h1 : HasSum (fun n : ℕ => convCLMRight w (convPow w n)) (convCLMRight w v) :=
        (convCLMRight w).hasSum hsum_w.hasSum
      have h2 : conv v w = ∑' n : ℕ, convPow w (n + 1) := h1.tsum_eq.symm
      have h3 : v = convPow w 0 + ∑' n : ℕ, convPow w (n + 1) := hsum_w.tsum_eq_zero_add
      dsimp [convPow] at h3
      rw [h2, eq_sub_iff_add_eq, add_comm]
      exact h3.symm
    have hu_mem : u ∈ M := by
      have h_id : u = m + conv m v - (conv v u - v) := by
        have hvw : v - (u - m) = conv v u - conv m v := by
          have h1 : conv v w = conv v u - conv v m := conv_sub_right v u m
          rw [hconv_v, conv_comm v m] at h1
          exact h1
        calc u = m + (v - (v - (u - m))) := by abel
          _ = m + (v - (conv v u - conv m v)) := by rw [hvw]
          _ = m + conv m v - (conv v u - v) := by abel
      rw [h_id]
      exact M.sub_mem (M.add_mem hmM (hM_ideal m hmM v)) (hu v)
    apply hM_ne
    rw [eq_top_iff]
    intro f _
    have hfu : conv f u ∈ M := by
      rw [conv_comm]
      exact hM_ideal u hu_mem f
    have hsub : conv f u - f ∈ M := hu f
    have : f = conv f u - (conv f u - f) := by abel
    rw [this]
    exact M.sub_mem hfu hsub

private theorem exists_character_of_isMaximalModularIdeal {M : Submodule ℂ L1}
    (hM : IsMaximalModularIdeal M) :
    ∃ χ : L1 →L[ℂ] ℂ, (∀ f g, χ (conv f g) = χ f * χ g) ∧ χ ≠ 0 ∧ ∀ f, χ f = 0 ↔ f ∈ M := by
  have hM_closed : IsClosed (M : Set L1) := isClosed_of_isMaximalModularIdeal hM
  obtain ⟨hM_ne, hM_ideal, ⟨u, hu⟩, hM_max⟩ := hM
  let : NormedAddCommGroup (L1 ⧸ M) := Submodule.Quotient.normedAddCommGroup M
  let : NormedSpace ℂ (L1 ⧸ M) := Submodule.Quotient.normedSpace M ℂ
  let : CompleteSpace (L1 ⧸ M) := Submodule.Quotient.completeSpace M
  let qmulLeft (f : L1) : L1 ⧸ M →ₗ[ℂ] L1 ⧸ M :=
    M.liftQ (M.mkQ.comp (convCLMLeft f).toLinearMap) (fun g hg => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change conv f g ∈ M
      rw [conv_comm]
      exact hM_ideal g hg f)
  let qmulLM : L1 ⧸ M →ₗ[ℂ] L1 ⧸ M →ₗ[ℂ] L1 ⧸ M :=
    M.liftQ
      { toFun := qmulLeft
        map_add' := fun f₁ f₂ => by
          apply LinearMap.ext
          intro x
          refine Submodule.Quotient.induction_on M x fun g => ?_
          simp only [LinearMap.add_apply]
          change Submodule.Quotient.mk (p := M) (conv (f₁ + f₂) g) =
            Submodule.Quotient.mk (p := M) (conv f₁ g) + Submodule.Quotient.mk (p := M) (conv f₂ g)
          rw [conv_add_left]
          rfl
        map_smul' := fun c f => by
          apply LinearMap.ext
          intro x
          refine Submodule.Quotient.induction_on M x fun g => ?_
          simp only [RingHom.id_apply, LinearMap.smul_apply]
          change Submodule.Quotient.mk (p := M) (conv (c • f) g) =
            c • Submodule.Quotient.mk (p := M) (conv f g)
          rw [conv_smul_left]
          rfl }
      (fun f hf => by
        rw [LinearMap.mem_ker]
        apply LinearMap.ext
        intro x
        refine Submodule.Quotient.induction_on M x fun g => ?_
        change Submodule.Quotient.mk (conv f g) = (0 : L1 ⧸ M)
        rw [Submodule.Quotient.mk_eq_zero]
        exact hM_ideal f hf g)
  have hqmul_mk : ∀ f g : L1, qmulLM (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (conv f g) := fun _ _ => rfl
  let qone : L1 ⧸ M := Submodule.Quotient.mk u
  have hqmul_comm : ∀ x y : L1 ⧸ M, qmulLM x y = qmulLM y x := fun x y => by
    refine Submodule.Quotient.induction_on M x fun f => ?_
    refine Submodule.Quotient.induction_on M y fun g => ?_
    rw [hqmul_mk, hqmul_mk, conv_comm]
  have hqmul_assoc : ∀ x y z : L1 ⧸ M, qmulLM (qmulLM x y) z = qmulLM x (qmulLM y z) :=
    fun x y z => by
      refine Submodule.Quotient.induction_on M x fun f => ?_
      refine Submodule.Quotient.induction_on M y fun g => ?_
      refine Submodule.Quotient.induction_on M z fun k => ?_
      simp only [hqmul_mk, conv_assoc]
  have hqmul_one : ∀ x : L1 ⧸ M, qmulLM x qone = x := fun x => by
    refine Submodule.Quotient.induction_on M x fun f => ?_
    change Submodule.Quotient.mk (conv f u) = Submodule.Quotient.mk f
    rw [Submodule.Quotient.eq]
    exact hu f
  have hone_qmul : ∀ x : L1 ⧸ M, qmulLM qone x = x := fun x => by
    rw [hqmul_comm, hqmul_one]
  have hqnorm_mul : ∀ x y : L1 ⧸ M, ‖qmulLM x y‖ ≤ ‖x‖ * ‖y‖ := by
    intro x y
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ_pos : 0 < min 1 (ε / (‖x‖ + ‖y‖ + 1)) :=
      lt_min one_pos (div_pos hε (by positivity))
    set δ := min 1 (ε / (‖x‖ + ‖y‖ + 1))
    obtain ⟨f, rfl, hf⟩ := Submodule.Quotient.norm_mk_lt x hδ_pos
    obtain ⟨g, rfl, hg⟩ := Submodule.Quotient.norm_mk_lt y hδ_pos
    have h1 : ‖qmulLM (Submodule.Quotient.mk f) (Submodule.Quotient.mk g)‖ ≤ ‖f‖ * ‖g‖ :=
      (Submodule.Quotient.norm_mk_le M (conv f g)).trans (norm_conv_le f g)
    have h2 : ‖f‖ * ‖g‖ ≤ (‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ + δ) *
        (‖(Submodule.Quotient.mk g : L1 ⧸ M)‖ + δ) :=
      mul_le_mul hf.le hg.le (norm_nonneg g) (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ * (‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ +
        ‖(Submodule.Quotient.mk g : L1 ⧸ M)‖ + 1) ≤ ε := by
      have hle : δ ≤ ε / (‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ +
          ‖(Submodule.Quotient.mk g : L1 ⧸ M)‖ + 1) := min_le_right _ _
      exact (le_div_iff₀ (by positivity)).mp hle
    have hδsq : δ * δ ≤ δ := by nlinarith
    calc ‖qmulLM (Submodule.Quotient.mk f) (Submodule.Quotient.mk g)‖
        ≤ (‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ + δ) *
            (‖(Submodule.Quotient.mk g : L1 ⧸ M)‖ + δ) := h1.trans h2
      _ = ‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ * ‖(Submodule.Quotient.mk g : L1 ⧸ M)‖ +
          δ * (‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ +
            ‖(Submodule.Quotient.mk g : L1 ⧸ M)‖) + δ * δ := by ring
      _ ≤ ‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ * ‖(Submodule.Quotient.mk g : L1 ⧸ M)‖ +
          δ * (‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ +
            ‖(Submodule.Quotient.mk g : L1 ⧸ M)‖ + 1) := by linarith
      _ ≤ ‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ * ‖(Submodule.Quotient.mk g : L1 ⧸ M)‖ + ε := by
          linarith
  let : CommRing (L1 ⧸ M) :=
    { (inferInstance : AddCommGroup (L1 ⧸ M)) with
      mul := fun x y => qmulLM x y
      one := qone
      mul_assoc := hqmul_assoc
      one_mul := hone_qmul
      mul_one := hqmul_one
      left_distrib := fun x y z => (qmulLM x).map_add y z
      right_distrib := fun x y z => by
        show qmulLM (x + y) z = qmulLM x z + qmulLM y z
        rw [map_add, LinearMap.add_apply]
      zero_mul := fun x => by
        show qmulLM 0 x = 0
        simp
      mul_zero := fun x => by
        show qmulLM x 0 = 0
        simp
      mul_comm := hqmul_comm }
  let : NormedCommRing (L1 ⧸ M) :=
    { (inferInstance : CommRing (L1 ⧸ M)), (inferInstance : NormedAddCommGroup (L1 ⧸ M)) with
      dist_eq := fun x y => by rw [dist_eq_norm, add_comm, ← sub_eq_add_neg, norm_sub_rev]
      norm_mul_le := hqnorm_mul }
  let : Algebra ℂ (L1 ⧸ M) :=
    Algebra.ofModule
      (fun c x y => by
        show qmulLM (c • x) y = c • qmulLM x y
        rw [map_smul, LinearMap.smul_apply])
      (fun c x y => by
        show qmulLM x (c • y) = c • qmulLM x y
        rw [map_smul])
  let : NormedAlgebra ℂ (L1 ⧸ M) :=
    { (inferInstance : Algebra ℂ (L1 ⧸ M)) with
      norm_smul_le := fun c x => (norm_smul c x).le }
  have hone_ne_zero : (1 : L1 ⧸ M) ≠ 0 := by
    intro h0
    have huM : u ∈ M := (Submodule.Quotient.mk_eq_zero M).mp h0
    apply hM_ne
    rw [eq_top_iff]
    intro f _
    have hfu : conv f u ∈ M := by rw [conv_comm]; exact hM_ideal u huM f
    have : f = conv f u - (conv f u - f) := by abel
    rw [this]
    exact M.sub_mem hfu (hu f)
  have hfield : ∀ {a : L1 ⧸ M}, IsUnit a ↔ a ≠ 0 := by
    intro a
    constructor
    · rintro ⟨⟨a, b, hab, _⟩, rfl⟩ h0
      change a = 0 at h0
      rw [h0, zero_mul] at hab
      exact hone_ne_zero hab.symm
    · intro ha_ne
      refine Submodule.Quotient.induction_on M a (fun f hf_ne => ?_) ha_ne
      have hfM : f ∉ M := fun hf => hf_ne ((Submodule.Quotient.mk_eq_zero M).mpr hf)
      let J : Submodule ℂ L1 :=
        { carrier := {g : L1 | ∃ m ∈ M, ∃ h : L1, g = m + conv f h}
          zero_mem' := ⟨0, M.zero_mem, 0, by
            have h0 : conv f 0 = 0 := by simpa using conv_smul_right 0 f 0
            simp [h0]⟩
          add_mem' := by
            rintro _ _ ⟨m₁, hm₁, h₁, rfl⟩ ⟨m₂, hm₂, h₂, rfl⟩
            exact ⟨m₁ + m₂, M.add_mem hm₁ hm₂, h₁ + h₂, by rw [conv_add_right]; abel⟩
          smul_mem' := by
            rintro c _ ⟨m, hm, h, rfl⟩
            exact ⟨c • m, M.smul_mem c hm, c • h, by rw [conv_smul_right, smul_add]⟩ }
      have hJ_ideal : IsConvIdeal J := by
        rintro _ ⟨m, hm, h, rfl⟩ k
        exact ⟨conv m k, hM_ideal m hm k, conv h k, by rw [conv_add_left, conv_assoc]⟩
      have hMJ : M ≤ J := fun m hm =>
        ⟨m, hm, 0, by
          have h0 : conv f 0 = 0 := by simpa using conv_smul_right 0 f 0
          simp [h0]⟩
      have hfJ : f ∈ J := ⟨f - conv f u, by simpa using M.neg_mem (hu f), u, by abel⟩
      have hJ_ne_M : J ≠ M := fun hEq => hfM (hEq ▸ hfJ)
      have hJ_top : J = ⊤ := (hM_max J hJ_ideal hMJ).resolve_left hJ_ne_M
      have huJ : u ∈ J := hJ_top ▸ Submodule.mem_top
      obtain ⟨m, hm, h, huh⟩ := huJ
      have hprod : (Submodule.Quotient.mk f : L1 ⧸ M) * Submodule.Quotient.mk h = 1 := by
        change Submodule.Quotient.mk (conv f h) = Submodule.Quotient.mk u
        rw [Submodule.Quotient.eq]
        have : conv f h - u = -m := by rw [huh]; abel
        rw [this]
        exact M.neg_mem hm
      exact ⟨⟨Submodule.Quotient.mk f, Submodule.Quotient.mk h, hprod, by rw [mul_comm, hprod]⟩,
        rfl⟩
  let e : ℂ ≃ₐ[ℂ] L1 ⧸ M := NormedRing.algEquivComplexOfComplete hfield
  have he_norm : ∀ c : ℂ, ‖e c‖ = ‖c‖ * ‖(1 : L1 ⧸ M)‖ := fun c => by
    change ‖algebraMap ℂ (L1 ⧸ M) c‖ = _
    rw [Algebra.algebraMap_eq_smul_one, norm_smul]
  have h1_pos : (0 : ℝ) < ‖(1 : L1 ⧸ M)‖ := norm_pos_iff.mpr hone_ne_zero
  let χLM : L1 →ₗ[ℂ] ℂ := e.symm.toLinearMap.comp M.mkQ
  let χ : L1 →L[ℂ] ℂ :=
    LinearMap.mkContinuous χLM ‖(1 : L1 ⧸ M)‖⁻¹ (fun f => by
      have h1 : ‖χLM f‖ * ‖(1 : L1 ⧸ M)‖ = ‖(Submodule.Quotient.mk f : L1 ⧸ M)‖ := by
        rw [← he_norm (χLM f)]
        change ‖e (e.symm (Submodule.Quotient.mk f))‖ = _
        rw [e.apply_symm_apply]
      have h2 : ‖χLM f‖ * ‖(1 : L1 ⧸ M)‖ ≤ ‖f‖ := h1.le.trans (Submodule.Quotient.norm_mk_le M f)
      rw [inv_mul_eq_div, le_div_iff₀ h1_pos]
      exact h2)
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro f g
    change e.symm (Submodule.Quotient.mk (conv f g)) =
      e.symm (Submodule.Quotient.mk f) * e.symm (Submodule.Quotient.mk g)
    have : (Submodule.Quotient.mk (conv f g) : L1 ⧸ M) =
        Submodule.Quotient.mk f * Submodule.Quotient.mk g := rfl
    rw [this, map_mul]
  · intro hzero
    have hu1 : χ u = 1 := by
      change e.symm (1 : L1 ⧸ M) = 1
      exact map_one e.symm
    rw [hzero] at hu1
    exact zero_ne_one hu1
  · intro f
    change e.symm (Submodule.Quotient.mk f) = 0 ↔ f ∈ M
    rw [map_eq_zero_iff e.symm e.symm.injective, Submodule.Quotient.mk_eq_zero]

private theorem character_eq_fourierL1 (χ : L1 →L[ℂ] ℂ)
    (hmul : ∀ f g, χ (conv f g) = χ f * χ g) (hne : χ ≠ 0) :
    ∃ ξ : ℝ, ∀ f : L1, χ f = fourierL1 f ξ := by
  have hex : ∃ g₁ : L1, χ g₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨g₁, hg₁⟩ := hex
  let g₀ : L1 := (χ g₁)⁻¹ • g₁
  have hg₀ : χ g₀ = 1 := by
    simp [g₀, map_smul, inv_mul_cancel₀ hg₁]
  let ψ : ℝ → ℂ := fun τ => χ (translate τ g₀)
  have hψ_cont : Continuous ψ := χ.continuous.comp (translate_continuous g₀)
  have hψ_zero : ψ 0 = 1 := by simp [ψ, translate_zero, hg₀]
  have hψ_add : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t := fun s t => by
    calc ψ (s + t) = χ (translate (s + t) g₀) * χ g₀ := by rw [hg₀, mul_one]
      _ = χ (conv (translate (s + t) g₀) g₀) := (hmul _ _).symm
      _ = χ (conv g₀ (translate s (translate t g₀))) := by rw [conv_comm, translate_add]
      _ = χ (translate s (conv g₀ (translate t g₀))) := by rw [translate_conv_right]
      _ = χ (translate s (conv (translate t g₀) g₀)) := by rw [conv_comm g₀]
      _ = χ (conv (translate t g₀) (translate s g₀)) := by rw [translate_conv_right]
      _ = ψ t * ψ s := hmul _ _
      _ = ψ s * ψ t := mul_comm _ _
  have hψ_bdd : ∀ τ : ℝ, ‖ψ τ‖ ≤ ‖χ‖ * ‖g₀‖ := fun τ => by
    calc ‖ψ τ‖ = ‖χ (translate τ g₀)‖ := rfl
      _ ≤ ‖χ‖ * ‖translate τ g₀‖ := χ.le_opNorm _
      _ = ‖χ‖ * ‖g₀‖ := by rw [norm_translate]
  have hψ_pow : ∀ (n : ℕ) (τ : ℝ), ψ ((n : ℝ) * τ) = ψ τ ^ n := by
    intro n τ
    induction n with
    | zero => simp [hψ_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hψ_add, ih, pow_succ]
  have hψ_neg : ∀ τ : ℝ, ψ (-τ) * ψ τ = 1 := fun τ => by
    rw [← hψ_add, neg_add_cancel, hψ_zero]
  have hψ_norm_le_one : ∀ τ : ℝ, ‖ψ τ‖ ≤ 1 := by
    intro τ
    by_contra hgt
    push Not at hgt
    have hlim : Tendsto (fun n : ℕ => ‖ψ τ‖ ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hlim) (‖χ‖ * ‖g₀‖ + 1) |>.exists
    have h1 : ‖ψ ((n : ℝ) * τ)‖ = ‖ψ τ‖ ^ n := by rw [hψ_pow, norm_pow]
    linarith [hψ_bdd ((n : ℝ) * τ)]
  have hψ_norm_one : ∀ τ : ℝ, ‖ψ τ‖ = 1 := fun τ => by
    apply le_antisymm (hψ_norm_le_one τ)
    have h1 : ‖ψ (-τ)‖ * ‖ψ τ‖ = 1 := by
      rw [← norm_mul, hψ_neg, norm_one]
    have h2 : ‖ψ (-τ)‖ ≤ 1 := hψ_norm_le_one (-τ)
    nlinarith [norm_nonneg (ψ τ)]
  have hre_cont : ContinuousAt (fun t : ℝ => (ψ t).re) 0 :=
    (Complex.continuous_re.comp hψ_cont).continuousAt
  rw [Metric.continuousAt_iff] at hre_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hre_cont (1 / 2) (by norm_num)
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hre_ge : ∀ t ∈ Set.Icc (0 : ℝ) δ, (1 / 2 : ℝ) ≤ (ψ t).re := by
    intro t ht
    have hδ_lt : δ < δ₀ := by dsimp [δ]; linarith
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hδ_lt
    have h := hδ₀ hdist
    rw [hψ_zero, Complex.one_re, Real.dist_eq] at h
    linarith [(abs_sub_lt_iff.mp h).2]
  let I : ℂ := ∫ t in (0 : ℝ)..δ, ψ t
  have hI_re_pos : 0 < I.re := by
    have hint : IntervalIntegrable ψ volume 0 δ := hψ_cont.intervalIntegrable 0 δ
    have hI_re : I.re = ∫ t in (0 : ℝ)..δ, (ψ t).re := by
      change Complex.reCLM (∫ t in (0 : ℝ)..δ, ψ t) = _
      exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hI_re]
    have hmono : (∫ _t in (0 : ℝ)..δ, (1 / 2 : ℝ)) ≤ ∫ t in (0 : ℝ)..δ, (ψ t).re := by
      refine intervalIntegral.integral_mono_on hδ_pos.le
        (intervalIntegrable_const) (Complex.continuous_re.comp hψ_cont |>.intervalIntegrable 0 δ)
        (fun t ht => hre_ge t ht)
    have hconst : (∫ _t in (0 : ℝ)..δ, (1 / 2 : ℝ)) = δ / 2 := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hI_ne : I ≠ 0 := fun h0 => by simp [h0] at hI_re_pos
  have hmul_I : ∀ x : ℝ, ψ x * I = ∫ u in x..(x + δ), ψ u := fun x => by
    dsimp [I]
    rw [← intervalIntegral.integral_const_mul]
    have h1 : (∫ t in (0 : ℝ)..δ, ψ x * ψ t) = ∫ t in (0 : ℝ)..δ, ψ (x + t) := by
      refine intervalIntegral.integral_congr fun t _ => (hψ_add x t).symm
    rw [h1]
    have h2 := intervalIntegral.integral_comp_add_left ψ x (a := 0) (b := δ)
    simp only [add_zero] at h2
    exact h2
  let c : ℂ := I⁻¹ * (ψ δ - 1)
  have hderiv_ψ : ∀ x : ℝ, HasDerivAt ψ (c * ψ x) x := by
    intro x
    let F : ℝ → ℂ := fun y => ∫ u in (0 : ℝ)..y, ψ u
    have hF_deriv : ∀ y : ℝ, HasDerivAt F (ψ y) y := fun y =>
      intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 y)
        (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hψ_cont.continuousAt
    have hshift : HasDerivAt (fun y : ℝ => F (y + δ)) (ψ (x + δ)) x := by
      have hadd : HasDerivAt (fun y : ℝ => y + δ) 1 x := (hasDerivAt_id x).add_const δ
      have h1 := HasDerivAt.scomp x (hF_deriv (x + δ)) hadd
      rw [one_smul] at h1
      exact h1
    have hsub : HasDerivAt (fun y : ℝ => F (y + δ) - F y) (ψ (x + δ) - ψ x) x :=
      hshift.sub (hF_deriv x)
    have hF_eq : ∀ y : ℝ, F (y + δ) - F y = ∫ u in y..(y + δ), ψ u := fun y => by
      dsimp [F]
      rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable 0 y) (hψ_cont.intervalIntegrable y (y + δ))]
    have hψ_eq : ψ = fun y : ℝ => I⁻¹ * (F (y + δ) - F y) := by
      ext y
      rw [hF_eq y, ← hmul_I y, ← mul_assoc, mul_comm I⁻¹ (ψ y), mul_assoc,
        inv_mul_cancel₀ hI_ne, mul_one]
    have hderiv2 := hsub.const_mul I⁻¹
    rw [← hψ_eq] at hderiv2
    have hval : I⁻¹ * (ψ (x + δ) - ψ x) = c * ψ x := by
      rw [hψ_add x δ]
      dsimp [c]
      ring
    rwa [hval] at hderiv2
  let G : ℝ → ℂ := fun x => Complex.exp (-c * (x : ℂ)) * ψ x
  have hG_deriv : ∀ x : ℝ, HasDerivAt G 0 x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => -c * (y : ℂ)) (-c) x := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
      simpa [Complex.ofRealCLM_apply] using h1
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp (-c * (y : ℂ)))
        (Complex.exp (-c * (x : ℂ)) * (-c)) x := hlin.cexp
    have hprod := hexp.mul (hderiv_ψ x)
    have hzero : Complex.exp (-c * (x : ℂ)) * (-c) * ψ x +
        Complex.exp (-c * (x : ℂ)) * (c * ψ x) = 0 := by ring
    rwa [hzero] at hprod
  have hG_const : ∀ x : ℝ, G x = 1 := fun x => by
    have h1 := is_const_of_deriv_eq_zero (fun y => (hG_deriv y).differentiableAt)
      (fun y => (hG_deriv y).deriv) x 0
    simpa [G, hψ_zero] using h1
  have hψ_exp : ∀ x : ℝ, ψ x = Complex.exp (c * (x : ℂ)) := fun x => by
    have h1 := hG_const x
    dsimp [G] at h1
    calc ψ x = Complex.exp (c * (x : ℂ)) * (Complex.exp (-c * (x : ℂ)) * ψ x) := by
          rw [← mul_assoc, ← Complex.exp_add]
          have : c * (x : ℂ) + -c * (x : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
      _ = Complex.exp (c * (x : ℂ)) := by rw [h1, mul_one]
  have hc_re : c.re = 0 := by
    have h1 := hψ_norm_one 1
    rw [hψ_exp 1, Complex.ofReal_one, mul_one, Complex.norm_exp] at h1
    exact Real.exp_injective (by simpa using h1)
  let ξ : ℝ := -c.im / (2 * Real.pi)
  have hψ_char : ∀ x : ℝ, ψ x = Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) := fun x => by
    rw [hψ_exp x]
    congr 1
    have hc_eq : c = (c.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hc_re]
    rw [hc_eq, RCLike.inner_apply, conj_trivial]
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hmul_im : -2 * Real.pi * (ξ * x) = c.im * x := by
      dsimp [ξ]
      field_simp
    rw [hmul_im]
    push_cast
    ring
  refine ⟨ξ, fun f => ?_⟩
  calc χ f = χ f * χ g₀ := by rw [hg₀, mul_one]
    _ = χ (conv f g₀) := (hmul f g₀).symm
    _ = χ (conv g₀ f) := by rw [conv_comm]
    _ = χ (∫ y : ℝ, (f : ℝ → ℂ) y • translate y g₀) := by rw [conv_eq_integral_translate g₀ f]
    _ = ∫ y : ℝ, χ ((f : ℝ → ℂ) y • translate y g₀) :=
        (ContinuousLinearMap.integral_comp_comm χ (integrable_smul_translate g₀ f)).symm
    _ = ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * Complex.I) • (f : ℝ → ℂ) y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
        change ψ y * (f : ℝ → ℂ) y = _
        rw [hψ_char y]
    _ = fourierL1 f ξ := by
        simp only [fourierL1, Real.Lp.fourierTransform_apply, Real.fourier_eq']

private theorem isMaximalModularIdeal_iff_exists_fourierKernel (M : Submodule ℂ L1) :
    IsMaximalModularIdeal M ↔ ∃ ξ : ℝ, M = fourierKernel ξ := by
  constructor
  · intro hM
    obtain ⟨χ, hmul, hne, hker⟩ := exists_character_of_isMaximalModularIdeal hM
    obtain ⟨ξ, hξ⟩ := character_eq_fourierL1 χ hmul hne
    refine ⟨ξ, ?_⟩
    ext f
    rw [← hker f, hξ f, mem_fourierKernel_iff]
  · rintro ⟨ξ, rfl⟩
    exact isMaximalModularIdeal_fourierKernel ξ

private theorem version1Modular_iff_version1Fourier : Version1Modular ↔ Version1Fourier := by
  constructor
  · intro hM I hI hI_ne
    obtain ⟨M, hM_max, hIM⟩ := hM I hI hI_ne
    obtain ⟨ξ, rfl⟩ := (isMaximalModularIdeal_iff_exists_fourierKernel M).mp hM_max
    exact ⟨ξ, hIM⟩
  · intro hF I hI hI_ne
    obtain ⟨ξ, hIξ⟩ := hF I hI hI_ne
    exact ⟨fourierKernel ξ, isMaximalModularIdeal_fourierKernel ξ, hIξ⟩

end OMA.S_mo_497589

theorem OMA.solution : type_of% @OMA.S_mo_497589.main := by
  exact ⟨OMA.S_mo_497589.version1Modular_iff_version1Fourier,
    ⟨OMA.S_mo_497589.version1Fourier_imp_version2Ideal,
      OMA.S_mo_497589.version2Ideal_imp_version1Fourier⟩,
    OMA.S_mo_497589.version2Ideal_iff_version2Translate⟩
