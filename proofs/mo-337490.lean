import OMAStatements.S_mo_337490

open MeasureTheory FourierTransform Real Filter
open scoped SchwartzMap ComplexInnerProductSpace Topology Pointwise NNReal ContDiff ENNReal

open OMA.S_mo_337490

section Bridges

private lemma coeFn_toL2 {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    (toL2 g : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => (g x : ℂ) := by
  dsimp [toL2]
  rw [dif_pos hg]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg.toLp g), hg.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2]
  rfl

private lemma toL2_eq_schwartz {g : ℝ → ℝ} {fS : 𝓢(ℝ, ℂ)}
    (h : ∀ x : ℝ, (g x : ℂ) = fS x) :
    MemLp g 2 volume ∧ toL2 g = fS.toLp 2 := by
  have hg_eq : g = fun x : ℝ => (fS x).re := by
    ext x
    have := congr_arg Complex.re (h x)
    simpa using this
  have hg_meas : AEStronglyMeasurable g volume := by
    rw [hg_eq]
    exact Complex.continuous_re.comp_aestronglyMeasurable (fS.memLp 2).1
  have hg2 : MemLp g 2 volume := by
    have hM := Complex.reCLM.comp_memLp (fS.toLp 2)
    have hae : (⇑Complex.reCLM ∘ ⇑(fS.toLp 2)) =ᵐ[volume] g := by
      filter_upwards [fS.coeFn_toLp 2 volume] with x hx
      rw [Function.comp_apply, hx, hg_eq]; rfl
    exact ⟨hg_meas, (eLpNorm_congr_ae hae).symm.trans_lt hM.2⟩
  refine ⟨hg2, ?_⟩
  apply Lp.ext
  filter_upwards [coeFn_toL2 hg2, fS.coeFn_toLp 2 volume] with x hx1 hx2
  rw [hx1, hx2, h x]

private lemma coeFn_fourier_toLp_ae_eq {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    ((Lp.fourierTransformₗᵢ ℝ ℂ (hf2.toLp f) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume]
      (𝓕 f : ℝ → ℂ) := by
  let F : Lp (α := ℝ) ℂ 2 := hf2.toLp f
  let G : Lp (α := ℝ) ℂ 2 := Lp.fourierTransformₗᵢ ℝ ℂ F
  have hG_cont : Continuous (𝓕 f : ℝ → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hG_loc : LocallyIntegrable ((G : ℝ → ℂ) - 𝓕 f) volume :=
    ((Lp.memLp G).locallyIntegrable (by norm_num)).sub hG_cont.locallyIntegrable
  suffices h0 : (G : ℝ → ℂ) - 𝓕 f =ᵐ[volume] 0 by
    filter_upwards [h0] with ξ hξ
    exact sub_eq_zero.mp hξ
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hG_loc fun g hg_sm hg_cpt => ?_
  let ψC : ℝ → ℂ := ⇑Complex.ofRealCLM ∘ g
  have hψ1 : HasCompactSupport ψC := hg_cpt.comp_left rfl
  have hψ2 : ContDiff ℝ ∞ ψC := Complex.ofRealCLM.contDiff.comp hg_sm
  let ψ : 𝓢(ℝ, ℂ) := hψ1.toSchwartzMap hψ2
  have hLHS : ∫ ξ : ℝ, g ξ • (G : ℝ → ℂ) ξ = (Lp.toTemperedDistribution G) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp [ψ, ψC, Complex.real_smul]
  have hTD : (Lp.toTemperedDistribution G) ψ = ∫ x : ℝ, (𝓕 ψ) x * f x := by
    have hGF : (G : 𝓢'(ℝ, ℂ)) = 𝓕 (F : 𝓢'(ℝ, ℂ)) :=
      (Lp.fourier_toTemperedDistribution_eq F).symm
    rw [hGF, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [smul_eq_mul, hx, mul_comm]
  have hRHS : ∫ ξ : ℝ, g ξ • (𝓕 f) ξ = ∫ x : ℝ, (𝓕 ψ) x * f x := by
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
      ext
      simp
    have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
      Real.continuous_fourierChar (L := innerₗ ℝ)
      (show Continuous (fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2) from continuous_inner)
      hf1 (ψ.integrable (μ := volume))
    have h1 : ∫ ξ : ℝ, g ξ • (𝓕 f) ξ = ∫ ξ : ℝ, (𝓕 f ξ) • ψ ξ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp [ψ, ψC, Complex.real_smul, mul_comm]
    have h_eq_f : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f = 𝓕 f := rfl
    rw [h1, ← h_eq_f, hfub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hflip]
    change f x • 𝓕 (ψ : ℝ → ℂ) x = (𝓕 ψ) x * f x
    rw [SchwartzMap.fourier_coe, smul_eq_mul, mul_comm]
  have hi1 : Integrable (fun ξ : ℝ => g ξ • (G : ℝ → ℂ) ξ) volume := by
    have heq : (fun ξ : ℝ => g ξ • (G : ℝ → ℂ) ξ) = fun ξ => ψ ξ * (G : ℝ → ℂ) ξ := by
      ext ξ; simp [ψ, ψC, Complex.real_smul]
    rw [heq]
    exact (ψ.memLp 2).integrable_mul (Lp.memLp G)
  have hi2 : Integrable (fun ξ : ℝ => g ξ • (𝓕 f) ξ) volume := by
    have hbdd : ∀ ξ : ℝ, ‖(𝓕 f) ξ‖ ≤ ∫ x : ℝ, ‖f x‖ := by
      intro ξ
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hm : AEStronglyMeasurable (fun ξ : ℝ => g ξ • (𝓕 f) ξ) volume :=
      (hg_sm.continuous.smul hG_cont).aestronglyMeasurable
    refine (ψ.integrable.norm.const_mul (∫ x : ℝ, ‖f x‖)).mono' hm
      (Filter.Eventually.of_forall fun ξ => ?_)
    have hnorm : |g ξ| = ‖ψ ξ‖ := by
      simp [ψ, ψC, Complex.norm_real]
    rw [norm_smul, Real.norm_eq_abs, hnorm, mul_comm (∫ x : ℝ, ‖f x‖) ‖ψ ξ‖]
    exact mul_le_mul_of_nonneg_left (hbdd ξ) (norm_nonneg _)
  have hsub : ∫ ξ : ℝ, g ξ • ((G : ℝ → ℂ) - 𝓕 f) ξ =
      (∫ ξ : ℝ, g ξ • (G : ℝ → ℂ) ξ) - ∫ ξ : ℝ, g ξ • (𝓕 f) ξ := by
    dsimp only [Pi.sub_apply]
    simp_rw [smul_sub]
    exact integral_sub hi1 hi2
  rw [hsub, hLHS, hTD, hRHS, sub_self]

private lemma coeFn_fourierInv_toLp_ae_eq {h : ℝ → ℂ} (hh1 : Integrable h volume)
    (hh2 : MemLp h 2 volume) :
    (((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hh2.toLp h) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume]
      (𝓕⁻ h : ℝ → ℂ) := by
  let H : Lp (α := ℝ) ℂ 2 := hh2.toLp h
  let G : Lp (α := ℝ) ℂ 2 := (Lp.fourierTransformₗᵢ ℝ ℂ).symm H
  have hG_cont : Continuous (𝓕⁻ h : ℝ → ℂ) := by
    have hcont : Continuous (𝓕 h : ℝ → ℂ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hh1
    have heq : (𝓕⁻ h : ℝ → ℂ) = fun x => 𝓕 h (-x) := by
      ext x; exact Real.fourierInv_eq_fourier_neg h x
    rw [heq]
    exact hcont.comp continuous_neg
  have hG_loc : LocallyIntegrable ((G : ℝ → ℂ) - 𝓕⁻ h) volume :=
    ((Lp.memLp G).locallyIntegrable (by norm_num)).sub hG_cont.locallyIntegrable
  suffices h0 : (G : ℝ → ℂ) - 𝓕⁻ h =ᵐ[volume] 0 by
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hG_loc fun g hg_sm hg_cpt => ?_
  let ψC : ℝ → ℂ := ⇑Complex.ofRealCLM ∘ g
  have hψ1 : HasCompactSupport ψC := hg_cpt.comp_left rfl
  have hψ2 : ContDiff ℝ ∞ ψC := Complex.ofRealCLM.contDiff.comp hg_sm
  let ψ : 𝓢(ℝ, ℂ) := hψ1.toSchwartzMap hψ2
  have hLHS : ∫ x : ℝ, g x • (G : ℝ → ℂ) x = (Lp.toTemperedDistribution G) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [ψ, ψC, Complex.real_smul]
  have hTD : (Lp.toTemperedDistribution G) ψ = ∫ ξ : ℝ, (𝓕⁻ ψ) ξ * h ξ := by
    have hGF : (G : 𝓢'(ℝ, ℂ)) = 𝓕⁻ (H : 𝓢'(ℝ, ℂ)) :=
      (Lp.fourierInv_toTemperedDistribution_eq H).symm
    rw [hGF, TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hh2.coeFn_toLp] with ξ hξ
    rw [smul_eq_mul, hξ, mul_comm]
  have hRHS : ∫ x : ℝ, g x • (𝓕⁻ h) x = ∫ ξ : ℝ, (𝓕⁻ ψ) ξ * h ξ := by
    have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
      ext
      simp
    have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
      Real.continuous_fourierChar (L := -innerₗ ℝ)
      (show Continuous (fun p : ℝ × ℝ => (-innerₗ ℝ) p.1 p.2) from continuous_inner.neg)
      hh1 (ψ.integrable (μ := volume))
    have h1 : ∫ x : ℝ, g x • (𝓕⁻ h) x = ∫ x : ℝ, (𝓕⁻ h x) • ψ x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [ψ, ψC, Complex.real_smul, mul_comm]
    have h_inv_eq : VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) h = 𝓕⁻ h := by
      ext x
      rw [Real.fourierInv_eq h x]
      simp [VectorFourier.fourierIntegral]
    rw [h1, ← h_inv_eq, hfub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have h_inv_ψ : VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ).flip ψ ξ =
        (𝓕⁻ ψ) ξ := by
      rw [hflip, SchwartzMap.fourierInv_coe, Real.fourierInv_eq (ψ : ℝ → ℂ) ξ]
      simp [VectorFourier.fourierIntegral]
    rw [smul_eq_mul, h_inv_ψ, mul_comm]
  have hi1 : Integrable (fun x : ℝ => g x • (G : ℝ → ℂ) x) volume := by
    have heq : (fun x : ℝ => g x • (G : ℝ → ℂ) x) = fun x => ψ x * (G : ℝ → ℂ) x := by
      ext x; simp [ψ, ψC, Complex.real_smul]
    rw [heq]
    exact (ψ.memLp 2).integrable_mul (Lp.memLp G)
  have hi2 : Integrable (fun x : ℝ => g x • (𝓕⁻ h) x) volume := by
    have hbdd : ∀ x : ℝ, ‖(𝓕⁻ h) x‖ ≤ ∫ ξ : ℝ, ‖h ξ‖ := by
      intro x
      rw [Real.fourierInv_eq']
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hm : AEStronglyMeasurable (fun x : ℝ => g x • (𝓕⁻ h) x) volume :=
      (hg_sm.continuous.smul hG_cont).aestronglyMeasurable
    refine (ψ.integrable.norm.const_mul (∫ ξ : ℝ, ‖h ξ‖)).mono' hm
      (Filter.Eventually.of_forall fun x => ?_)
    have hnorm : |g x| = ‖ψ x‖ := by
      simp [ψ, ψC, Complex.norm_real]
    rw [norm_smul, Real.norm_eq_abs, hnorm, mul_comm (∫ ξ : ℝ, ‖h ξ‖) ‖ψ x‖]
    exact mul_le_mul_of_nonneg_left (hbdd x) (norm_nonneg _)
  have hsub : ∫ x : ℝ, g x • ((G : ℝ → ℂ) - 𝓕⁻ h) x =
      (∫ x : ℝ, g x • (G : ℝ → ℂ) x) - ∫ x : ℝ, g x • (𝓕⁻ h) x := by
    dsimp only [Pi.sub_apply]
    simp_rw [smul_sub]
    exact integral_sub hi1 hi2
  rw [hsub, hLHS, hTD, hRHS, sub_self]

private lemma eLpNorm_top_ge_of_continuous_ae_eq {f g : ℝ → ℂ} (hg : Continuous g)
    (hae : f =ᵐ[volume] g) (x₀ : ℝ) :
    ‖g x₀‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top]
  by_contra! hlt
  have hopen : IsOpen {x : ℝ | eLpNormEssSup g volume < ‖g x‖ₑ} :=
    isOpen_lt continuous_const (continuous_enorm.comp hg)
  have hpos : 0 < volume {x : ℝ | eLpNormEssSup g volume < ‖g x‖ₑ} :=
    hopen.measure_pos volume ⟨x₀, hlt⟩
  have hzero : volume {x : ℝ | eLpNormEssSup g volume < ‖g x‖ₑ} = 0 := by
    have hae_nmem : ∀ᵐ x : ℝ ∂volume, ¬ (eLpNormEssSup g volume < ‖g x‖ₑ) := by
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with x hx
      exact not_lt.mpr hx
    simpa only [not_not] using ae_iff.mp hae_nmem
  exact hpos.ne' hzero

private lemma lp_eq_zero_of_eLpNorm_top_eq_zero {F : Lp (α := ℝ) ℂ 2}
    (h : eLpNorm (F : ℝ → ℂ) ⊤ volume = 0) : F = 0 := by
  have hae : (F : ℝ → ℂ) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (Lp.aestronglyMeasurable F) ENNReal.top_ne_zero).mp h
  apply Lp.ext
  exact hae.trans (Lp.coeFn_zero ℂ 2 volume).symm

private lemma memLp_lipschitz_comp {f : ℝ → ℝ} {K : ℝ≥0} (hfK : LipschitzWith K f)
    (hf0 : f 0 = 0) {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    MemLp (f ∘ u) 2 volume := by
  have hm : AEStronglyMeasurable (f ∘ u) volume :=
    hfK.continuous.comp_aestronglyMeasurable hu.1
  refine (hu.norm.const_mul (K : ℝ)).mono' hm (Filter.Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply]
  calc ‖f (u x)‖ = dist (f (u x)) (f 0) := by
        rw [hf0, Real.dist_eq, sub_zero, Real.norm_eq_abs]
    _ ≤ (K : ℝ) * dist (u x) 0 := hfK.dist_le_mul (u x) 0
    _ = (K : ℝ) * ‖u x‖ := by rw [Real.dist_eq, sub_zero, Real.norm_eq_abs]

end Bridges

section DirichletCounterexample

private lemma sin_sum_div_le_nonneg_pi {N : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 8 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  let M : ℕ := Nat.floor (1 / θ)
  have hM_le : (M : ℝ) ≤ 1 / θ := Nat.floor_le (by positivity)
  have hM_lt : 1 / θ < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / θ)
  rcases le_or_gt N M with hNM | hMN
  · calc |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)|
        ≤ ∑ k ∈ Finset.Icc 1 N, |Real.sin ((k : ℝ) * θ) / (k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 N, θ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
          calc |Real.sin ((k : ℝ) * θ)| ≤ |(k : ℝ) * θ| := Real.abs_sin_le_abs
            _ = θ * (k : ℝ) := by rw [abs_of_nonneg (by positivity), mul_comm]
      _ = (N : ℝ) * θ := by simp [Nat.card_Icc]
      _ ≤ (M : ℝ) * θ := by gcongr
      _ ≤ (1 / θ) * θ := by gcongr
      _ = 1 := by field_simp
      _ ≤ 8 := by norm_num
  · have hsplit : ∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * θ) / (k : ℝ)) +
          ∑ k ∈ Finset.Icc (M + 1) N, Real.sin ((k : ℝ) * θ) / (k : ℝ) := by
      have hset : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [hset, Finset.sum_union hdisj]
    have hhead : |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 1 := by
      calc |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * θ) / (k : ℝ)|
          ≤ ∑ k ∈ Finset.Icc 1 M, |Real.sin ((k : ℝ) * θ) / (k : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 M, θ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
            calc |Real.sin ((k : ℝ) * θ)| ≤ |(k : ℝ) * θ| := Real.abs_sin_le_abs
              _ = θ * (k : ℝ) := by rw [abs_of_nonneg (by positivity), mul_comm]
        _ = (M : ℝ) * θ := by simp [Nat.card_Icc]
        _ ≤ (1 / θ) * θ := by gcongr
        _ = 1 := by field_simp
    let D : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, Real.sin ((j : ℝ) * θ)
    have hD_id : ∀ k : ℕ, 2 * Real.sin (θ / 2) * D k =
        Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ) := by
      intro k
      induction k with
      | zero => simp [D]; ring
      | succ k ih =>
        have hsum : D (k + 1) = D k + Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
          dsimp [D]
          have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hset, Finset.sum_insert (by simp), add_comm]
        have hstep : 2 * Real.sin (θ / 2) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
            Real.cos (((k : ℝ) + 1 / 2) * θ) - Real.cos ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) := by
          have ha : (((k : ℝ) + 1 / 2) * θ) = ((k + 1 : ℕ) : ℝ) * θ - θ / 2 := by
            push_cast; ring
          have hb : ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) = ((k + 1 : ℕ) : ℝ) * θ + θ / 2 := by
            push_cast; ring
          rw [ha, hb, Real.cos_sub, Real.cos_add]
          ring
        rw [hsum, mul_add, ih, hstep]
        ring
    have hsin_lb : θ / π ≤ Real.sin (θ / 2) := by
      have h1 := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
      linarith [h1, show (2 / π * (θ / 2) : ℝ) = θ / π by ring]
    have hsin_pos : 0 < Real.sin (θ / 2) := lt_of_lt_of_le (div_pos hθ_pos pi_pos) hsin_lb
    have hD_ub : ∀ k : ℕ, |D k| ≤ π / θ := by
      intro k
      have h2 : |2 * Real.sin (θ / 2) * D k| ≤ 2 := by
        rw [hD_id k]
        calc |Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ)|
            ≤ |Real.cos (θ / 2)| + |Real.cos (((k : ℝ) + 1 / 2) * θ)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          _ = 2 := by norm_num
      rw [abs_mul, abs_of_pos (by linarith)] at h2
      calc |D k| ≤ 1 / Real.sin (θ / 2) := by
            rw [le_div_iff₀ hsin_pos]; linarith
        _ ≤ 1 / (θ / π) := one_div_le_one_div_of_le (div_pos hθ_pos pi_pos) hsin_lb
        _ = π / θ := by rw [one_div_div]
    have hAbel : ∀ n : ℕ, M + 1 ≤ n →
        ∑ k ∈ Finset.Icc (M + 1) n, Real.sin ((k : ℝ) * θ) / (k : ℝ) =
          D n / (n : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
            ∑ k ∈ Finset.Icc (M + 1) (n - 1),
              D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hsin_eq : Real.sin (((M + 1 : ℕ) : ℝ) * θ) = D (M + 1) - D M := by
          dsimp [D]
          have hset : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hset, Finset.sum_insert (by simp)]
          ring
        have hIcc_empty : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by
          ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [Finset.Icc_self, Finset.sum_singleton, hIcc_empty, Finset.sum_empty, hsin_eq]
        ring
      | succ n hn ih =>
        have hn_pos : 1 ≤ n := by omega
        have hset1 : Finset.Icc (M + 1) (n + 1) = insert (n + 1) (Finset.Icc (M + 1) n) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hset2 : Finset.Icc (M + 1) (n + 1 - 1) =
            insert n (Finset.Icc (M + 1) (n - 1)) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hsin_eq : Real.sin (((n + 1 : ℕ) : ℝ) * θ) = D (n + 1) - D n := by
          dsimp [D]
          have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hset, Finset.sum_insert (by simp)]
          ring
        rw [hset1, Finset.sum_insert (by simp), ih, hset2,
          Finset.sum_insert (by simp; omega), hsin_eq]
        push_cast
        ring
    have htele_sum : ∀ n : ℕ, M + 1 ≤ n →
        ∑ k ∈ Finset.Icc (M + 1) (n - 1), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
          1 / ((M + 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hIcc_empty : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by
          ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hIcc_empty, Finset.sum_empty, sub_self]
      | succ n hn ih =>
        have hset : Finset.Icc (M + 1) (n + 1 - 1) =
            insert n (Finset.Icc (M + 1) (n - 1)) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hset, Finset.sum_insert (by simp; omega), ih]
        push_cast
        ring
    have htail : |∑ k ∈ Finset.Icc (M + 1) N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 2 * π := by
      rw [hAbel N hMN]
      have hN0 : 0 < N := Nat.zero_lt_of_lt hMN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      calc |D N / (N : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
              ∑ k ∈ Finset.Icc (M + 1) (N - 1),
                D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
          ≤ |D N / (N : ℝ)| + |D M / ((M + 1 : ℕ) : ℝ)| +
              |∑ k ∈ Finset.Icc (M + 1) (N - 1),
                D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| := by
            calc _ ≤ |D N / (N : ℝ) - D M / ((M + 1 : ℕ) : ℝ)| +
                    |∑ k ∈ Finset.Icc (M + 1) (N - 1),
                      D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| := abs_add_le _ _
              _ ≤ _ := by linarith [abs_sub (D N / (N : ℝ)) (D M / ((M + 1 : ℕ) : ℝ))]
        _ ≤ (π / θ) / (N : ℝ) + (π / θ) / ((M + 1 : ℕ) : ℝ) +
              ∑ k ∈ Finset.Icc (M + 1) (N - 1),
                |D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| := by
            gcongr
            · rw [abs_div, abs_of_pos hN_pos]; exact div_le_div_of_nonneg_right (hD_ub N) hN_pos.le
            · rw [abs_div, abs_of_pos hM1_pos]; exact div_le_div_of_nonneg_right (hD_ub M) hM1_pos.le
            · exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (π / θ) / (N : ℝ) + (π / θ) / ((M + 1 : ℕ) : ℝ) +
              ∑ k ∈ Finset.Icc (M + 1) (N - 1),
                (π / θ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            gcongr with k hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by
              have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
              positivity
            have hdiff_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
              linarith [one_div_le_one_div_of_le hk_pos this]
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hD_ub k) hdiff_nn
        _ = (π / θ) * (1 / (N : ℝ) + 1 / ((M + 1 : ℕ) : ℝ) +
              (1 / ((M + 1 : ℕ) : ℝ) - 1 / (N : ℝ))) := by
            rw [← Finset.mul_sum, htele_sum N hMN]
            ring
        _ = (2 * π) / (((M + 1 : ℕ) : ℝ) * θ) := by ring
        _ ≤ (2 * π) / 1 := by
            have h1 : 1 ≤ ((M + 1 : ℕ) : ℝ) * θ := by
              have hlt' : 1 / θ < ((M + 1 : ℕ) : ℝ) := by push_cast; exact hM_lt
              have := mul_lt_mul_of_pos_right hlt' hθ_pos
              rw [one_div_mul_cancel hθ_pos.ne'] at this
              exact this.le
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h1
        _ = 2 * π := by ring
    calc |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)|
        ≤ |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * θ) / (k : ℝ)| +
            |∑ k ∈ Finset.Icc (M + 1) N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ 1 + 2 * π := add_le_add hhead htail
      _ ≤ 8 := by linarith [pi_lt_d2]

private lemma sin_sum_div_le (N : ℕ) (θ : ℝ) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 8 := by
  let m : ℤ := Int.floor (θ / (2 * π))
  let θ₁ : ℝ := θ - (m : ℝ) * (2 * π)
  have hθ₁_0 : 0 ≤ θ₁ := by
    have hle : (m : ℝ) ≤ θ / (2 * π) := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 * π)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    dsimp [θ₁]; linarith
  have hθ₁_lt : θ₁ < 2 * π := by
    have hlt : θ / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < 2 * π)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    dsimp [θ₁]; linarith
  have hsin_eq : ∀ k : ℕ, Real.sin ((k : ℝ) * θ) = Real.sin ((k : ℝ) * θ₁) := by
    intro k
    have heq : (k : ℝ) * θ = (k : ℝ) * θ₁ + (((k : ℤ) * m : ℤ) : ℝ) * (2 * π) := by
      dsimp [θ₁]; push_cast; ring
    rw [heq, Real.sin_add_int_mul_two_pi]
  simp_rw [hsin_eq]
  rcases le_or_gt θ₁ π with hle | hgt
  · exact sin_sum_div_le_nonneg_pi hθ₁_0 hle
  · let θ₂ : ℝ := 2 * π - θ₁
    have hθ₂_0 : 0 ≤ θ₂ := by dsimp [θ₂]; linarith
    have hθ₂_pi : θ₂ ≤ π := by dsimp [θ₂]; linarith
    have hsin_neg : ∀ k : ℕ, Real.sin ((k : ℝ) * θ₁) = -Real.sin ((k : ℝ) * θ₂) := by
      intro k
      have heq : (k : ℝ) * θ₁ = -(k : ℝ) * θ₂ + ((k : ℤ) : ℝ) * (2 * π) := by
        dsimp [θ₂]; push_cast; ring
      rw [heq, Real.sin_add_int_mul_two_pi, neg_mul, Real.sin_neg]
    simp_rw [hsin_neg, neg_div, Finset.sum_neg_distrib, abs_neg]
    exact sin_sum_div_le_nonneg_pi hθ₂_0 hθ₂_pi

private lemma harmonic_sum_unbounded (B : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ B < ∑ k ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (k : ℝ) := by
  have hpow : ∀ m : ℕ, ((m : ℝ) / 2) ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hset : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
          Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]
        have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m))
          (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      have htail : (1 / 2 : ℝ) ≤
          ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (k : ℝ) := by
        have hle : ∀ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ),
            (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
          intro k hk
          have hk_le : k ≤ 2 ^ (m + 1) := (Finset.mem_Icc.mp hk).2
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
            positivity
          exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast hk_le)
        calc (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
              push_cast; rw [pow_succ]; field_simp
          _ = ∑ _k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ),
                (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have hcard : 2 ^ (m + 1) + 1 - (2 ^ m + 1) = 2 ^ m := by
                rw [pow_succ]; omega
              rw [hcard]
          _ ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum hle
      rw [hset, Finset.sum_union hdisj]
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * max B 0)
  refine ⟨2 ^ m, Nat.one_le_pow _ _ (by norm_num), ?_⟩
  have h1 : B < (m : ℝ) / 2 := by
    have : max B 0 < (m : ℝ) / 2 := by linarith
    exact lt_of_le_of_lt (le_max_left _ _) this
  exact h1.trans_le (hpow m)

private noncomputable def gaussianKern (ε ξ : ℝ) : ℝ :=
  (√ε)⁻¹ * Real.exp (-π / ε * ξ ^ 2)

private lemma gaussianKern_pos {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) : 0 < gaussianKern ε ξ := by
  dsimp [gaussianKern]
  positivity

private lemma gaussianKern_continuous (ε : ℝ) : Continuous (gaussianKern ε) := by
  unfold gaussianKern; fun_prop

private lemma gaussianKern_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussianKern ε) volume := by
  unfold gaussianKern
  have h_eq : (fun ξ : ℝ => (√ε)⁻¹ * Real.exp (-π / ε * ξ ^ 2)) =
      fun ξ => (√ε)⁻¹ * Real.exp (-(π / ε) * ξ ^ 2) := by
    ext ξ; ring
  rw [h_eq]
  exact (integrable_exp_neg_mul_sq (div_pos pi_pos hε)).const_mul _

private lemma gaussianKern_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ ξ : ℝ, gaussianKern ε ξ = 1 := by
  dsimp [gaussianKern]
  rw [integral_const_mul, show (fun ξ : ℝ => Real.exp (-π / ε * ξ ^ 2)) =
      fun ξ => Real.exp (-(π / ε) * ξ ^ 2) by ext ξ; ring, integral_gaussian]
  have heq : π / (π / ε) = ε := by field_simp
  rw [heq, inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne']

private lemma gaussianKern_tail_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∫ ξ in {ξ : ℝ | δ ≤ |ξ|}, gaussianKern ε ξ ≤ √2 * Real.exp (-π * δ ^ 2 / (2 * ε)) := by
  have hle : ∀ ξ ∈ {ξ : ℝ | δ ≤ |ξ|},
      gaussianKern ε ξ ≤ (√2 * Real.exp (-π * δ ^ 2 / (2 * ε))) * gaussianKern (2 * ε) ξ := by
    intro ξ hξ
    have hsq' : δ ^ 2 ≤ ξ ^ 2 := by
      calc δ ^ 2 ≤ |ξ| ^ 2 := pow_le_pow_left₀ hδ.le hξ 2
        _ = ξ ^ 2 := sq_abs ξ
    have hexp : Real.exp (-π / ε * ξ ^ 2) ≤
        Real.exp (-π * δ ^ 2 / (2 * ε)) * Real.exp (-π / (2 * ε) * ξ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -π / ε * ξ ^ 2 = -π * ξ ^ 2 / (2 * ε) + (-π / (2 * ε) * ξ ^ 2) := by
        field_simp; ring
      have h2 : -π * ξ ^ 2 / (2 * ε) ≤ -π * δ ^ 2 / (2 * ε) := by
        have h_le : π * δ ^ 2 / (2 * ε) ≤ π * ξ ^ 2 / (2 * ε) := by gcongr
        linarith [h_le, show -π * ξ ^ 2 / (2 * ε) = -(π * ξ ^ 2 / (2 * ε)) by ring,
          show -π * δ ^ 2 / (2 * ε) = -(π * δ ^ 2 / (2 * ε)) by ring]
      linarith
    have hsqrt : (√ε)⁻¹ = √2 * (√(2 * ε))⁻¹ := by
      rw [Real.sqrt_mul zero_le_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    dsimp [gaussianKern]
    rw [hsqrt]
    calc √2 * (√(2 * ε))⁻¹ * Real.exp (-π / ε * ξ ^ 2)
        ≤ √2 * (√(2 * ε))⁻¹ * (Real.exp (-π * δ ^ 2 / (2 * ε)) * Real.exp (-π / (2 * ε) * ξ ^ 2)) := by
          gcongr
      _ = √2 * Real.exp (-π * δ ^ 2 / (2 * ε)) * ((√(2 * ε))⁻¹ * Real.exp (-π / (2 * ε) * ξ ^ 2)) := by
          ring
  have hint_g2 : Integrable (gaussianKern (2 * ε)) volume := gaussianKern_integrable (by positivity)
  have hint_rhs : IntegrableOn (fun ξ => (√2 * Real.exp (-π * δ ^ 2 / (2 * ε))) * gaussianKern (2 * ε) ξ)
      {ξ : ℝ | δ ≤ |ξ|} volume := (hint_g2.const_mul _).integrableOn
  calc ∫ ξ in {ξ : ℝ | δ ≤ |ξ|}, gaussianKern ε ξ
      ≤ ∫ ξ in {ξ : ℝ | δ ≤ |ξ|},
          (√2 * Real.exp (-π * δ ^ 2 / (2 * ε))) * gaussianKern (2 * ε) ξ :=
        setIntegral_mono_on (gaussianKern_integrable hε).integrableOn hint_rhs
          (measurableSet_le measurable_const continuous_abs.measurable) hle
    _ = (√2 * Real.exp (-π * δ ^ 2 / (2 * ε))) * ∫ ξ in {ξ : ℝ | δ ≤ |ξ|}, gaussianKern (2 * ε) ξ :=
        integral_const_mul _ _
    _ ≤ (√2 * Real.exp (-π * δ ^ 2 / (2 * ε))) * ∫ ξ : ℝ, gaussianKern (2 * ε) ξ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint_g2 (Filter.Eventually.of_forall fun _ =>
            (gaussianKern_pos (by positivity) _).le))
          (by positivity)
    _ = √2 * Real.exp (-π * δ ^ 2 / (2 * ε)) := by
        rw [gaussianKern_integral (by positivity), mul_one]

private lemma integrable_one_add_sq_mul_gaussianKern_sq {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    Integrable (fun ξ : ℝ => (1 + |ξ| ^ 2) * (gaussianKern ε (ξ - r)) ^ 2) volume := by
  let b : ℝ := 2 * π / ε
  have hb : 0 < b := by positivity
  have h1 : Integrable (fun η : ℝ =>
      ε⁻¹ * ((1 + 2 * r ^ 2) * Real.exp (-b * η ^ 2) +
        (4 / b) * Real.exp (-(b / 2) * η ^ 2))) volume := by
    exact ((integrable_exp_neg_mul_sq hb).const_mul _ |>.add
      ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)).const_mul _
  have h2 : Integrable (fun η : ℝ => (1 + |η + r| ^ 2) * (gaussianKern ε η) ^ 2) volume := by
    refine h1.mono' (by dsimp [gaussianKern]; fun_prop) (Filter.Eventually.of_forall fun η => ?_)
    have hnn : 0 ≤ (1 + |η + r| ^ 2) * (gaussianKern ε η) ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hsq_k : (gaussianKern ε η) ^ 2 = ε⁻¹ * Real.exp (-b * η ^ 2) := by
      dsimp [gaussianKern, b]
      rw [mul_pow, inv_pow, Real.sq_sqrt hε.le, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hpoly : 1 + |η + r| ^ 2 ≤ (1 + 2 * r ^ 2) + 2 * η ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (η - r)]
    have hexp_eta : 2 * η ^ 2 * Real.exp (-b * η ^ 2) ≤ (4 / b) * Real.exp (-(b / 2) * η ^ 2) := by
      have h_le_exp : b / 2 * η ^ 2 ≤ Real.exp (b / 2 * η ^ 2) := by
        linarith [Real.add_one_le_exp (b / 2 * η ^ 2)]
      have hmul := mul_le_mul_of_nonneg_right h_le_exp (Real.exp_pos (-b * η ^ 2)).le
      have hexp_eq : Real.exp (b / 2 * η ^ 2) * Real.exp (-b * η ^ 2) = Real.exp (-(b / 2) * η ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq] at hmul
      calc 2 * η ^ 2 * Real.exp (-b * η ^ 2) = (4 / b) * (b / 2 * η ^ 2 * Real.exp (-b * η ^ 2)) := by
            field_simp; ring
        _ ≤ (4 / b) * Real.exp (-(b / 2) * η ^ 2) := by gcongr
    rw [hsq_k]
    calc (1 + |η + r| ^ 2) * (ε⁻¹ * Real.exp (-b * η ^ 2))
        ≤ ((1 + 2 * r ^ 2) + 2 * η ^ 2) * (ε⁻¹ * Real.exp (-b * η ^ 2)) := by gcongr
      _ = ε⁻¹ * ((1 + 2 * r ^ 2) * Real.exp (-b * η ^ 2) + 2 * η ^ 2 * Real.exp (-b * η ^ 2)) := by ring
      _ ≤ ε⁻¹ * ((1 + 2 * r ^ 2) * Real.exp (-b * η ^ 2) + (4 / b) * Real.exp (-(b / 2) * η ^ 2)) := by
          gcongr
  have heq : (fun η : ℝ => (1 + |η + r| ^ 2) * (gaussianKern ε η) ^ 2) =
      (fun ξ : ℝ => (1 + |ξ| ^ 2) * (gaussianKern ε (ξ - r)) ^ 2) ∘ (· + r) := by
    ext η; simp
  rw [heq] at h2
  exact ((measurePreserving_add_right volume r).integrable_comp_emb
    (measurableEmbedding_addRight r)).mp h2

private noncomputable def uN (ξ₀ δ ε : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-π * ε * x ^ 2) * Real.sin (2 * π * ξ₀ * x) *
    ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * π * (k : ℝ) * δ * x) / (k : ℝ)

private noncomputable def uNHat (ξ₀ δ ε : ℝ) (N : ℕ) (ξ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
    (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
      gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ)))

private noncomputable def gMode (ε r : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2 + 2 * ↑π * (Complex.I * (r : ℂ)) * (x : ℂ))

private lemma gMode_integrable {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    Integrable (gMode ε r) volume := by
  have h2 := integrable_cexp_quadratic (show 0 < ((π : ℂ) * (ε : ℂ)).re by
    simp [pi_pos, hε]) (2 * ↑π * (Complex.I * (r : ℂ))) 0
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp [gMode]
  congr 1
  ring

private lemma fourier_gMode {ε : ℝ} (hε : 0 < ε) (r ξ : ℝ) :
    𝓕 (gMode ε r) ξ = (gaussianKern ε (ξ - r) : ℂ) := by
  have hfg := fourier_gaussian_pi' (show 0 < (ε : ℂ).re by simpa) (Complex.I * (r : ℂ))
  have hval := congr_fun hfg ξ
  have heq_fn : (fun x : ℝ => Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2 +
      2 * ↑π * (Complex.I * (r : ℂ)) * (x : ℂ))) = gMode ε r := rfl
  rw [heq_fn] at hval
  rw [hval]
  have hsqrt : (1 : ℂ) / (ε : ℂ) ^ (1 / 2 : ℂ) = ((√ε)⁻¹ : ℝ) := by
    rw [one_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hε.le, Complex.ofReal_inv]
    congr 1
    rw [Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-↑π / (ε : ℂ) * ((ξ : ℂ) + Complex.I * (Complex.I * (r : ℂ))) ^ 2) =
      (Real.exp (-π / ε * (ξ - r) ^ 2) : ℝ) := by
    have hI : (ξ : ℂ) + Complex.I * (Complex.I * (r : ℂ)) = ((ξ - r : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I]
      push_cast; ring
    rw [hI, Complex.ofReal_exp]
    congr 1
    push_cast; ring
  rw [hsqrt, hexp]
  dsimp [gaussianKern]
  push_cast; ring

private lemma uN_eq_sum_gMode (ξ₀ δ ε : ℝ) (N : ℕ) (x : ℝ) :
    ((uN ξ₀ δ ε N x : ℝ) : ℂ) = (1 / 4 : ℂ) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℂ)) *
      (gMode ε (ξ₀ - (k : ℝ) * δ) x + gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
        gMode ε (ξ₀ + (k : ℝ) * δ) x - gMode ε (-(ξ₀ + (k : ℝ) * δ)) x) := by
  have hsin_prod : ∀ a b : ℝ,
      ((Real.sin a * Real.sin b : ℝ) : ℂ) =
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * ↑(a - b)) + Complex.exp (Complex.I * ↑(-(a - b))) -
          Complex.exp (Complex.I * ↑(a + b)) - Complex.exp (Complex.I * ↑(-(a + b)))) := by
    intro a b
    have hcos_sub : (Real.cos (a - b) - Real.cos (a + b)) = 2 * Real.sin a * Real.sin b := by
      rw [Real.cos_sub, Real.cos_add]; ring
    have hcos_exp : ∀ t : ℝ, ((Real.cos t : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (Complex.I * (-(t : ℂ)))) / 2 := by
      intro t
      have h1 := Complex.exp_mul_I (t : ℂ)
      have h2 := Complex.exp_mul_I (-(t : ℂ))
      rw [Complex.cos_neg, Complex.sin_neg] at h2
      have hsum : Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I) =
          2 * Complex.cos (t : ℂ) := by
        rw [h1, h2]; ring
      rw [mul_comm Complex.I (t : ℂ), mul_comm Complex.I (-(t : ℂ)), hsum]
      push_cast; ring
    have hmul : ((Real.sin a * Real.sin b : ℝ) : ℂ) =
        ((Real.cos (a - b) : ℝ) : ℂ) / 2 - ((Real.cos (a + b) : ℝ) : ℂ) / 2 := by
      have := congr_arg (fun r : ℝ => (r : ℂ)) hcos_sub
      push_cast at this ⊢
      linear_combination -this / 2
    rw [hmul, hcos_exp (a - b), hcos_exp (a + b)]
    push_cast; ring
  dsimp [uN, gMode]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsp := hsin_prod (2 * π * ξ₀ * x) (2 * π * (k : ℝ) * δ * x)
  push_cast at hsp
  have h1 : Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2) *
      (Complex.sin (2 * ↑π * ↑ξ₀ * (x : ℂ)) * Complex.sin (2 * ↑π * (k : ℂ) * ↑δ * (x : ℂ))) =
      (1 / 4 : ℂ) * (Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2 + 2 * ↑π * (Complex.I * ↑(ξ₀ - (k : ℝ) * δ)) * (x : ℂ)) +
        Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2 + 2 * ↑π * (Complex.I * ↑(-(ξ₀ - (k : ℝ) * δ))) * (x : ℂ)) -
        Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2 + 2 * ↑π * (Complex.I * ↑(ξ₀ + (k : ℝ) * δ)) * (x : ℂ)) -
        Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2 + 2 * ↑π * (Complex.I * ↑(-(ξ₀ + (k : ℝ) * δ))) * (x : ℂ))) := by
    have hsp' : Complex.sin (2 * ↑π * ↑ξ₀ * (x : ℂ)) * Complex.sin (2 * ↑π * (k : ℂ) * ↑δ * (x : ℂ)) =
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * (2 * ↑π * ↑ξ₀ * (x : ℂ) - 2 * ↑π * (k : ℂ) * ↑δ * (x : ℂ))) +
          Complex.exp (Complex.I * -(2 * ↑π * ↑ξ₀ * (x : ℂ) - 2 * ↑π * (k : ℝ) * ↑δ * (x : ℂ))) -
          Complex.exp (Complex.I * (2 * ↑π * ↑ξ₀ * (x : ℂ) + 2 * ↑π * (k : ℂ) * ↑δ * (x : ℂ))) -
          Complex.exp (Complex.I * -(2 * ↑π * ↑ξ₀ * (x : ℂ) + 2 * ↑π * (k : ℂ) * ↑δ * (x : ℂ)))) := by
      simpa [← Complex.ofReal_sin] using hsp
    rw [hsp', ← mul_assoc, mul_comm _ (1 / 4 : ℂ), mul_assoc]
    congr 1
    rw [mul_sub, mul_sub, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1
      · congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hmul_c : (Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2) *
      Complex.sin (2 * ↑π * ↑ξ₀ * (x : ℂ)) *
      (Complex.sin (2 * ↑π * (k : ℂ) * ↑δ * (x : ℂ)) / (k : ℂ))) =
      (1 / (k : ℂ)) * (Complex.exp (-↑π * (ε : ℂ) * (x : ℂ) ^ 2) *
        (Complex.sin (2 * ↑π * ↑ξ₀ * (x : ℂ)) * Complex.sin (2 * ↑π * (k : ℂ) * ↑δ * (x : ℂ)))) := by
    ring
  rw [hmul_c, h1]
  push_cast; ring

private lemma uN_integrable {ξ₀ δ ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    Integrable (fun x : ℝ => (uN ξ₀ δ ε N x : ℂ)) volume := by
  have heq : (fun x : ℝ => (uN ξ₀ δ ε N x : ℂ)) = fun x =>
      (1 / 4 : ℂ) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℂ)) *
        (gMode ε (ξ₀ - (k : ℝ) * δ) x + gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
          gMode ε (ξ₀ + (k : ℝ) * δ) x - gMode ε (-(ξ₀ + (k : ℝ) * δ)) x) := by
    ext x; exact uN_eq_sum_gMode ξ₀ δ ε N x
  rw [heq]
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum _ fun k _ => Integrable.const_mul ?_ _
  exact (((gMode_integrable hε _).add (gMode_integrable hε _)).sub
    (gMode_integrable hε _)).sub (gMode_integrable hε _)

private lemma uN_memLp2 {ξ₀ δ ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    MemLp (uN ξ₀ δ ε N) 2 volume := by
  have hcont : Continuous (uN ξ₀ δ ε N) := by
    unfold uN; fun_prop
  have hbdd : ∀ x : ℝ, ‖uN ξ₀ δ ε N x‖ ≤ 8 * Real.exp (-π * ε * x ^ 2) := by
    intro x
    unfold uN
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-π * ε * x ^ 2) * |Real.sin (2 * π * ξ₀ * x)| *
          |∑ k ∈ Finset.Icc 1 N, Real.sin (2 * π * (k : ℝ) * δ * x) / (k : ℝ)|
        ≤ Real.exp (-π * ε * x ^ 2) * 1 * 8 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · have heq : (fun k : ℕ => Real.sin (2 * π * (k : ℝ) * δ * x) / (k : ℝ)) =
                fun k : ℕ => Real.sin ((k : ℝ) * (2 * π * δ * x)) / (k : ℝ) := by
              ext k; ring
            rw [heq]
            exact sin_sum_div_le N (2 * π * δ * x)
      _ = 8 * Real.exp (-π * ε * x ^ 2) := by ring
  have h2 : MemLp (fun x : ℝ => 8 * Real.exp (-π * ε * x ^ 2)) 2 volume := by
    refine memLp_two_iff_integrable_sq (by fun_prop) |>.mpr ?_
    have hexp : (fun x : ℝ => (8 * Real.exp (-π * ε * x ^ 2)) ^ 2) =
        fun x => 64 * Real.exp (-(2 * π * ε) * x ^ 2) := by
      ext x
      rw [mul_pow, ← Real.exp_nat_mul, show (8 : ℝ) ^ 2 = 64 by norm_num,
        show ((2 : ℕ) : ℝ) * (-π * ε * x ^ 2) = -(2 * π * ε) * x ^ 2 by push_cast; ring]
    rw [hexp]
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul 64
  exact h2.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)

private lemma uN_memLpTop (ξ₀ δ : ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    MemLp (uN ξ₀ δ ε N) ⊤ volume ∧ eLpNorm (fun x : ℝ => (uN ξ₀ δ ε N x : ℂ)) ⊤ volume ≤ 8 := by
  have hcont : Continuous (uN ξ₀ δ ε N) := by
    unfold uN; fun_prop
  have hbdd : ∀ x : ℝ, |uN ξ₀ δ ε N x| ≤ 8 := by
    intro x
    unfold uN
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-π * ε * x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ π * ε * x ^ 2 := by positivity
      linarith
    calc Real.exp (-π * ε * x ^ 2) * |Real.sin (2 * π * ξ₀ * x)| *
          |∑ k ∈ Finset.Icc 1 N, Real.sin (2 * π * (k : ℝ) * δ * x) / (k : ℝ)|
        ≤ 1 * 1 * 8 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · have heq : (fun k : ℕ => Real.sin (2 * π * (k : ℝ) * δ * x) / (k : ℝ)) =
                fun k : ℕ => Real.sin ((k : ℝ) * (2 * π * δ * x)) / (k : ℝ) := by
              ext k; ring
            rw [heq]
            exact sin_sum_div_le N (2 * π * δ * x)
      _ = 8 := by ring
  refine ⟨memLp_top_of_bound hcont.aestronglyMeasurable 8 (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hbdd x), ?_⟩
  refine (eLpNorm_le_of_ae_bound (C := 8) (Filter.Eventually.of_forall fun x => ?_)).trans_eq
    (by simp)
  simpa [Complex.norm_real] using hbdd x

private lemma fourier_uN_eq {ξ₀ δ ε : ℝ} (hε : 0 < ε) (N : ℕ) (ξ : ℝ) :
    𝓕 (fun x : ℝ => (uN ξ₀ δ ε N x : ℂ)) ξ = (uNHat ξ₀ δ ε N ξ : ℂ) := by
  have heq : (fun x : ℝ => (uN ξ₀ δ ε N x : ℂ)) = fun x =>
      (1 / 4 : ℂ) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℂ)) *
        (gMode ε (ξ₀ - (k : ℝ) * δ) x + gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
          gMode ε (ξ₀ + (k : ℝ) * δ) x - gMode ε (-(ξ₀ + (k : ℝ) * δ)) x) := by
    ext x; exact uN_eq_sum_gMode ξ₀ δ ε N x
  rw [heq]
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  have hint_mode : ∀ r : ℝ, Integrable (fun x : ℝ =>
      Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε r x) volume := by
    intro r
    refine (gMode_integrable hε r).norm.mono' (by dsimp [gMode]; fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint_k : ∀ k : ℕ, Integrable (fun x : ℝ => (1 / (k : ℂ)) *
      (Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x +
       Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
       Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ + (k : ℝ) * δ) x -
       Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ + (k : ℝ) * δ)) x)) volume := by
    intro k
    exact ((((hint_mode _).add (hint_mode _)).sub (hint_mode _)).sub (hint_mode _)).const_mul _
  have h1 : (fun x : ℝ => Complex.exp (↑(-2 * π * x * ξ) * Complex.I) *
      ((1 / 4 : ℂ) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℂ)) *
        (gMode ε (ξ₀ - (k : ℝ) * δ) x + gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
          gMode ε (ξ₀ + (k : ℝ) * δ) x - gMode ε (-(ξ₀ + (k : ℝ) * δ)) x))) =
      fun x => (1 / 4 : ℂ) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℂ)) *
        (Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x +
         Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
         Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ + (k : ℝ) * δ) x -
         Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ + (k : ℝ) * δ)) x) := by
    ext x
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; ext k; ring
  have hi_sum : ∀ k : ℕ, ∫ x : ℝ, (1 / (k : ℂ)) *
      (Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x +
       Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
       Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ + (k : ℝ) * δ) x -
       Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ + (k : ℝ) * δ)) x) =
      (1 / (k : ℂ)) * ((gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) : ℂ) +
        (gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) : ℂ) -
        (gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) : ℂ) -
        (gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ)) : ℂ)) := by
    intro k
    rw [integral_const_mul]
    congr 1
    have hi1 := hint_mode (ξ₀ - (k : ℝ) * δ)
    have hi2 := hint_mode (-(ξ₀ - (k : ℝ) * δ))
    have hi3 := hint_mode (ξ₀ + (k : ℝ) * δ)
    have hi4 := hint_mode (-(ξ₀ + (k : ℝ) * δ))
    have h_s1 :
        ∫ x : ℝ,
          (Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x +
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ + (k : ℝ) * δ) x -
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ + (k : ℝ) * δ)) x) =
        (∫ x : ℝ,
          Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x +
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ + (k : ℝ) * δ) x) -
        (∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ + (k : ℝ) * δ)) x) :=
      integral_sub ((hi1.add hi2).sub hi3) hi4
    have h_s2 :
        ∫ x : ℝ,
          (Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x +
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x -
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ + (k : ℝ) * δ) x) =
        (∫ x : ℝ,
          Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x +
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x) -
        (∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ + (k : ℝ) * δ) x) :=
      integral_sub (hi1.add hi2) hi3
    have h_s3 :
        ∫ x : ℝ,
          (Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x +
           Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x) =
        (∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (ξ₀ - (k : ℝ) * δ) x) +
        (∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε (-(ξ₀ - (k : ℝ) * δ)) x) :=
      integral_add hi1 hi2
    have hf_val : ∀ r : ℝ, ∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * gMode ε r x =
        (gaussianKern ε (ξ - r) : ℂ) := by
      intro r
      rw [← fourier_gMode hε r ξ, Real.fourier_real_eq_integral_exp_smul]
      simp_rw [smul_eq_mul]
    rw [h_s1, h_s2, h_s3, hf_val, hf_val, hf_val, hf_val]
    simp only [sub_neg_eq_add]
  rw [h1, integral_const_mul, integral_finsetSum (Finset.Icc 1 N) fun k _ => hint_k k]
  simp_rw [hi_sum]
  dsimp [uNHat]
  push_cast
  rfl

private lemma uNHat_real_integrable {ξ₀ δ ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    Integrable (uNHat ξ₀ δ ε N) volume := by
  have hshift : ∀ r : ℝ, Integrable (fun ξ : ℝ => gaussianKern ε (ξ - r)) volume := fun r =>
    ((measurePreserving_sub_right volume r).integrable_comp_emb
      (measurableEmbedding_subRight r)).mpr (gaussianKern_integrable hε)
  have hshift_add : ∀ r : ℝ, Integrable (fun ξ : ℝ => gaussianKern ε (ξ + r)) volume := fun r => by
    simpa only [sub_neg_eq_add] using hshift (-r)
  unfold uNHat
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum _ fun k _ => Integrable.const_mul ?_ _
  exact (((hshift (ξ₀ - (k : ℝ) * δ)).add (hshift_add (ξ₀ - (k : ℝ) * δ))).sub
    (hshift (ξ₀ + (k : ℝ) * δ))).sub (hshift_add (ξ₀ + (k : ℝ) * δ))

private lemma uNHat_integrable {ξ₀ δ ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    Integrable (fun ξ : ℝ => (uNHat ξ₀ δ ε N ξ : ℂ)) volume :=
  (uNHat_real_integrable hε N).ofReal (𝕜 := ℂ)

private lemma uNHat_memLp2 {ξ₀ δ ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    MemLp (fun ξ : ℝ => (uNHat ξ₀ δ ε N ξ : ℂ)) 2 volume := by
  have hshift : ∀ r : ℝ, MemLp (fun ξ : ℝ => gaussianKern ε (ξ - r)) 2 volume := by
    intro r
    have hcont : Continuous (fun ξ : ℝ => gaussianKern ε (ξ - r)) :=
      (gaussianKern_continuous ε).comp (continuous_id.sub continuous_const)
    refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
    have hint : Integrable (fun ξ : ℝ => (1 + |ξ| ^ 2) * (gaussianKern ε (ξ - r)) ^ 2) volume :=
      integrable_one_add_sq_mul_gaussianKern_sq hε r
    refine hint.mono' (by dsimp [gaussianKern]; fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 1 ≤ 1 + |ξ| ^ 2 := by linarith [sq_nonneg |ξ|]
    nlinarith [sq_nonneg (gaussianKern ε (ξ - r))]
  have hshift_add : ∀ r : ℝ, MemLp (fun ξ : ℝ => gaussianKern ε (ξ + r)) 2 volume := fun r => by
    simpa only [sub_neg_eq_add] using hshift (-r)
  have hreal : MemLp (uNHat ξ₀ δ ε N) 2 volume := by
    unfold uNHat
    refine MemLp.const_mul ?_ _
    refine memLp_finsetSum _ fun k _ => MemLp.const_mul ?_ _
    exact (((hshift (ξ₀ - (k : ℝ) * δ)).add (hshift_add (ξ₀ - (k : ℝ) * δ))).sub
      (hshift (ξ₀ + (k : ℝ) * δ))).sub (hshift_add (ξ₀ + (k : ℝ) * δ))
  have hM := Complex.ofRealCLM.comp_memLp (hreal.toLp _)
  have hae : (⇑Complex.ofRealCLM ∘ ⇑(hreal.toLp _)) =ᵐ[volume]
      fun ξ : ℝ => (uNHat ξ₀ δ ε N ξ : ℂ) := by
    filter_upwards [hreal.coeFn_toLp] with ξ hξ
    rw [Function.comp_apply, hξ]; rfl
  exact ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hreal.1,
    (eLpNorm_congr_ae hae).symm.trans_lt hM.2⟩

private lemma uN_inHs {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (ξ₀ δ : ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    InHs s (uN ξ₀ δ ε N) := by
  have hu2 := uN_memLp2 (ξ₀ := ξ₀) (δ := δ) hε N
  refine ⟨hu2, ?_⟩
  have hu1 : Integrable (fun x : ℝ => (uN ξ₀ δ ε N x : ℂ)) volume := uN_integrable hε N
  have hu2c : MemLp (fun x : ℝ => (uN ξ₀ δ ε N x : ℂ)) 2 volume := by
    have hM := Complex.ofRealCLM.comp_memLp (hu2.toLp _)
    have hae : (⇑Complex.ofRealCLM ∘ ⇑(hu2.toLp _)) =ᵐ[volume]
        fun x : ℝ => (uN ξ₀ δ ε N x : ℂ) := by
      filter_upwards [hu2.coeFn_toLp] with x hx
      rw [Function.comp_apply, hx]; rfl
    exact ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hu2.1,
      (eLpNorm_congr_ae hae).symm.trans_lt hM.2⟩
  have htoL2 : toL2 (uN ξ₀ δ ε N) = hu2c.toLp (fun x : ℝ => (uN ξ₀ δ ε N x : ℂ)) := by
    apply Lp.ext
    filter_upwards [coeFn_toL2 hu2, hu2c.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hae : ((Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (uN ξ₀ δ ε N)) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => (uNHat ξ₀ δ ε N ξ : ℂ) := by
    rw [htoL2]
    filter_upwards [coeFn_fourier_toLp_ae_eq hu1 hu2c] with ξ hξ
    rw [hξ, fourier_uN_eq hε N ξ]
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ => (1 + |ξ| ^ 2) ^ s * ‖(Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (uN ξ₀ δ ε N)) : ℝ → ℂ) ξ‖ ^ 2)
      volume := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact ((continuous_const.add (continuous_abs.pow 2)).rpow_const fun _ => Or.inr hs0).aestronglyMeasurable
    · exact (Lp.aestronglyMeasurable _).norm.pow 2
  let bound : ℝ → ℝ := fun ξ =>
    ((Finset.Icc 1 N).card : ℝ) * ∑ k ∈ Finset.Icc 1 N,
      (4 : ℝ) * ((1 + |ξ| ^ 2) * (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) ^ 2 +
        (1 + |ξ| ^ 2) * (gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) ^ 2 +
        (1 + |ξ| ^ 2) * (gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) ^ 2 +
        (1 + |ξ| ^ 2) * (gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ^ 2)
  have hbound_int : Integrable bound volume := by
    have hint_add : ∀ r : ℝ,
        Integrable (fun ξ : ℝ => (1 + |ξ| ^ 2) * (gaussianKern ε (ξ + r)) ^ 2) volume :=
      fun r => by simpa only [sub_neg_eq_add] using integrable_one_add_sq_mul_gaussianKern_sq hε (-r)
    refine Integrable.const_mul (integrable_finsetSum _ fun k _ => Integrable.const_mul ?_ _) _
    exact (((integrable_one_add_sq_mul_gaussianKern_sq hε (ξ₀ - (k : ℝ) * δ)).add
      (hint_add (ξ₀ - (k : ℝ) * δ))).add
      (integrable_one_add_sq_mul_gaussianKern_sq hε (ξ₀ + (k : ℝ) * δ))).add
      (hint_add (ξ₀ + (k : ℝ) * δ))
  refine hbound_int.mono' hmeas ?_
  filter_upwards [hae] with ξ hξ
  have hpow_le : (1 + |ξ| ^ 2) ^ s ≤ 1 + |ξ| ^ 2 := by
    have hge1 : 1 ≤ 1 + |ξ| ^ 2 := by linarith [sq_nonneg |ξ|]
    simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : s ≤ 1)
  have hnn : 0 ≤ (1 + |ξ| ^ 2) ^ s * ‖(Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (uN ξ₀ δ ε N)) : ℝ → ℂ) ξ‖ ^ 2 := by
    positivity
  rw [Real.norm_of_nonneg hnn, hξ, Complex.norm_real, Real.norm_eq_abs, sq_abs (uNHat ξ₀ δ ε N ξ)]
  have hu_sq : (uNHat ξ₀ δ ε N ξ) ^ 2 ≤
      ((Finset.Icc 1 N).card : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        (4 : ℝ) * ((gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) ^ 2 +
          (gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) ^ 2 +
          (gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) ^ 2 +
          (gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ^ 2) := by
    dsimp [uNHat]
    rw [mul_pow]
    have h1 : (1 / 4 : ℝ) ^ 2 ≤ 1 := by norm_num
    have hsum_sq := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N) (f := fun k => (1 / (k : ℝ)) *
      (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
        gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))))
    calc (1 / 4 : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 N, _) ^ 2
        ≤ 1 * (((Finset.Icc 1 N).card : ℝ) * ∑ k ∈ Finset.Icc 1 N, _) := by
          gcongr
      _ = ((Finset.Icc 1 N).card : ℝ) * ∑ k ∈ Finset.Icc 1 N, _ := one_mul _
      _ ≤ ((Finset.Icc 1 N).card : ℝ) * ∑ k ∈ Finset.Icc 1 N,
            (4 : ℝ) * ((gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) ^ 2 +
              (gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) ^ 2 +
              (gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) ^ 2 +
              (gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ^ 2) := by
          gcongr with k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hk_inv : (1 / (k : ℝ)) ^ 2 ≤ 1 := by
            rw [div_pow, one_pow, div_le_one (by positivity)]
            exact one_le_pow₀ hk_ge
          rw [mul_pow]
          calc (1 / (k : ℝ)) ^ 2 * _ ^ 2
              ≤ 1 * _ ^ 2 := by gcongr
            _ = _ ^ 2 := one_mul _
            _ ≤ 4 * _ := by
                have hSOS : 4 * ((gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) ^ 2 +
                      (gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) ^ 2 +
                      (gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) ^ 2 +
                      (gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ^ 2) -
                    (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
                      gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ^ 2 =
                    2 * (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) ^ 2 +
                    2 * (gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ^ 2 +
                    (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) +
                      gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ^ 2 := by
                  ring
                linarith only [hSOS,
                  sq_nonneg (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))),
                  sq_nonneg (gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))),
                  sq_nonneg (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) +
                    gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ)))]
  calc (1 + |ξ| ^ 2) ^ s * (uNHat ξ₀ δ ε N ξ) ^ 2
      ≤ (1 + |ξ| ^ 2) * (uNHat ξ₀ δ ε N ξ) ^ 2 := by gcongr
    _ ≤ (1 + |ξ| ^ 2) * (((Finset.Icc 1 N).card : ℝ) * ∑ k ∈ Finset.Icc 1 N,
          (4 : ℝ) * ((gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) ^ 2 +
            (gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) ^ 2 +
            (gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) ^ 2 +
            (gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ^ 2)) := by gcongr
    _ = bound ξ := by
        dsimp [bound]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring

private lemma disprove_v_eq_u {s ξ₀ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hξ₀ : 0 < ξ₀)
    (C : ℝ) (hC : 0 ≤ C)
    (hLowOrHigh :
      (∀ u : ℝ → ℝ, InHs s u → MemLp u ⊤ volume →
        eLpNorm (lowFreq ξ₀ u) ⊤ volume ≤ ENNReal.ofReal C * eLpNorm (fun x => (u x : ℂ)) ⊤ volume) ∨
      (∀ u : ℝ → ℝ, InHs s u → MemLp u ⊤ volume →
        eLpNorm (highFreq ξ₀ u) ⊤ volume ≤ ENNReal.ofReal C * eLpNorm (fun x => (u x : ℂ)) ⊤ volume)) :
    False := by
  obtain ⟨N, hN1, hharm⟩ := harmonic_sum_unbounded (25 * C)
  let δ : ℝ := ξ₀ / (4 * (N : ℝ))
  have hδ : 0 < δ := by positivity
  let ε : ℝ := π * δ ^ 2 / 8
  have hε : 0 < ε := by positivity
  have htail_eps : √2 * Real.exp (-π * δ ^ 2 / (2 * ε)) ≤ 1 / 10 := by
    have hexp_eq : -π * δ ^ 2 / (2 * ε) = -4 := by
      dsimp [ε]; field_simp; ring
    rw [hexp_eq]
    have hsqrt2 : √2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp4 : Real.exp (-4 : ℝ) < (16 : ℝ) / 625 := by
      have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (5 / 2 : ℝ) ^ 4 < Real.exp 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [Real.exp_neg]
      have h5 : ((625 : ℝ) / 16) < Real.exp 4 := by norm_num at h4; exact h4
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa [div_eq_mul_inv] using h5
    nlinarith [Real.sqrt_nonneg 2, Real.exp_pos (-4 : ℝ)]
  let u := uN ξ₀ δ ε N
  have hu_inHs : InHs s u := uN_inHs hs0 hs1 ξ₀ δ hε N
  have ⟨hu_top, hu_le8⟩ := uN_memLpTop ξ₀ δ hε N
  have hu2 := uN_memLp2 (ξ₀ := ξ₀) (δ := δ) hε N
  have hu1 : Integrable (fun x : ℝ => (u x : ℂ)) volume := uN_integrable hε N
  have hu2c : MemLp (fun x : ℝ => (u x : ℂ)) 2 volume := by
    have hM := Complex.ofRealCLM.comp_memLp (hu2.toLp _)
    have hae : (⇑Complex.ofRealCLM ∘ ⇑(hu2.toLp _)) =ᵐ[volume]
        fun x : ℝ => (u x : ℂ) := by
      filter_upwards [hu2.coeFn_toLp] with x hx
      rw [Function.comp_apply, hx]; rfl
    exact ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hu2.1,
      (eLpNorm_congr_ae hae).symm.trans_lt hM.2⟩
  have htoL2 : toL2 u = hu2c.toLp (fun x : ℝ => (u x : ℂ)) := by
    apply Lp.ext
    filter_upwards [coeFn_toL2 hu2, hu2c.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hF_ae : ((Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => (uNHat ξ₀ δ ε N ξ : ℂ) := by
    rw [htoL2]
    filter_upwards [coeFn_fourier_toLp_ae_eq hu1 hu2c] with ξ hξ
    rw [hξ, fourier_uN_eq hε N ξ]
  have hshift_int_split : ∀ (r : ℝ) (S : Set ℝ) (hS : MeasurableSet S),
      IntegrableOn (fun ξ => gaussianKern ε (ξ - r)) S volume :=
    fun r S _ => (((measurePreserving_sub_right volume r).integrable_comp_emb
      (measurableEmbedding_subRight r)).mpr (gaussianKern_integrable hε)).integrableOn
  have hshift_all_1 : ∀ r : ℝ, ∫ ξ : ℝ, gaussianKern ε (ξ - r) = 1 := by
    intro r
    have heq : ∫ ξ : ℝ, gaussianKern ε (ξ - r) = ∫ η : ℝ, gaussianKern ε η := by
      rw [← setIntegral_univ (f := fun ξ => gaussianKern ε (ξ - r)),
        ← setIntegral_univ (f := gaussianKern ε)]
      exact (measurePreserving_sub_right volume r).setIntegral_preimage_emb
        (measurableEmbedding_subRight r) (gaussianKern ε) Set.univ
    rw [heq, gaussianKern_integral hε]
  have hshift_tail : ∀ r : ℝ, ∫ ξ in {ξ : ℝ | δ ≤ |ξ - r|}, gaussianKern ε (ξ - r) ≤ 1 / 10 := by
    intro r
    have heq : ∫ ξ in {ξ : ℝ | δ ≤ |ξ - r|}, gaussianKern ε (ξ - r) =
        ∫ η in {η : ℝ | δ ≤ |η|}, gaussianKern ε η := by
      have hset : {ξ : ℝ | δ ≤ |ξ - r|} = (· - r) ⁻¹' {η : ℝ | δ ≤ |η|} := rfl
      rw [hset, ← (measurePreserving_sub_right volume r).setIntegral_preimage_emb
        (measurableEmbedding_subRight r) (gaussianKern ε) {η : ℝ | δ ≤ |η|}]
    rw [heq]
    exact (gaussianKern_tail_le hε hδ).trans htail_eps
  have hLowSet : MeasurableSet {ξ : ℝ | |ξ| < ξ₀} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hHighSet : MeasurableSet {ξ : ℝ | ξ₀ ≤ |ξ|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hLowTail : ∀ r : ℝ, |r| ≤ ξ₀ - δ →
      (9 / 10 : ℝ) ≤ (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - r)) ∧
        (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - r)) ≤ (1 / 10 : ℝ) := by
    intro r hr
    have hsub : {ξ : ℝ | ξ₀ ≤ |ξ|} ⊆ {ξ : ℝ | δ ≤ |ξ - r|} := by
      intro ξ hξ
      change ξ₀ ≤ |ξ| at hξ
      change δ ≤ |ξ - r|
      have htri : |ξ| - |r| ≤ |ξ - r| := by
        have h := abs_add_le (ξ - r) r
        rw [sub_add_cancel] at h
        linarith
      linarith
    have hhigh_le : ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - r) ≤ 1 / 10 := by
      refine (setIntegral_mono_set (hshift_int_split r _ (measurableSet_le measurable_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable))
        (Filter.Eventually.of_forall fun ξ => (gaussianKern_pos hε _).le)
        (Filter.Eventually.of_forall hsub)).trans (hshift_tail r)
    have hpart : (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - r)) +
        (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - r)) = 1 := by
      have hcompl : {ξ : ℝ | |ξ| < ξ₀}ᶜ = {ξ : ℝ | ξ₀ ≤ |ξ|} := by
        ext ξ; simp
      have hint_r : Integrable (fun ξ => gaussianKern ε (ξ - r)) volume :=
        integrableOn_univ.mp (hshift_int_split r Set.univ MeasurableSet.univ)
      have hadd := integral_add_compl hLowSet hint_r
      rw [hcompl] at hadd
      exact hadd.trans (hshift_all_1 r)
    have hlow_ge : (9 / 10 : ℝ) ≤ ∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - r) := by
      have h_eq : (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - r)) =
          1 - (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - r)) :=
        eq_sub_of_add_eq hpart
      rw [h_eq]
      exact le_trans (by norm_num) (sub_le_sub_left hhigh_le 1)
    exact ⟨hlow_ge, hhigh_le⟩
  have hHighTail : ∀ r : ℝ, ξ₀ + δ ≤ |r| →
      (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - r)) ≤ (1 / 10 : ℝ) ∧
        (9 / 10 : ℝ) ≤ (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - r)) := by
    intro r hr
    have hsub : {ξ : ℝ | |ξ| < ξ₀} ⊆ {ξ : ℝ | δ ≤ |ξ - r|} := by
      intro ξ hξ
      change |ξ| < ξ₀ at hξ
      change δ ≤ |ξ - r|
      have htri : |r| - |ξ| ≤ |ξ - r| := by
        have := abs_add_le (ξ - r) (-ξ)
        rw [abs_neg] at this
        have heq : ξ - r + -ξ = -r := by ring
        rw [heq, abs_neg] at this
        linarith
      linarith
    have hlow_le : ∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - r) ≤ 1 / 10 := by
      refine (setIntegral_mono_set (hshift_int_split r _ (measurableSet_le measurable_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable))
        (Filter.Eventually.of_forall fun ξ => (gaussianKern_pos hε _).le)
        (Filter.Eventually.of_forall hsub)).trans (hshift_tail r)
    have hpart : (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - r)) +
        (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - r)) = 1 := by
      have hcompl : {ξ : ℝ | |ξ| < ξ₀}ᶜ = {ξ : ℝ | ξ₀ ≤ |ξ|} := by
        ext ξ; simp
      have hint_r : Integrable (fun ξ => gaussianKern ε (ξ - r)) volume :=
        integrableOn_univ.mp (hshift_int_split r Set.univ MeasurableSet.univ)
      have hadd := integral_add_compl hLowSet hint_r
      rw [hcompl] at hadd
      exact hadd.trans (hshift_all_1 r)
    have hhigh_ge : (9 / 10 : ℝ) ≤ ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - r) := by
      have h_eq : (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - r)) =
          1 - (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - r)) :=
        eq_sub_of_add_eq' hpart
      rw [h_eq]
      exact le_trans (by norm_num) (sub_le_sub_left hlow_le 1)
    exact ⟨hlow_le, hhigh_ge⟩
  have hshift_add_split : ∀ (r : ℝ) (S : Set ℝ) (hS : MeasurableSet S),
      IntegrableOn (fun ξ => gaussianKern ε (ξ + r)) S volume :=
    fun r S hS => by simpa only [sub_neg_eq_add] using hshift_int_split (-r) S hS
  have hproj_norm : ∀ (S : Set ℝ) (hS : MeasurableSet S),
      ‖(𝓕⁻ (S.indicator fun ξ => (uNHat ξ₀ δ ε N ξ : ℂ))) 0‖ₑ ≤
        eLpNorm (freqProj S hS (toL2 u) : Lp (α := ℝ) ℂ 2) ⊤ volume := by
    intro S hS
    let hS_fn : ℝ → ℂ := S.indicator fun ξ => (uNHat ξ₀ δ ε N ξ : ℂ)
    have hh1 : Integrable hS_fn volume := (uNHat_integrable hε N).indicator hS
    have hh2 : MemLp hS_fn 2 volume := (uNHat_memLp2 hε N).indicator hS
    have hLp_eq : (((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u))).indicator hS).toLp
        (S.indicator (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : ℝ → ℂ))) = hh2.toLp hS_fn := by
      apply Lp.ext
      filter_upwards [((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u))).indicator hS).coeFn_toLp,
        hh2.coeFn_toLp, hF_ae] with ξ h1 h2 h3
      rw [h1, h2]
      dsimp [hS_fn]
      by_cases hmem : ξ ∈ S
      · simp [Set.indicator_of_mem hmem, h3]
      · simp [Set.indicator_of_notMem hmem]
    have hae_inv : (freqProj S hS (toL2 u) : ℝ → ℂ) =ᵐ[volume] (𝓕⁻ hS_fn : ℝ → ℂ) := by
      dsimp [freqProj]
      rw [hLp_eq]
      exact coeFn_fourierInv_toLp_ae_eq hh1 hh2
    have hcont : Continuous (𝓕⁻ hS_fn : ℝ → ℂ) := by
      have heq : (𝓕⁻ hS_fn : ℝ → ℂ) = fun x => 𝓕 hS_fn (-x) := by
        ext x; exact Real.fourierInv_eq_fourier_neg hS_fn x
      rw [heq]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner hh1).comp continuous_neg
    exact eLpNorm_top_ge_of_continuous_ae_eq hcont hae_inv 0
  rcases hLowOrHigh with hLow | hHigh
  · have hEst := hLow u hu_inHs hu_top
    have hge : ENNReal.ofReal ((2 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ)) ≤
        eLpNorm (lowFreq ξ₀ u) ⊤ volume := by
      have h0_eq : (𝓕⁻ ({ξ : ℝ | |ξ| < ξ₀}.indicator fun ξ => (uNHat ξ₀ δ ε N ξ : ℂ))) 0 =
          ((∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, uNHat ξ₀ δ ε N ξ : ℝ) : ℂ) := by
        rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, neg_zero]
        simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, smul_eq_mul, one_mul]
        rw [integral_indicator hLowSet]
        change ∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, Complex.ofRealCLM (uNHat ξ₀ δ ε N ξ) = _
        rw [Complex.ofRealCLM.integral_comp_comm ((uNHat_real_integrable hε N).integrableOn)]
        rfl
      have hval_ge : (2 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ≤
          ∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, uNHat ξ₀ δ ε N ξ := by
        have hint_low_k : ∀ k ∈ Finset.Icc 1 N, IntegrableOn (fun ξ : ℝ => (1 / (k : ℝ)) *
            (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
              gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))))
            {ξ : ℝ | |ξ| < ξ₀} volume := fun k _ =>
          ((((hshift_int_split (ξ₀ - (k : ℝ) * δ) {ξ : ℝ | |ξ| < ξ₀} hLowSet).add
            (hshift_add_split (ξ₀ - (k : ℝ) * δ) {ξ : ℝ | |ξ| < ξ₀} hLowSet)).sub
            (hshift_int_split (ξ₀ + (k : ℝ) * δ) {ξ : ℝ | |ξ| < ξ₀} hLowSet)).sub
            (hshift_add_split (ξ₀ + (k : ℝ) * δ) {ξ : ℝ | |ξ| < ξ₀} hLowSet)).const_mul _
        dsimp [uNHat]
        rw [integral_const_mul, integral_finsetSum _ hint_low_k]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        have hkδ_lb : δ ≤ (k : ℝ) * δ := le_mul_of_one_le_left hδ.le (by exact_mod_cast hk1)
        have hkδ_ub : (k : ℝ) * δ ≤ ξ₀ / 4 := by
          have hmul : (k : ℝ) * δ ≤ (N : ℝ) * (ξ₀ / (4 * (N : ℝ))) := by gcongr
          refine hmul.trans_eq ?_
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          field_simp
        have hr1 : |ξ₀ - (k : ℝ) * δ| ≤ ξ₀ - δ := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hr1n : |-(ξ₀ - (k : ℝ) * δ)| ≤ ξ₀ - δ := by rw [abs_neg]; exact hr1
        have hr2 : ξ₀ + δ ≤ |ξ₀ + (k : ℝ) * δ| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hr2n : ξ₀ + δ ≤ |-(ξ₀ + (k : ℝ) * δ)| := by rw [abs_neg]; exact hr2
        have h_1 := (hLowTail _ hr1).1
        have h_2 : (9 / 10 : ℝ) ≤ ∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) := by
          have h := (hLowTail _ hr1n).1
          simp_rw [sub_neg_eq_add] at h
          exact h
        have h_3 := (hHighTail _ hr2).1
        have h_4 : ∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ)) ≤ 1 / 10 := by
          have h := (hHighTail _ hr2n).1
          simp_rw [sub_neg_eq_add] at h
          exact h
        have hi1 := hshift_int_split (ξ₀ - (k : ℝ) * δ) {ξ : ℝ | |ξ| < ξ₀} hLowSet
        have hi2 := hshift_add_split (ξ₀ - (k : ℝ) * δ) {ξ : ℝ | |ξ| < ξ₀} hLowSet
        have hi3 := hshift_int_split (ξ₀ + (k : ℝ) * δ) {ξ : ℝ | |ξ| < ξ₀} hLowSet
        have hi4 := hshift_add_split (ξ₀ + (k : ℝ) * δ) {ξ : ℝ | |ξ| < ξ₀} hLowSet
        have h_s1 :
            ∫ ξ in {ξ : ℝ | |ξ| < ξ₀},
              (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
                gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) =
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀},
              gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
                gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) -
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) :=
          integral_sub ((hi1.add hi2).sub hi3) hi4
        have h_s2 :
            ∫ ξ in {ξ : ℝ | |ξ| < ξ₀},
              (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
                gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) =
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀},
              gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) -
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) :=
          integral_sub (hi1.add hi2) hi3
        have h_s3 :
            ∫ ξ in {ξ : ℝ | |ξ| < ξ₀},
              (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) =
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) +
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) :=
          integral_add hi1 hi2
        rw [integral_const_mul, h_s1, h_s2, h_s3]
        have hsum_ge : (8 / 5 : ℝ) ≤
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) +
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) -
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) -
            (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) := by
          linarith only [h_1, h_2, h_3, h_4]
        have hk_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
        calc (2 / 5 : ℝ) * (1 / (k : ℝ))
            = (1 / 4 : ℝ) * ((1 / (k : ℝ)) * (8 / 5 : ℝ)) := by ring
          _ ≤ (1 / 4 : ℝ) * ((1 / (k : ℝ)) *
                ((∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) +
                  (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) -
                  (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) -
                  (∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ge hk_nn) (by norm_num)
      have hnorm_ge : ENNReal.ofReal ((2 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ)) ≤
          ‖(𝓕⁻ ({ξ : ℝ | |ξ| < ξ₀}.indicator fun ξ => (uNHat ξ₀ δ ε N ξ : ℂ))) 0‖ₑ := by
        rw [h0_eq, enorm_eq_nnnorm]
        have hnn_eq : ‖((∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, uNHat ξ₀ δ ε N ξ : ℝ) : ℂ)‖₊ =
            ‖∫ ξ in {ξ : ℝ | |ξ| < ξ₀}, uNHat ξ₀ δ ε N ξ‖₊ := by
          ext; exact Complex.norm_real _
        rw [hnn_eq, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by
          have : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith only [this, hval_ge])]
        exact ENNReal.ofReal_le_ofReal hval_ge
      exact hnorm_ge.trans (hproj_norm _ hLowSet)
    have hupper : eLpNorm (lowFreq ξ₀ u) ⊤ volume ≤ ENNReal.ofReal (8 * C) := by
      calc eLpNorm (lowFreq ξ₀ u) ⊤ volume
          ≤ ENNReal.ofReal C * eLpNorm (fun x => (u x : ℂ)) ⊤ volume := hEst
        _ ≤ ENNReal.ofReal C * 8 := by gcongr
        _ = ENNReal.ofReal (8 * C) := by
            rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul hC, mul_comm C 8]
    have hle_real := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 8 * C)).mp (hge.trans hupper)
    linarith only [hharm, hle_real, hC]
  · have hEst := hHigh u hu_inHs hu_top
    have hge : ENNReal.ofReal ((2 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ)) ≤
        eLpNorm (highFreq ξ₀ u) ⊤ volume := by
      have h0_eq : (𝓕⁻ ({ξ : ℝ | ξ₀ ≤ |ξ|}.indicator fun ξ => (uNHat ξ₀ δ ε N ξ : ℂ))) 0 =
          ((∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, uNHat ξ₀ δ ε N ξ : ℝ) : ℂ) := by
        rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, neg_zero]
        simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, smul_eq_mul, one_mul]
        rw [integral_indicator hHighSet]
        change ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, Complex.ofRealCLM (uNHat ξ₀ δ ε N ξ) = _
        rw [Complex.ofRealCLM.integral_comp_comm ((uNHat_real_integrable hε N).integrableOn)]
        rfl
      have hval_le : ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, uNHat ξ₀ δ ε N ξ ≤
          -(2 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) := by
        have hint_high_k : ∀ k ∈ Finset.Icc 1 N, IntegrableOn (fun ξ : ℝ => (1 / (k : ℝ)) *
            (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
              gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))))
            {ξ : ℝ | ξ₀ ≤ |ξ|} volume := fun k _ =>
          ((((hshift_int_split (ξ₀ - (k : ℝ) * δ) {ξ : ℝ | ξ₀ ≤ |ξ|} hHighSet).add
            (hshift_add_split (ξ₀ - (k : ℝ) * δ) {ξ : ℝ | ξ₀ ≤ |ξ|} hHighSet)).sub
            (hshift_int_split (ξ₀ + (k : ℝ) * δ) {ξ : ℝ | ξ₀ ≤ |ξ|} hHighSet)).sub
            (hshift_add_split (ξ₀ + (k : ℝ) * δ) {ξ : ℝ | ξ₀ ≤ |ξ|} hHighSet)).const_mul _
        dsimp [uNHat]
        rw [integral_const_mul, integral_finsetSum _ hint_high_k]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        have hkδ_lb : δ ≤ (k : ℝ) * δ := le_mul_of_one_le_left hδ.le (by exact_mod_cast hk1)
        have hkδ_ub : (k : ℝ) * δ ≤ ξ₀ / 4 := by
          have hmul : (k : ℝ) * δ ≤ (N : ℝ) * (ξ₀ / (4 * (N : ℝ))) := by gcongr
          refine hmul.trans_eq ?_
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          field_simp
        have hr1 : |ξ₀ - (k : ℝ) * δ| ≤ ξ₀ - δ := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hr1n : |-(ξ₀ - (k : ℝ) * δ)| ≤ ξ₀ - δ := by rw [abs_neg]; exact hr1
        have hr2 : ξ₀ + δ ≤ |ξ₀ + (k : ℝ) * δ| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hr2n : ξ₀ + δ ≤ |-(ξ₀ + (k : ℝ) * δ)| := by rw [abs_neg]; exact hr2
        have h_1 := (hLowTail _ hr1).2
        have h_2 : ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) ≤ 1 / 10 := by
          have h := (hLowTail _ hr1n).2
          simp_rw [sub_neg_eq_add] at h
          exact h
        have h_3 := (hHighTail _ hr2).2
        have h_4 : (9 / 10 : ℝ) ≤ ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ)) := by
          have h := (hHighTail _ hr2n).2
          simp_rw [sub_neg_eq_add] at h
          exact h
        have hi1 := hshift_int_split (ξ₀ - (k : ℝ) * δ) {ξ : ℝ | ξ₀ ≤ |ξ|} hHighSet
        have hi2 := hshift_add_split (ξ₀ - (k : ℝ) * δ) {ξ : ℝ | ξ₀ ≤ |ξ|} hHighSet
        have hi3 := hshift_int_split (ξ₀ + (k : ℝ) * δ) {ξ : ℝ | ξ₀ ≤ |ξ|} hHighSet
        have hi4 := hshift_add_split (ξ₀ + (k : ℝ) * δ) {ξ : ℝ | ξ₀ ≤ |ξ|} hHighSet
        have h_s1 :
            ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|},
              (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
                gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ)) - gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) =
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|},
              gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
                gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) -
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) :=
          integral_sub ((hi1.add hi2).sub hi3) hi4
        have h_s2 :
            ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|},
              (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ)) -
                gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) =
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|},
              gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) -
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) :=
          integral_sub (hi1.add hi2) hi3
        have h_s3 :
            ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|},
              (gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ)) + gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) =
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) +
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) :=
          integral_add hi1 hi2
        rw [integral_const_mul, h_s1, h_s2, h_s3]
        have hsum_le :
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) +
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) -
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) -
            (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ))) ≤ -(8 / 5 : ℝ) := by
          linarith only [h_1, h_2, h_3, h_4]
        have hk_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
        calc (1 / 4 : ℝ) * ((1 / (k : ℝ)) *
                ((∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - (ξ₀ - (k : ℝ) * δ))) +
                  (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ + (ξ₀ - (k : ℝ) * δ))) -
                  (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ - (ξ₀ + (k : ℝ) * δ))) -
                  (∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, gaussianKern ε (ξ + (ξ₀ + (k : ℝ) * δ)))))
            ≤ (1 / 4 : ℝ) * ((1 / (k : ℝ)) * -(8 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hk_nn) (by norm_num)
          _ = -(2 / 5 : ℝ) * (1 / (k : ℝ)) := by ring
      have hnorm_ge : ENNReal.ofReal ((2 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ)) ≤
          ‖(𝓕⁻ ({ξ : ℝ | ξ₀ ≤ |ξ|}.indicator fun ξ => (uNHat ξ₀ δ ε N ξ : ℂ))) 0‖ₑ := by
        rw [h0_eq, enorm_eq_nnnorm]
        have hnn_eq : ‖((∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, uNHat ξ₀ δ ε N ξ : ℝ) : ℂ)‖₊ =
            ‖∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, uNHat ξ₀ δ ε N ξ‖₊ := by
          ext; exact Complex.norm_real _
        rw [hnn_eq, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs]
        have hnonpos : ∫ ξ in {ξ : ℝ | ξ₀ ≤ |ξ|}, uNHat ξ₀ δ ε N ξ ≤ 0 := by
          have : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith only [this, hval_le]
        rw [abs_of_nonpos hnonpos]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hval_le])
      exact hnorm_ge.trans (hproj_norm _ hHighSet)
    have hupper : eLpNorm (highFreq ξ₀ u) ⊤ volume ≤ ENNReal.ofReal (8 * C) := by
      calc eLpNorm (highFreq ξ₀ u) ⊤ volume
          ≤ ENNReal.ofReal C * eLpNorm (fun x => (u x : ℂ)) ⊤ volume := hEst
        _ ≤ ENNReal.ofReal C * 8 := by gcongr
        _ = ENNReal.ofReal (8 * C) := by
            rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul hC, mul_comm C 8]
    have hle_real := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 8 * C)).mp (hge.trans hupper)
    linarith only [hharm, hle_real, hC]

end DirichletCounterexample

section BumpBandCounterexample

private lemma fourierInv_hasDerivAt_of_bounded {ξ₀ x₀ : ℝ} (hξ₀ : 0 < ξ₀)
    {h : ℝ → ℂ} (hh1 : Integrable h volume)
    (h_supp : ∀ ξ : ℝ, ξ₀ ≤ |ξ| → h ξ = 0) :
    ∃ d_c : ℂ, HasDerivAt (𝓕⁻ h : ℝ → ℂ) d_c x₀ := by
  have h_inv_ii : ∀ x : ℝ, (𝓕⁻ h : ℝ → ℂ) x =
      ∫ ξ in (-ξ₀)..ξ₀, Complex.exp (2 * ↑π * Complex.I * ↑x * ↑ξ) * h ξ := by
    intro x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
      intervalIntegral.integral_of_le (by linarith)]
    have heq_f : (fun ξ : ℝ => Complex.exp (↑(-2 * π * ξ * (-x)) * Complex.I) • h ξ) =
        fun ξ => Complex.exp (2 * ↑π * Complex.I * ↑x * ↑ξ) * h ξ := by
      ext ξ
      rw [smul_eq_mul]
      congr 2
      push_cast; ring
    rw [heq_f]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
    have hnot : ξ₀ ≤ |ξ| := by
      by_contra hlt
      rw [not_le] at hlt
      exact hξ ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    rw [h_supp ξ hnot, mul_zero]
  let F : ℝ → ℝ → ℂ := fun y ξ => Complex.exp (2 * ↑π * Complex.I * ↑y * ↑ξ) * h ξ
  let F' : ℝ → ℝ → ℂ := fun y ξ =>
    (2 * ↑π * Complex.I * ↑ξ) * Complex.exp (2 * ↑π * Complex.I * ↑y * ↑ξ) * h ξ
  have hcont_exp : ∀ y : ℝ, Continuous fun ξ : ℝ => Complex.exp (2 * ↑π * Complex.I * ↑y * ↑ξ) :=
    fun y => (continuous_const.mul Complex.continuous_ofReal).cexp
  have hm : ∀ y : ℝ, AEStronglyMeasurable (F y) (volume.restrict (Set.uIoc (-ξ₀) ξ₀)) :=
    fun y => (hcont_exp y).aestronglyMeasurable.mul hh1.1.restrict
  have hm' : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc (-ξ₀) ξ₀)) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul
      (hcont_exp x₀)).aestronglyMeasurable.mul hh1.1.restrict
  have hF_int : IntervalIntegrable (F x₀) volume (-ξ₀) ξ₀ := by
    rw [intervalIntegrable_iff]
    refine hh1.norm.integrableOn.mono' (hm x₀) (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [F]
    have heq : 2 * ↑π * Complex.I * ↑x₀ * ↑ξ = ↑(2 * π * x₀ * ξ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hbound_int : IntervalIntegrable (fun ξ : ℝ => 2 * π * ξ₀ * ‖h ξ‖) volume (-ξ₀) ξ₀ :=
    (hh1.norm.const_mul (2 * π * ξ₀)).intervalIntegrable
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := -ξ₀) (b := ξ₀) (μ := volume) (x₀ := x₀) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hm) hF_int hm'
    (Filter.Eventually.of_forall fun ξ hξ y _ => by
      have hξ_mem : ξ ∈ Set.Icc (-ξ₀) ξ₀ := by
        rw [Set.uIoc_of_le (by linarith)] at hξ
        exact ⟨hξ.1.le, hξ.2⟩
      dsimp only [F']
      have heq : 2 * ↑π * Complex.I * ↑y * ↑ξ = ↑(2 * π * y * ξ) * Complex.I := by
        push_cast; ring
      simp only [norm_mul, heq, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos pi_pos]
      have hle : |ξ| ≤ ξ₀ := abs_le.mpr hξ_mem
      have h2pi : 0 ≤ 2 * π := by positivity
      calc 2 * π * |ξ| * ‖h ξ‖ ≤ 2 * π * ξ₀ * ‖h ξ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h2pi) (norm_nonneg _))
    hbound_int
    (Filter.Eventually.of_forall fun ξ _ y _ => by
      dsimp only [F, F']
      have harg : HasDerivAt (fun z : ℝ => (2 * ↑π * Complex.I * ↑ξ) * (z : ℂ))
          (2 * ↑π * Complex.I * ↑ξ) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul
          (2 * ↑π * Complex.I * ↑ξ)
      have hexp := (Complex.hasDerivAt_exp _).scomp y harg
      have heq_f : (fun z : ℝ => Complex.exp (2 * ↑π * Complex.I * ↑z * ↑ξ) * h ξ) =
          fun z : ℝ => Complex.exp ((2 * ↑π * Complex.I * ↑ξ) * (z : ℂ)) * h ξ := by
        ext z; congr 2; ring
      rw [heq_f]
      refine (hexp.mul_const (h ξ)).congr_deriv ?_
      rw [smul_eq_mul]; ring)
  have heq_fun : (fun y => ∫ ξ in (-ξ₀)..ξ₀, F y ξ) = (𝓕⁻ h : ℝ → ℂ) := by
    ext y; exact (h_inv_ii y).symm
  rw [heq_fun] at hd
  exact ⟨_, hd.2⟩

private lemma no_abs_deriv_at_zero_crossing {u : ℝ → ℝ} {x₀ u'₀ : ℝ} {d_c : ℂ}
    (hx₀_zero : u x₀ = 0) (hu_deriv : HasDerivAt u u'₀ x₀) (hu'_neg : u'₀ < 0)
    (hd_c : HasDerivAt (fun x : ℝ => ((|u x| : ℝ) : ℂ)) d_c x₀) : False := by
  have htend_abs : Tendsto (fun t : ℝ => (|u t| - |u x₀|) / (t - x₀)) (𝓝[≠] x₀) (𝓝 d_c.re) := by
    have ht_c := Complex.continuous_re.continuousAt.tendsto.comp hd_c.tendsto_slope
    refine ht_c.congr (fun t => ?_)
    simp only [Function.comp_apply, slope_def_module]
    rw [Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re,
      inv_mul_eq_div]
  have htend_u : Tendsto (fun t : ℝ => (u t - u x₀) / (t - x₀)) (𝓝[≠] x₀) (𝓝 u'₀) := by
    refine hu_deriv.tendsto_slope.congr (fun t => ?_)
    rw [slope_def_field]
  have hIoi_sub : 𝓝[>] x₀ ≤ 𝓝[≠] x₀ := nhdsWithin_mono x₀ fun _ h => ne_of_gt h
  have hIio_sub : 𝓝[<] x₀ ≤ 𝓝[≠] x₀ := nhdsWithin_mono x₀ fun _ h => ne_of_lt h
  have hev_neg : ∀ᶠ t in 𝓝[>] x₀, u t < 0 := by
    have ht := (htend_u.mono_left hIoi_sub).eventually (gt_mem_nhds hu'_neg)
    filter_upwards [ht, self_mem_nhdsWithin] with t hmul (ht2 : x₀ < t)
    have hpos : 0 < t - x₀ := sub_pos.mpr ht2
    have hneg : u t - u x₀ < 0 := by
      have := mul_neg_of_neg_of_pos hmul hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    rwa [hx₀_zero, sub_zero] at hneg
  have hev_pos : ∀ᶠ t in 𝓝[<] x₀, 0 < u t := by
    have ht := (htend_u.mono_left hIio_sub).eventually (gt_mem_nhds hu'_neg)
    filter_upwards [ht, self_mem_nhdsWithin] with t hmul (ht2 : t < x₀)
    have hneg_t : t - x₀ < 0 := sub_neg.mpr ht2
    have hpos : 0 < u t - u x₀ := by
      have := mul_pos_of_neg_of_neg hmul hneg_t
      rwa [div_mul_cancel₀ _ hneg_t.ne] at this
    rwa [hx₀_zero, sub_zero] at hpos
  have hd_pos : d_c.re = -u'₀ := by
    have ht1 := htend_abs.mono_left hIoi_sub
    have ht2 := htend_u.neg.mono_left hIoi_sub
    have hcongr : (fun t : ℝ => (|u t| - |u x₀|) / (t - x₀)) =ᶠ[𝓝[>] x₀]
        fun t => -((u t - u x₀) / (t - x₀)) := by
      filter_upwards [hev_neg] with t ht
      rw [abs_of_neg ht, hx₀_zero, abs_zero]
      ring
    exact tendsto_nhds_unique (ht1.congr' hcongr) ht2
  have hd_neg : d_c.re = u'₀ := by
    have ht1 := htend_abs.mono_left hIio_sub
    have ht2 := htend_u.mono_left hIio_sub
    have hcongr : (fun t : ℝ => (|u t| - |u x₀|) / (t - x₀)) =ᶠ[𝓝[<] x₀]
        fun t => (u t - u x₀) / (t - x₀) := by
      filter_upwards [hev_pos] with t ht
      rw [abs_of_pos ht, hx₀_zero, abs_zero]
    exact tendsto_nhds_unique (ht1.congr' hcongr) ht2
  exact hu'_neg.ne (eq_zero_of_neg_eq (hd_pos.symm.trans hd_neg))

private lemma bump_lowFreq_ne_zero {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_pos0 : 0 < u 0)
    (h_absc_int : Integrable (fun x : ℝ => ((|u x| : ℝ) : ℂ)) volume)
    (h_abs_fourier_ae :
      ((Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume]
        𝓕 (fun x : ℝ => ((|u x| : ℝ) : ℂ))) :
    eLpNorm (lowFreq ξ₀ (abs ∘ u)) ⊤ volume ≠ 0 := by
  intro h0
  have hLowMeas : MeasurableSet {ξ : ℝ | |ξ| < ξ₀} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hLp0 := lp_eq_zero_of_eLpNorm_top_eq_zero h0
  dsimp [lowFreq, freqProj] at hLp0
  have hLp0' := congr_arg (Lp.fourierTransformₗᵢ ℝ ℂ) hLp0
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply, map_zero] at hLp0'
  have hind_ae : ({ξ : ℝ | |ξ| < ξ₀}.indicator
      (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)) : ℝ → ℂ)) =ᵐ[volume] 0 := by
    have hc := ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)))).indicator
      hLowMeas).coeFn_toLp
    rw [hLp0'] at hc
    filter_upwards [hc, Lp.coeFn_zero ℂ 2 volume] with ξ h1 h2
    rw [← h1, h2]
  have h_absu_int : Integrable (fun x : ℝ => |u x|) volume := by
    simpa [Complex.norm_real] using h_absc_int.norm
  have h_f0_pos : 0 < ∫ x : ℝ, |u x| := by
    have hcont_abs : Continuous (fun x : ℝ => |u x|) := hu_cont.abs
    have hopen : IsOpen {x : ℝ | u 0 / 2 < |u x|} :=
      isOpen_lt continuous_const hcont_abs
    have hpos_m : 0 < volume {x : ℝ | u 0 / 2 < |u x|} :=
      hopen.measure_pos volume ⟨0, by dsimp; rw [abs_of_pos hu_pos0]; linarith⟩
    by_cases hfin : volume {x : ℝ | u 0 / 2 < |u x|} = ⊤
    · have : ∫ x : ℝ, |u x| = 0 → False := by
        intro hzero
        have hae0 : (fun x : ℝ => |u x|) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) h_absu_int).mp hzero
        have hnull : volume {x : ℝ | u 0 / 2 < |u x|} = 0 := by
          have hae_nmem : ∀ᵐ x : ℝ ∂volume, ¬ (u 0 / 2 < |u x|) := by
            filter_upwards [hae0] with x hx
            simp only [Pi.zero_apply] at hx
            rw [hx]
            linarith
          simpa only [not_not] using ae_iff.mp hae_nmem
        exact hpos_m.ne' hnull
      exact lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) (Ne.symm this)
    · have hset_int : (u 0 / 2) * (volume {x : ℝ | u 0 / 2 < |u x|}).toReal ≤
          ∫ x : ℝ, |u x| := by
        have hmono := setIntegral_mono_on (integrableOn_const (by simp [hfin]))
          h_absu_int.integrableOn hopen.measurableSet fun x hx => (le_of_lt hx)
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hmono
        exact hmono.trans (setIntegral_le_integral h_absu_int
          (Filter.Eventually.of_forall fun _ => abs_nonneg _))
      have hpos_real : 0 < (volume {x : ℝ | u 0 / 2 < |u x|}).toReal :=
        ENNReal.toReal_pos hpos_m.ne' hfin
      nlinarith
  have hf_cont : Continuous (𝓕 (fun x : ℝ => ((|u x| : ℝ) : ℂ)) : ℝ → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h_absc_int
  have hf0_ne : 𝓕 (fun x : ℝ => ((|u x| : ℝ) : ℂ)) 0 ≠ 0 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, smul_eq_mul, one_mul]
    have hcomp := Complex.ofRealCLM.integral_comp_comm h_absu_int
    change ∫ x : ℝ, Complex.ofRealCLM |u x| ≠ 0
    rw [hcomp]
    exact Complex.ofReal_ne_zero.mpr h_f0_pos.ne'
  have hopen : IsOpen {ξ : ℝ | |ξ| < ξ₀ ∧ 𝓕 (fun x : ℝ => ((|u x| : ℝ) : ℂ)) ξ ≠ 0} :=
    (isOpen_lt continuous_abs continuous_const).inter
      (isOpen_ne_fun hf_cont continuous_const)
  have hpos_m : 0 < volume {ξ : ℝ | |ξ| < ξ₀ ∧ 𝓕 (fun x : ℝ => ((|u x| : ℝ) : ℂ)) ξ ≠ 0} :=
    hopen.measure_pos volume ⟨0, by simpa using ⟨hξ₀, hf0_ne⟩⟩
  have hnull : volume {ξ : ℝ | |ξ| < ξ₀ ∧ 𝓕 (fun x : ℝ => ((|u x| : ℝ) : ℂ)) ξ ≠ 0} = 0 := by
    have hae_nmem : ∀ᵐ ξ : ℝ ∂volume,
        ¬ (|ξ| < ξ₀ ∧ 𝓕 (fun x : ℝ => ((|u x| : ℝ) : ℂ)) ξ ≠ 0) := by
      filter_upwards [hind_ae, h_abs_fourier_ae] with ξ h1 h2 ⟨hlt, hne⟩
      rw [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | |ξ| < ξ₀} from hlt)] at h1
      simp only [Pi.zero_apply] at h1
      exact hne (h2.symm.trans h1)
    simpa only [not_not] using ae_iff.mp hae_nmem
  exact hpos_m.ne' hnull

private lemma bump_highFreq_ne_zero {ξ₀ x₀ u'₀ : ℝ} (hξ₀ : 0 < ξ₀) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hx₀_zero : u x₀ = 0)
    (hu_deriv : HasDerivAt u u'₀ x₀) (hu'_neg : u'₀ < 0)
    (h_abs_mem2 : MemLp (abs ∘ u) 2 volume) :
    eLpNorm (highFreq ξ₀ (abs ∘ u)) ⊤ volume ≠ 0 := by
  intro h0
  have hLowMeas : MeasurableSet {ξ : ℝ | |ξ| < ξ₀} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hHighMeas : MeasurableSet {ξ : ℝ | ξ₀ ≤ |ξ|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hLp0 := lp_eq_zero_of_eLpNorm_top_eq_zero h0
  dsimp [highFreq, freqProj] at hLp0
  have hLp0' := congr_arg (Lp.fourierTransformₗᵢ ℝ ℂ) hLp0
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply, map_zero] at hLp0'
  have hind_ae : ({ξ : ℝ | ξ₀ ≤ |ξ|}.indicator
      (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)) : ℝ → ℂ)) =ᵐ[volume] 0 := by
    have hc := ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)))).indicator
      hHighMeas).coeFn_toLp
    rw [hLp0'] at hc
    filter_upwards [hc, Lp.coeFn_zero ℂ 2 volume] with ξ h1 h2
    rw [← h1, h2]
  let h : ℝ → ℂ := {ξ : ℝ | |ξ| < ξ₀}.indicator
    (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)) : ℝ → ℂ)
  have hh2 : MemLp h 2 volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)))).indicator hLowMeas
  have hh_eq_F : hh2.toLp h = Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)) := by
    apply Lp.ext
    filter_upwards [hh2.coeFn_toLp, hind_ae] with ξ h1 h2
    rw [h1]
    dsimp [h]
    by_cases hlt : |ξ| < ξ₀
    · exact Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | |ξ| < ξ₀} from hlt) _
    · have hge : ξ₀ ≤ |ξ| := not_lt.mp hlt
      rw [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | |ξ| < ξ₀} from hlt)]
      rw [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | ξ₀ ≤ |ξ|} from hge)] at h2
      exact h2.symm
  have hh1 : Integrable h volume := by
    have h_on : IntegrableOn h (Set.Icc (-ξ₀) ξ₀) volume := by
      have : IsFiniteMeasure (volume.restrict (Set.Icc (-ξ₀) ξ₀)) := ⟨by simp⟩
      exact (hh2.restrict (Set.Icc (-ξ₀) ξ₀)).integrable one_le_two
    have h_supp : ∀ ξ ∉ Set.Icc (-ξ₀) ξ₀, h ξ = 0 := by
      intro ξ hξ
      have hnot : ¬ |ξ| < ξ₀ := by
        intro hlt
        exact hξ ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
      simp only [h]
      exact Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | |ξ| < ξ₀} from hnot) _
    rw [← integrable_indicator_iff measurableSet_Icc] at h_on
    refine h_on.congr (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases hmem : ξ ∈ Set.Icc (-ξ₀) ξ₀
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, h_supp ξ hmem]
  have hae_abs : (fun x : ℝ => ((|u x| : ℝ) : ℂ)) =ᵐ[volume] (𝓕⁻ h : ℝ → ℂ) := by
    have h1 := coeFn_fourierInv_toLp_ae_eq hh1 hh2
    rw [hh_eq_F, (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply] at h1
    exact (coeFn_toL2 h_abs_mem2).symm.trans h1 |>.trans
      (Filter.Eventually.of_forall fun _ => rfl)
  have hcont_inv : Continuous (𝓕⁻ h : ℝ → ℂ) := by
    have heq : (𝓕⁻ h : ℝ → ℂ) = fun x => 𝓕 h (-x) := by
      ext x; exact Real.fourierInv_eq_fourier_neg h x
    rw [heq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hh1).comp continuous_neg
  have hcont_abs : Continuous (fun x : ℝ => ((|u x| : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hu_cont.abs
  have heq_everywhere : ∀ x : ℝ, ((|u x| : ℝ) : ℂ) = (𝓕⁻ h : ℝ → ℂ) x := by
    intro x
    by_contra hne
    have hopen : IsOpen {y : ℝ | ((|u y| : ℝ) : ℂ) ≠ (𝓕⁻ h : ℝ → ℂ) y} :=
      isOpen_ne_fun hcont_abs hcont_inv
    have hpos_m : 0 < volume {y : ℝ | ((|u y| : ℝ) : ℂ) ≠ (𝓕⁻ h : ℝ → ℂ) y} :=
      hopen.measure_pos volume ⟨x, hne⟩
    have hnull : volume {y : ℝ | ((|u y| : ℝ) : ℂ) ≠ (𝓕⁻ h : ℝ → ℂ) y} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae_abs] with y hy
      exact hy
    exact hpos_m.ne' hnull
  have hderiv_inv : ∃ d_c : ℂ, HasDerivAt (𝓕⁻ h : ℝ → ℂ) d_c x₀ :=
    fourierInv_hasDerivAt_of_bounded hξ₀ hh1 fun ξ hξ => by
      dsimp only [h]
      exact Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | |ξ| < ξ₀} from not_lt.mpr hξ) _
  obtain ⟨d_c, hd_c⟩ := hderiv_inv
  have hd_abs : HasDerivAt (fun x : ℝ => ((|u x| : ℝ) : ℂ)) d_c x₀ :=
    hd_c.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => heq_everywhere x)
  exact no_abs_deriv_at_zero_crossing hx₀_zero hu_deriv hu'_neg hd_abs

private lemma bumpBandCounterexample {s ξ₀ a : ℝ} (hs0 : 0 ≤ s) (ha : 0 < a) (hξ₀ : 0 < ξ₀) :
    ∃ u : ℝ → ℝ, InHs s u ∧ MemLp u ⊤ volume ∧
      (∀ᵐ ξ ∂volume, |ξ| < 9 / 4 * a ∨ 11 / 4 * a < |ξ| →
        (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : ℝ → ℂ) ξ = 0) ∧
      eLpNorm (lowFreq ξ₀ (abs ∘ u)) ⊤ volume ≠ 0 ∧
      eLpNorm (highFreq ξ₀ (abs ∘ u)) ⊤ volume ≠ 0 := by
  let b : ContDiffBump ((5 / 2 : ℝ) * a) := ⟨a / 8, a / 4, by positivity, by linarith⟩
  let φ : ℝ → ℝ := b
  let ψ : ℝ → ℝ := fun ξ => φ ξ + φ (-ξ)
  have hφ_supp : ∀ ξ : ℝ, φ ξ ≠ 0 → 9 / 4 * a < ξ ∧ ξ < 11 / 4 * a := by
    intro ξ hξ
    have hm : ξ ∈ Metric.ball ((5 / 2 : ℝ) * a) (a / 4) := by
      rw [← b.support_eq]
      exact hξ
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hm
    constructor <;> linarith
  have hφ_zero_of : ∀ ξ : ℝ, ξ ≤ 9 / 4 * a ∨ 11 / 4 * a ≤ ξ → φ ξ = 0 := by
    intro ξ hξ
    by_contra hne
    have := hφ_supp ξ hne
    rcases hξ with h1 | h2 <;> linarith
  have hψ_contDiff : ContDiff ℝ ∞ ψ := b.contDiff.add (b.contDiff.comp contDiff_neg)
  have hψ_cpt : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-(11 / 4 * a)) (11 / 4 * a))
      isCompact_Icc fun ξ hξ => ?_
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    have h1 : φ ξ = 0 := hφ_zero_of ξ (by rcases hnot with h | h <;> [exact Or.inl (by linarith); exact Or.inr h.le])
    have h2 : φ (-ξ) = 0 := hφ_zero_of (-ξ) (by rcases hnot with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)])
    exact hξ (by simp [ψ, h1, h2])
  let ψC_fn : ℝ → ℂ := ⇑Complex.ofRealCLM ∘ ψ
  have hψC_cpt : HasCompactSupport ψC_fn := hψ_cpt.comp_left rfl
  have hψC_sm : ContDiff ℝ ∞ ψC_fn := Complex.ofRealCLM.contDiff.comp hψ_contDiff
  let ψS : 𝓢(ℝ, ℂ) := hψC_cpt.toSchwartzMap hψC_sm
  let uS : 𝓢(ℝ, ℂ) := 𝓕⁻ ψS
  let u : ℝ → ℝ := fun x => (uS x).re
  have huS_real : ∀ x : ℝ,
      uS x = ((2 * ∫ ξ in (9 / 4 * a)..(11 / 4 * a), Real.cos (2 * π * x * ξ) * φ ξ : ℝ) : ℂ) := by
    intro x
    have h1 : uS x = ∫ ξ : ℝ, Complex.exp (2 * ↑π * Complex.I * ↑x * ↑ξ) * (ψ ξ : ℂ) := by
      dsimp only [uS]
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hψS_val : (ψS : ℝ → ℂ) ξ = (ψ ξ : ℂ) := rfl
      rw [smul_eq_mul, hψS_val]
      simp only [RCLike.inner_apply, conj_trivial]
      congr 1; push_cast; ring
    have hφ_int : Integrable (fun ξ : ℝ => (φ ξ : ℂ)) volume := b.integrable.ofReal
    have hcont_exp : Continuous fun ξ : ℝ => Complex.exp (2 * ↑π * Complex.I * ↑x * ↑ξ) :=
      (continuous_const.mul Complex.continuous_ofReal).cexp
    have hint1 : Integrable (fun ξ : ℝ => Complex.exp (2 * ↑π * Complex.I * ↑x * ↑ξ) * (φ ξ : ℂ))
        volume := by
      refine hφ_int.norm.mono'
        (hcont_exp.mul (Complex.continuous_ofReal.comp b.continuous)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      have heq : 2 * ↑π * Complex.I * ↑x * ↑ξ = ↑(2 * π * x * ξ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hint2 : Integrable (fun ξ : ℝ => Complex.exp (2 * ↑π * Complex.I * ↑x * ↑ξ) * (φ (-ξ) : ℂ))
        volume := by
      refine hφ_int.comp_neg.norm.mono'
        (hcont_exp.mul (Complex.continuous_ofReal.comp (b.continuous.comp continuous_neg))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      have heq : 2 * ↑π * Complex.I * ↑x * ↑ξ = ↑(2 * π * x * ξ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hneg_swap : ∫ ξ : ℝ, Complex.exp (2 * ↑π * Complex.I * ↑x * ↑ξ) * (φ (-ξ) : ℂ) =
        ∫ ξ : ℝ, Complex.exp (-(2 * ↑π * Complex.I * ↑x * ↑ξ)) * (φ ξ : ℂ) := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp [mul_neg]
    rw [h1]
    simp_rw [ψ, Complex.ofReal_add, mul_add]
    rw [integral_add hint1 hint2, hneg_swap, ← integral_add hint1]
    · have hexp_cos : ∀ ξ : ℝ,
          Complex.exp (2 * ↑π * Complex.I * ↑x * ↑ξ) * (φ ξ : ℂ) +
            Complex.exp (-(2 * ↑π * Complex.I * ↑x * ↑ξ)) * (φ ξ : ℂ) =
          Complex.ofRealCLM (2 * Real.cos (2 * π * x * ξ) * φ ξ) := by
        intro ξ
        have ha1 : 2 * ↑π * Complex.I * ↑x * ↑ξ = ↑(2 * π * x * ξ) * Complex.I := by
          push_cast; ring
        rw [ha1, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        change _ = ((2 * Real.cos (2 * π * x * ξ) * φ ξ : ℝ) : ℂ)
        push_cast; ring
      have hint_real : Integrable (fun ξ : ℝ => 2 * Real.cos (2 * π * x * ξ) * φ ξ) volume := by
        have hcont_r : Continuous fun ξ : ℝ => 2 * Real.cos (2 * π * x * ξ) * φ ξ :=
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id'))).mul
            b.continuous
        refine (b.integrable.norm.const_mul 2).mono' hcont_r.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa [mul_one] using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
          two_pos.le
      simp_rw [hexp_cos]
      rw [Complex.ofRealCLM.integral_comp_comm hint_real]
      have hsub_supp : ∀ ξ ∉ Set.Ioc (9 / 4 * a) (11 / 4 * a), 2 * Real.cos (2 * π * x * ξ) * φ ξ = 0 := by
        intro ξ hξ
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hξ
        have h0 : φ ξ = 0 := hφ_zero_of ξ (by rcases hξ with h1 | h2 <;> [exact Or.inl h1; exact Or.inr h2.le])
        rw [h0, mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub_supp,
        ← intervalIntegral.integral_of_le (by linarith)]
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      rfl
    · have hcont_neg_exp : Continuous fun ξ : ℝ => Complex.exp (-(2 * ↑π * Complex.I * ↑x * ↑ξ)) :=
        ((continuous_const.mul Complex.continuous_ofReal).neg).cexp
      refine hφ_int.norm.mono'
        (hcont_neg_exp.mul (Complex.continuous_ofReal.comp b.continuous)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      have heq : -(2 * ↑π * Complex.I * ↑x * ↑ξ) = ↑(-(2 * π * x * ξ)) * Complex.I := by
        push_cast; ring
      rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hu_eq_uS : ∀ x : ℝ, (u x : ℂ) = uS x := by
    intro x
    dsimp [u]
    rw [huS_real x]
    simp
  have hu_toL2 := toL2_eq_schwartz hu_eq_uS
  have hu_fourier_ae : ((Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume]
      (ψS : ℝ → ℂ) := by
    rw [hu_toL2.2]
    change ((𝓕 (uS.toLp 2) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume] (ψS : ℝ → ℂ)
    rw [SchwartzMap.toLp_fourier_eq]
    have hinv : 𝓕 uS = ψS := by
      dsimp [uS]
      exact FourierInvPair.fourier_fourierInv_eq ψS
    rw [hinv]
    exact ψS.coeFn_toLp 2 volume
  have hu_inHs : InHs s u := by
    refine ⟨hu_toL2.1, ?_⟩
    have hint_ψ : Integrable (fun ξ : ℝ => (1 + |ξ| ^ 2) ^ s * ‖ψS ξ‖ ^ 2) volume := by
      have hcont : Continuous (fun ξ : ℝ => (1 + |ξ| ^ 2) ^ s * ‖ψS ξ‖ ^ 2) := by
        refine (Continuous.mul ?_ (ψS.continuous.norm.pow 2))
        exact (continuous_const.add (continuous_abs.pow 2)).rpow_const fun _ => Or.inr hs0
      have hcpt : HasCompactSupport (fun ξ : ℝ => (1 + |ξ| ^ 2) ^ s * ‖ψS ξ‖ ^ 2) := by
        have hψ_norm : HasCompactSupport (fun ξ : ℝ => ‖ψS ξ‖) := hψC_cpt.norm
        have h1 : HasCompactSupport (fun ξ : ℝ => ‖ψS ξ‖ ^ 2) := by
          simpa [sq, Pi.mul_def] using (hψ_norm.mul_left (f' := fun ξ => ‖ψS ξ‖))
        exact h1.mul_left
      exact hcont.integrable_of_hasCompactSupport hcpt
    have hm : AEStronglyMeasurable
        (fun ξ : ℝ => (1 + |ξ| ^ 2) ^ s * ‖(Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : ℝ → ℂ) ξ‖ ^ 2)
        volume := by
      refine AEStronglyMeasurable.mul ?_ ((Lp.aestronglyMeasurable _).norm.pow 2)
      exact ((continuous_const.add (continuous_abs.pow 2)).rpow_const fun _ => Or.inr hs0).aestronglyMeasurable
    refine hint_ψ.congr ?_
    filter_upwards [hu_fourier_ae] with ξ hξ
    rw [hξ]
  have hu_memTop : MemLp u ⊤ volume := by
    have hcont : Continuous u := Complex.continuous_re.comp uS.continuous
    refine memLp_top_of_bound hcont.aestronglyMeasurable (2 * ∫ ξ : ℝ, φ ξ)
      (Filter.Eventually.of_forall fun x => ?_)
    have hval : u x = 2 * ∫ ξ in (9 / 4 * a)..(11 / 4 * a), Real.cos (2 * π * x * ξ) * φ ξ := by
      dsimp [u]; rw [huS_real x]; simp
    have hφ_int_ii : IntervalIntegrable φ volume (9 / 4 * a) (11 / 4 * a) :=
      b.continuous.intervalIntegrable _ _
    have hsub_int : ∫ ξ in (9 / 4 * a)..(11 / 4 * a), φ ξ = ∫ ξ : ℝ, φ ξ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hξ
      exact hφ_zero_of ξ (by rcases hξ with h1 | h2 <;> [exact Or.inl h1; exact Or.inr h2.le])
    rw [Real.norm_eq_abs, hval, abs_mul, abs_of_pos two_pos, ← hsub_int]
    gcongr
    calc |∫ ξ in (9 / 4 * a)..(11 / 4 * a), Real.cos (2 * π * x * ξ) * φ ξ|
        ≤ ∫ ξ in (9 / 4 * a)..(11 / 4 * a), |Real.cos (2 * π * x * ξ) * φ ξ| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ ξ in (9 / 4 * a)..(11 / 4 * a), φ ξ := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((Continuous.mul (by fun_prop) b.continuous).abs.intervalIntegrable _ _)
            hφ_int_ii fun ξ _ => ?_
          rw [abs_mul, abs_of_nonneg b.nonneg]
          exact mul_le_of_le_one_left b.nonneg (Real.abs_cos_le_one _)
  have hu_outside_zero : ∀ᵐ ξ ∂volume, |ξ| < 9 / 4 * a ∨ 11 / 4 * a < |ξ| →
      (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : ℝ → ℂ) ξ = 0 := by
    filter_upwards [hu_fourier_ae] with ξ hξ hcond
    rw [hξ]
    have hψ0 : ψ ξ = 0 := by
      dsimp [ψ]
      rcases hcond with hlt | hgt
      · have h1 : φ ξ = 0 := hφ_zero_of ξ (Or.inl (by linarith [(abs_lt.mp hlt).2]))
        have h2 : φ (-ξ) = 0 := hφ_zero_of (-ξ) (Or.inl (by linarith [(abs_lt.mp hlt).1]))
        rw [h1, h2, add_zero]
      · rcases lt_or_ge ξ 0 with hneg | hpos
        · have h1 : φ ξ = 0 := hφ_zero_of ξ (Or.inl (by linarith))
          have h2 : φ (-ξ) = 0 := by
            rw [abs_of_neg hneg] at hgt
            exact hφ_zero_of (-ξ) (Or.inr hgt.le)
          rw [h1, h2, add_zero]
        · have h1 : φ ξ = 0 := by
            rw [abs_of_nonneg hpos] at hgt
            exact hφ_zero_of ξ (Or.inr hgt.le)
          have h2 : φ (-ξ) = 0 := hφ_zero_of (-ξ) (Or.inl (by linarith))
          rw [h1, h2, add_zero]
    simp [ψS, ψC_fn, hψ0]
  have hu_pos0 : 0 < u 0 := by
    have hval : u 0 = 2 * ∫ ξ in (9 / 4 * a)..(11 / 4 * a), φ ξ := by
      dsimp [u]; rw [huS_real 0]; simp
    have hsub_int : ∫ ξ in (9 / 4 * a)..(11 / 4 * a), φ ξ = ∫ ξ : ℝ, φ ξ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hξ
      exact hφ_zero_of ξ (by rcases hξ with h1 | h2 <;> [exact Or.inl h1; exact Or.inr h2.le])
    rw [hval, hsub_int]
    linarith [b.integral_pos (μ := volume)]
  let x₁ : ℝ := (6 * a)⁻¹
  have hx₁_pos : 0 < x₁ := by positivity
  have hu_neg_x1 : u x₁ < 0 := by
    have hval : u x₁ = 2 * ∫ ξ in (9 / 4 * a)..(11 / 4 * a), Real.cos (2 * π * x₁ * ξ) * φ ξ := by
      dsimp [u]; rw [huS_real x₁]; simp
    rw [hval]
    let c₀ : ℝ := Real.cos (3 * π / 4)
    have hc₀_neg : c₀ < 0 := by
      dsimp [c₀]
      have : Real.cos (3 * π / 4) = -√2 / 2 := by
        rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
        ring
      rw [this]
      linarith [Real.sqrt_pos.mpr zero_lt_two]
    let g_ub : ℝ → ℝ := (Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8)).indicator (fun _ => c₀)
    have hg_ub_int : IntervalIntegrable g_ub volume (9 / 4 * a) (11 / 4 * a) :=
      ((integrableOn_const (hs := isCompact_Icc.measure_ne_top) : IntegrableOn (fun _ : ℝ => c₀)
        (Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8)) volume).integrable_indicator
        measurableSet_Icc).intervalIntegrable
    have hle_on : ∀ ξ ∈ Set.Icc (9 / 4 * a) (11 / 4 * a),
        Real.cos (2 * π * x₁ * ξ) * φ ξ ≤ g_ub ξ := by
      intro ξ hξ
      have harg_lo : π / 2 ≤ 2 * π * x₁ * ξ := by
        have h1 : 2 * π * x₁ * ξ ≥ 2 * π * (6 * a)⁻¹ * (9 / 4 * a) := by
          gcongr; exact hξ.1
        have h2 : 2 * π * (6 * a)⁻¹ * (9 / 4 * a) = 3 * π / 4 := by
          field_simp; ring
        linarith [pi_pos]
      have harg_hi : 2 * π * x₁ * ξ ≤ π := by
        have h1 : 2 * π * x₁ * ξ ≤ 2 * π * (6 * a)⁻¹ * (11 / 4 * a) := by
          gcongr; exact hξ.2
        have h2 : 2 * π * (6 * a)⁻¹ * (11 / 4 * a) = 11 * π / 12 := by
          field_simp; ring
        linarith [pi_pos]
      have hcos_nonpos : Real.cos (2 * π * x₁ * ξ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le harg_lo (by linarith)
      dsimp [g_ub]
      by_cases hmem : ξ ∈ Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8)
      · rw [Set.indicator_of_mem hmem]
        have hdist : dist ξ ((5 / 2 : ℝ) * a) ≤ a / 8 := by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [hmem.1, hmem.2]
        have hφ1 : φ ξ = 1 := b.one_of_mem_closedBall hdist
        rw [hφ1, mul_one]
        have harg_lo' : 3 * π / 4 ≤ 2 * π * x₁ * ξ := by
          have h1 : 2 * π * x₁ * ξ ≥ 2 * π * (6 * a)⁻¹ * (5 / 2 * a - a / 8) := by
            gcongr; exact hmem.1
          have h2 : 2 * π * (6 * a)⁻¹ * (5 / 2 * a - a / 8) = 19 * π / 24 := by
            field_simp; ring
          linarith [pi_pos]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) harg_hi harg_lo'
      · rw [Set.indicator_of_notMem hmem]
        exact mul_nonpos_of_nonpos_of_nonneg hcos_nonpos b.nonneg
    have hint_le : ∫ ξ in (9 / 4 * a)..(11 / 4 * a), Real.cos (2 * π * x₁ * ξ) * φ ξ ≤
        ∫ ξ in (9 / 4 * a)..(11 / 4 * a), g_ub ξ :=
      intervalIntegral.integral_mono_on (by linarith)
        ((Continuous.mul (by fun_prop) b.continuous).intervalIntegrable _ _) hg_ub_int hle_on
    have hg_val : ∫ ξ in (9 / 4 * a)..(11 / 4 * a), g_ub ξ = (a / 4) * c₀ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hsub : Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8) ⊆
          Set.Ioc (9 / 4 * a) (11 / 4 * a) := by
        intro ξ hξ; constructor <;> linarith [hξ.1, hξ.2]
      have hset : (Set.Ioc (9 / 4 * a) (11 / 4 * a) ∩
          Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8)) =
          Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8) :=
        Set.inter_eq_right.mpr hsub
      dsimp only [g_ub]
      rw [setIntegral_indicator measurableSet_Icc, hset, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hneg : (a / 4) * c₀ < 0 := mul_neg_of_pos_of_neg (by positivity) hc₀_neg
    linarith
  have hu_hasDeriv : ∀ x ∈ Set.Ioc 0 x₁,
      HasDerivAt u (2 * ∫ ξ in (9 / 4 * a)..(11 / 4 * a),
        -(2 * π * ξ) * Real.sin (2 * π * x * ξ) * φ ξ) x := by
    intro x hx
    let F : ℝ → ℝ → ℝ := fun y ξ => 2 * (Real.cos (2 * π * y * ξ) * φ ξ)
    let F' : ℝ → ℝ → ℝ := fun y ξ => 2 * (-(2 * π * ξ) * Real.sin (2 * π * y * ξ) * φ ξ)
    have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (a := 9 / 4 * a) (b := 11 / 4 * a) (μ := volume) (x₀ := x)
      (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun y =>
        (Continuous.mul (by fun_prop) b.continuous |>.const_mul 2).aestronglyMeasurable)
      ((Continuous.mul (by fun_prop) b.continuous |>.const_mul 2).intervalIntegrable _ _)
      (Continuous.mul (by fun_prop) b.continuous |>.const_mul 2).aestronglyMeasurable
      (bound := fun ξ => 2 * (2 * π * (11 / 4 * a) * φ ξ))
      (Filter.Eventually.of_forall fun ξ hξ y _ => by
        have hξ_mem : ξ ∈ Set.Icc (9 / 4 * a) (11 / 4 * a) := by
          rw [Set.uIoc_of_le (by linarith)] at hξ
          exact ⟨hξ.1.le, hξ.2⟩
        dsimp [F']
        rw [abs_mul, abs_of_pos two_pos, abs_mul, abs_mul,
          abs_neg, abs_of_pos (mul_pos (by positivity) (by linarith [hξ_mem.1])),
          abs_of_nonneg b.nonneg]
        have h1 : |Real.sin (2 * π * y * ξ)| ≤ 1 := Real.abs_sin_le_one _
        have h2 : 2 * π * ξ ≤ 2 * π * (11 / 4 * a) := by gcongr; exact hξ_mem.2
        have hφ0 : 0 ≤ φ ξ := b.nonneg
        have h3 : 2 * π * ξ * |Real.sin (2 * π * y * ξ)| ≤ 2 * π * (11 / 4 * a) := by
          have hξ0 : 0 ≤ ξ := by linarith [hξ_mem.1]
          calc 2 * π * ξ * |Real.sin (2 * π * y * ξ)|
              ≤ 2 * π * ξ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ 2 * π * (11 / 4 * a) := by linarith
        nlinarith)
      ((b.continuous.const_mul _ |>.const_mul 2).intervalIntegrable _ _)
      (Filter.Eventually.of_forall fun ξ _ y _ => by
        dsimp [F, F']
        have harg : HasDerivAt (fun z => 2 * π * z * ξ) (2 * π * ξ) y := by
          have := (hasDerivAt_id y).const_mul (2 * π * ξ)
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have hcos := (Real.hasDerivAt_cos (2 * π * y * ξ)).comp y harg
        have hmul := (hcos.mul_const (φ ξ)).const_mul 2
        exact hmul.congr_deriv (by ring))
    have hfun : (fun y => ∫ ξ in (9 / 4 * a)..(11 / 4 * a), F y ξ) = u := by
      ext y
      dsimp [F, u]
      rw [huS_real y, intervalIntegral.integral_const_mul]
      simp
    have hd2 := hderiv.2
    rw [hfun, intervalIntegral.integral_const_mul] at hd2
    exact hd2
  have hu_deriv_neg : ∀ x ∈ Set.Ioc 0 x₁,
      2 * ∫ ξ in (9 / 4 * a)..(11 / 4 * a), -(2 * π * ξ) * Real.sin (2 * π * x * ξ) * φ ξ < 0 := by
    intro x hx
    let d₀ : ℝ := -(2 * π * (9 / 4 * a)) * min (Real.sin (2 * π * x * (5 / 2 * a - a / 8)))
      (Real.sin (2 * π * x * (5 / 2 * a + a / 8)))
    have harg_range : ∀ ξ ∈ Set.Icc (9 / 4 * a) (11 / 4 * a),
        0 < 2 * π * x * ξ ∧ 2 * π * x * ξ < π := by
      intro ξ hξ
      have h1 : 0 < 2 * π * x * ξ := by
        have hx0 : 0 < x := hx.1
        have hξ0 : 0 < ξ := by linarith [hξ.1]
        positivity
      have h2 : 2 * π * x * ξ < π := by
        have h2a : 2 * π * x * ξ ≤ 2 * π * x₁ * (11 / 4 * a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by positivity)) hξ.2
            (by linarith [hξ.1]) (by positivity)
        have h2b : 2 * π * x₁ * (11 / 4 * a) = 11 * π / 12 := by
          dsimp [x₁]; field_simp; ring
        linarith [pi_pos]
      exact ⟨h1, h2⟩
    have hd₀_neg : d₀ < 0 := by
      dsimp [d₀]
      have hlo := harg_range (5 / 2 * a - a / 8) ⟨by linarith, by linarith⟩
      have hhi := harg_range (5 / 2 * a + a / 8) ⟨by linarith, by linarith⟩
      have hs1 : 0 < Real.sin (2 * π * x * (5 / 2 * a - a / 8)) :=
        Real.sin_pos_of_pos_of_lt_pi hlo.1 hlo.2
      have hs2 : 0 < Real.sin (2 * π * x * (5 / 2 * a + a / 8)) :=
        Real.sin_pos_of_pos_of_lt_pi hhi.1 hhi.2
      have hmin : 0 < min (Real.sin (2 * π * x * (5 / 2 * a - a / 8)))
          (Real.sin (2 * π * x * (5 / 2 * a + a / 8))) := lt_min hs1 hs2
      have hc : 0 < 2 * π * (9 / 4 * a) := by positivity
      nlinarith
    let g_ub : ℝ → ℝ := (Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8)).indicator (fun _ => d₀)
    have hle_on : ∀ ξ ∈ Set.Icc (9 / 4 * a) (11 / 4 * a),
        -(2 * π * ξ) * Real.sin (2 * π * x * ξ) * φ ξ ≤ g_ub ξ := by
      intro ξ hξ
      have hr := harg_range ξ hξ
      have hsin_pos : 0 < Real.sin (2 * π * x * ξ) := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
      dsimp [g_ub]
      by_cases hmem : ξ ∈ Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8)
      · rw [Set.indicator_of_mem hmem]
        have hdist : dist ξ ((5 / 2 : ℝ) * a) ≤ a / 8 := by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [hmem.1, hmem.2]
        dsimp only [φ]
        rw [b.one_of_mem_closedBall hdist, mul_one]
        have hsin_min : min (Real.sin (2 * π * x * (5 / 2 * a - a / 8)))
            (Real.sin (2 * π * x * (5 / 2 * a + a / 8))) ≤ Real.sin (2 * π * x * ξ) := by
          have hlo := harg_range (5 / 2 * a - a / 8) ⟨by linarith, by linarith⟩
          have hhi := harg_range (5 / 2 * a + a / 8) ⟨by linarith, by linarith⟩
          have hx0 : 0 ≤ 2 * π * x := mul_nonneg (by positivity) hx.1.le
          rcases le_or_gt (2 * π * x * ξ) (π / 2) with ht1 | ht2
          · refine (min_le_left _ _).trans ?_
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hlo.1]) ht1
              (mul_le_mul_of_nonneg_left hmem.1 hx0)
          · refine (min_le_right _ _).trans ?_
            rw [← Real.sin_pi_sub (2 * π * x * (5 / 2 * a + a / 8)),
              ← Real.sin_pi_sub (2 * π * x * ξ)]
            have hle' := mul_le_mul_of_nonneg_left hmem.2 hx0
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hhi.2]) (by linarith)
              (by linarith)
        have hxi_ge : 2 * π * (9 / 4 * a) ≤ 2 * π * ξ := by gcongr; exact hξ.1
        have hmin_nn : 0 ≤ min (Real.sin (2 * π * x * (5 / 2 * a - a / 8)))
            (Real.sin (2 * π * x * (5 / 2 * a + a / 8))) := by
          have hlo := harg_range (5 / 2 * a - a / 8) ⟨by linarith, by linarith⟩
          have hhi := harg_range (5 / 2 * a + a / 8) ⟨by linarith, by linarith⟩
          exact le_min (Real.sin_pos_of_pos_of_lt_pi hlo.1 hlo.2).le
            (Real.sin_pos_of_pos_of_lt_pi hhi.1 hhi.2).le
        have hprod := mul_le_mul hxi_ge hsin_min hmin_nn (mul_nonneg (by positivity) (by linarith [hξ.1]))
        dsimp [d₀]
        rw [neg_mul, neg_mul]
        linarith
      · rw [Set.indicator_of_notMem hmem, neg_mul, neg_mul]
        have hξ0 : 0 ≤ ξ := by linarith [hξ.1]
        have h1 : 0 ≤ 2 * π * ξ := by positivity
        have hmul_nn : 0 ≤ (2 * π * ξ) * Real.sin (2 * π * x * ξ) * φ ξ :=
          mul_nonneg (mul_nonneg h1 hsin_pos.le) (b.nonneg (x := ξ))
        linarith
    have hg_ub_int : IntervalIntegrable g_ub volume (9 / 4 * a) (11 / 4 * a) :=
      ((integrableOn_const (hs := isCompact_Icc.measure_ne_top) : IntegrableOn (fun _ : ℝ => d₀)
        (Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8)) volume).integrable_indicator
        measurableSet_Icc).intervalIntegrable
    have hint_le : ∫ ξ in (9 / 4 * a)..(11 / 4 * a), -(2 * π * ξ) * Real.sin (2 * π * x * ξ) * φ ξ ≤
        ∫ ξ in (9 / 4 * a)..(11 / 4 * a), g_ub ξ :=
      intervalIntegral.integral_mono_on (by linarith)
        ((Continuous.mul (by fun_prop) b.continuous).intervalIntegrable _ _) hg_ub_int hle_on
    have hg_val : ∫ ξ in (9 / 4 * a)..(11 / 4 * a), g_ub ξ = (a / 4) * d₀ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hsub : Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8) ⊆
          Set.Ioc (9 / 4 * a) (11 / 4 * a) := by
        intro ξ hξ; constructor <;> linarith [hξ.1, hξ.2]
      have hset : (Set.Ioc (9 / 4 * a) (11 / 4 * a) ∩
          Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8)) =
          Set.Icc (5 / 2 * a - a / 8) (5 / 2 * a + a / 8) :=
        Set.inter_eq_right.mpr hsub
      dsimp only [g_ub]
      rw [setIntegral_indicator measurableSet_Icc, hset, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    have : (a / 4) * d₀ < 0 := mul_neg_of_pos_of_neg (by positivity) hd₀_neg
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ : ∃ x₀ ∈ Set.Ioc 0 x₁, u x₀ = 0 := by
    have hu_cont : ContinuousOn u (Set.Icc 0 x₁) :=
      (Complex.continuous_re.comp uS.continuous).continuousOn
    obtain ⟨x₀, hx₀_icc, hx₀_eq⟩ := intermediate_value_Icc' hx₁_pos.le hu_cont
      ⟨hu_neg_x1.le, hu_pos0.le⟩
    refine ⟨x₀, ⟨lt_of_le_of_ne hx₀_icc.1 ?_, hx₀_icc.2⟩, hx₀_eq⟩
    rintro rfl
    linarith
  have h_absc_int : Integrable (fun x : ℝ => ((|u x| : ℝ) : ℂ)) volume := by
    have hcont : Continuous (fun x : ℝ => ((|u x| : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp uS.continuous).abs
    refine uS.integrable.norm.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
    exact Complex.abs_re_le_norm (uS x)
  have h_abs_mem2 : MemLp (abs ∘ u) 2 volume :=
    memLp_lipschitz_comp (LipschitzWith.of_dist_le_mul fun (x y : ℝ) => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
      exact ⟨by linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm x y],
        abs_sub_abs_le_abs_sub x y⟩) (by simp) hu_toL2.1
  have h_absc_mem2 : MemLp (fun x : ℝ => ((|u x| : ℝ) : ℂ)) 2 volume := by
    refine h_abs_mem2.mono' (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp uS.continuous).abs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖((|u x| : ℝ) : ℂ)‖ ≤ (abs ∘ u) x
    rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  have h_abs_toL2 : toL2 (abs ∘ u) = h_absc_mem2.toLp (fun x : ℝ => ((|u x| : ℝ) : ℂ)) := by
    apply Lp.ext
    filter_upwards [coeFn_toL2 h_abs_mem2, h_absc_mem2.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, Function.comp_apply]
  have h_abs_fourier_ae :
      ((Lp.fourierTransformₗᵢ ℝ ℂ (toL2 (abs ∘ u)) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume]
        𝓕 (fun x : ℝ => ((|u x| : ℝ) : ℂ)) := by
    rw [h_abs_toL2]
    exact coeFn_fourier_toLp_ae_eq h_absc_int h_absc_mem2
  have hu_cont_r : Continuous u := Complex.continuous_re.comp uS.continuous
  have hlow_ne : eLpNorm (lowFreq ξ₀ (abs ∘ u)) ⊤ volume ≠ 0 :=
    bump_lowFreq_ne_zero hξ₀ hu_cont_r hu_pos0 h_absc_int h_abs_fourier_ae
  have hhigh_ne : eLpNorm (highFreq ξ₀ (abs ∘ u)) ⊤ volume ≠ 0 :=
    bump_highFreq_ne_zero hξ₀ hu_cont_r hx₀_zero (hu_hasDeriv x₀ hx₀_mem)
      (hu_deriv_neg x₀ hx₀_mem) h_abs_mem2
  exact ⟨u, hu_inHs, hu_memTop, hu_outside_zero, hlow_ne, hhigh_ne⟩

end BumpBandCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337490.main) := by
  rintro ⟨s, ⟨hs0, hs1⟩, ξ₀, hξ₀, hCases⟩
  have hf_abs : (∃ K : ℝ≥0, LipschitzWith K abs) ∧ (abs (0 : ℝ)) = 0 :=
    ⟨⟨1, LipschitzWith.of_dist_le_mul fun (x y : ℝ) => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
      exact ⟨by linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm x y],
        abs_sub_abs_le_abs_sub x y⟩⟩, abs_zero⟩
  have hf_id : (∃ K : ℝ≥0, LipschitzWith K (id : ℝ → ℝ)) ∧ (id (0 : ℝ)) = 0 :=
    ⟨⟨1, LipschitzWith.id⟩, rfl⟩
  have hfreq_zero : ∀ (S : Set ℝ) (hS : MeasurableSet S) (u : ℝ → ℝ),
      (∀ᵐ ξ ∂volume, ξ ∈ S → (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : ℝ → ℂ) ξ = 0) →
      eLpNorm (freqProj S hS (toL2 u) : Lp (α := ℝ) ℂ 2) ⊤ volume = 0 := by
    intro S hS u hae
    have hLp0 : ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u))).indicator hS).toLp
        (S.indicator (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : ℝ → ℂ)) = 0 := by
      apply Lp.ext
      filter_upwards [((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u))).indicator hS).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 volume, hae] with ξ h1 h2 h3
      rw [h1, h2]
      simp only [Pi.zero_apply]
      by_cases hmem : ξ ∈ S
      · rw [Set.indicator_of_mem hmem, h3 hmem]
      · rw [Set.indicator_of_notMem hmem]
    have hfp : freqProj S hS (toL2 u) = 0 := by
      dsimp [freqProj]
      rw [hLp0, map_zero]
    rw [hfp]
    refine eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume) |>.trans ?_
    simp
  rcases hCases with h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨C, _, hEst⟩ := h1 abs hf_abs.1 hf_abs.2
    obtain ⟨u, hu_inHs, hu_top, hu_out, hlow_ne, _⟩ :=
      bumpBandCounterexample hs0 hξ₀ hξ₀
    have hrhs0 : eLpNorm (lowFreq ξ₀ u) ⊤ volume = 0 := by
      refine hfreq_zero _ _ u ?_
      filter_upwards [hu_out] with ξ hξ (hlt : |ξ| < ξ₀)
      exact hξ (Or.inl (by linarith))
    have hle := hEst u hu_inHs hu_top
    rw [hrhs0, mul_zero] at hle
    exact hlow_ne (le_antisymm hle zero_le)
  · obtain ⟨C, _, hEst⟩ := h2 abs hf_abs.1 hf_abs.2
    obtain ⟨u, hu_inHs, hu_top, hu_out, _, hhigh_ne⟩ :=
      bumpBandCounterexample hs0 hξ₀ hξ₀
    have hrhs0 : eLpNorm (lowFreq ξ₀ u) ⊤ volume = 0 := by
      refine hfreq_zero _ _ u ?_
      filter_upwards [hu_out] with ξ hξ (hlt : |ξ| < ξ₀)
      exact hξ (Or.inl (by linarith))
    have hle := hEst u hu_inHs hu_top
    rw [hrhs0, mul_zero] at hle
    exact hhigh_ne (le_antisymm hle zero_le)
  · obtain ⟨C, _, hEst⟩ := h3 abs hf_abs.1 hf_abs.2
    obtain ⟨u, hu_inHs, hu_top, hu_out, hlow_ne, _⟩ :=
      bumpBandCounterexample hs0 (show 0 < ξ₀ / 5 by positivity) hξ₀
    have hrhs0 : eLpNorm (highFreq ξ₀ u) ⊤ volume = 0 := by
      refine hfreq_zero _ _ u ?_
      filter_upwards [hu_out] with ξ hξ (hge : ξ₀ ≤ |ξ|)
      exact hξ (Or.inr (by linarith))
    have hle := hEst u hu_inHs hu_top
    rw [hrhs0, mul_zero] at hle
    exact hlow_ne (le_antisymm hle zero_le)
  · obtain ⟨C, _, hEst⟩ := h4 abs hf_abs.1 hf_abs.2
    obtain ⟨u, hu_inHs, hu_top, hu_out, _, hhigh_ne⟩ :=
      bumpBandCounterexample hs0 (show 0 < ξ₀ / 5 by positivity) hξ₀
    have hrhs0 : eLpNorm (highFreq ξ₀ u) ⊤ volume = 0 := by
      refine hfreq_zero _ _ u ?_
      filter_upwards [hu_out] with ξ hξ (hge : ξ₀ ≤ |ξ|)
      exact hξ (Or.inr (by linarith))
    have hle := hEst u hu_inHs hu_top
    rw [hrhs0, mul_zero] at hle
    exact hhigh_ne (le_antisymm hle zero_le)
  · obtain ⟨C, hC, hEst⟩ := h5 id hf_id.1 hf_id.2
    exact disprove_v_eq_u hs0 hs1 hξ₀ C hC (Or.inl hEst)
  · obtain ⟨C, hC, hEst⟩ := h6 id hf_id.1 hf_id.2
    exact disprove_v_eq_u hs0 hs1 hξ₀ C hC (Or.inr hEst)
