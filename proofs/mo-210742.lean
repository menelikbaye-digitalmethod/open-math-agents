import OMAStatements.S_mo_210742
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace OMA.Proof_mo_210742

open OMA.S_mo_210742

private noncomputable def lebI : Measure unitInterval :=
  (volume : Measure ℝ).comap Subtype.val

private lemma lebI_emb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private lemma lebI_map :
    Measure.map (Subtype.val : unitInterval → ℝ) lebI = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [lebI, lebI_emb.map_comap, Subtype.range_coe]

private instance lebI_finite : IsFiniteMeasure lebI := by
  refine ⟨?_⟩
  rw [lebI, lebI_emb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

private lemma lebI_integrable {g : unitInterval → ℝ} (hg : Continuous g) : Integrable g lebI :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma integral_lebI {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x : unitInterval, g (x : ℝ) ∂lebI) = ∫ x in (0 : ℝ)..1, g x := by
  have hmap : ∫ y, g y ∂Measure.map (Subtype.val : unitInterval → ℝ) lebI =
      ∫ x : unitInterval, g (x : ℝ) ∂lebI :=
    integral_map lebI_emb.measurable.aemeasurable hg.aestronglyMeasurable
  rw [← hmap, lebI_map, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_cos_two_pi_nat (m : ℕ) (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * x) = 0 := by
  let c : ℝ := 2 * Real.pi * (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hc : c ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x => Real.sin (c * x) / c
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cos (2 * Real.pi * (m : ℝ) * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (c * t)) (Real.cos (c * x) * c) x :=
      (Real.hasDerivAt_sin (c * x)).comp x hlin
    have hdiv : HasDerivAt F (Real.cos (c * x) * c / c) x := hsin.div_const c
    simpa [c, mul_div_cancel_right₀ _ hc] using hdiv
  have hint : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * (m : ℝ) * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin1 : Real.sin (c * 1) = 0 :=
    Real.sin_eq_zero_iff.mpr ⟨2 * m, by dsimp [c]; push_cast; ring⟩
  dsimp [F]
  rw [hsin1]
  simp

private lemma integral_cos_lebI (k : ℕ) :
    (∫ x : unitInterval, Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ)) ∂lebI) = 0 := by
  have hg : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h := integral_lebI hg
  push_cast at h
  rw [h]
  simpa using intervalIntegral_cos_two_pi_nat (k + 1) (Nat.succ_ne_zero k)

private lemma integral_cos_mul_cos_lebI (k l : ℕ) :
    (∫ x : unitInterval,
        Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ)) *
          Real.cos (2 * Real.pi * ((l : ℝ) + 1) * (x : ℝ)) ∂lebI) =
      if k = l then (1 : ℝ) / 2 else 0 := by
  let g : ℝ → ℝ := fun x =>
    Real.cos (2 * Real.pi * ((k : ℝ) + 1) * x) *
      Real.cos (2 * Real.pi * ((l : ℝ) + 1) * x)
  have hg : Continuous g :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [integral_lebI hg]
  have hprod : ∀ x : ℝ, g x =
      (Real.cos (2 * Real.pi * (((k : ℝ) + 1) - ((l : ℝ) + 1)) * x) +
        Real.cos (2 * Real.pi * (((k : ℝ) + 1) + ((l : ℝ) + 1)) * x)) / 2 := by
    intro x
    have h2 := Real.two_mul_cos_mul_cos (2 * Real.pi * ((k : ℝ) + 1) * x)
      (2 * Real.pi * ((l : ℝ) + 1) * x)
    dsimp [g]
    have hsub : 2 * Real.pi * ((k : ℝ) + 1) * x - 2 * Real.pi * ((l : ℝ) + 1) * x =
        2 * Real.pi * (((k : ℝ) + 1) - ((l : ℝ) + 1)) * x := by ring
    have hadd : 2 * Real.pi * ((k : ℝ) + 1) * x + 2 * Real.pi * ((l : ℝ) + 1) * x =
        2 * Real.pi * (((k : ℝ) + 1) + ((l : ℝ) + 1)) * x := by ring
    rw [hsub, hadd] at h2
    linarith
  simp_rw [hprod, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable
      (fun x : ℝ => Real.cos (2 * Real.pi * (((k : ℝ) + 1) - ((l : ℝ) + 1)) * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun x : ℝ => Real.cos (2 * Real.pi * (((k : ℝ) + 1) + ((l : ℝ) + 1)) * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2]
  have hsum_zero : ∫ x in (0 : ℝ)..1,
      Real.cos (2 * Real.pi * (((k : ℝ) + 1) + ((l : ℝ) + 1)) * x) = 0 := by
    have heq : (fun x : ℝ => Real.cos (2 * Real.pi * (((k : ℝ) + 1) + ((l : ℝ) + 1)) * x)) =
        fun x : ℝ => Real.cos (2 * Real.pi * ((k + l + 2 : ℕ) : ℝ) * x) := by
      ext x; congr 2; push_cast; ring
    rw [heq]
    exact intervalIntegral_cos_two_pi_nat (k + l + 2) (by omega)
  rw [hsum_zero, add_zero]
  by_cases hkl : k = l
  · subst hkl
    simp
  · rw [if_neg hkl]
    have hdiff_zero : ∫ x in (0 : ℝ)..1,
        Real.cos (2 * Real.pi * (((k : ℝ) + 1) - ((l : ℝ) + 1)) * x) = 0 := by
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · have heq : (fun x : ℝ => Real.cos (2 * Real.pi * (((k : ℝ) + 1) - ((l : ℝ) + 1)) * x)) =
            fun x : ℝ => Real.cos (2 * Real.pi * ((l - k : ℕ) : ℝ) * x) := by
          ext x
          rw [← Real.cos_neg]
          congr 2
          rw [Nat.cast_sub hlt.le]
          ring
        rw [heq]
        exact intervalIntegral_cos_two_pi_nat (l - k) (by omega)
      · have heq : (fun x : ℝ => Real.cos (2 * Real.pi * (((k : ℝ) + 1) - ((l : ℝ) + 1)) * x)) =
            fun x : ℝ => Real.cos (2 * Real.pi * ((k - l : ℕ) : ℝ) * x) := by
          ext x
          congr 2
          rw [Nat.cast_sub hgt.le]
          ring
        rw [heq]
        exact intervalIntegral_cos_two_pi_nat (k - l) (by omega)
    rw [hdiff_zero]
    norm_num

private noncomputable def posDen (ρ : unitInterval → ℝ) (x : unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal (max (ρ x) 0)

private noncomputable def negDen (ρ : unitInterval → ℝ) (x : unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal (max (-ρ x) 0)

private lemma isFiniteMeasure_withDensity_of_continuous {g : unitInterval → ℝ}
    (hg : Continuous g) :
    IsFiniteMeasure (lebI.withDensity (fun x => ENNReal.ofReal (max (g x) 0))) := by
  refine ⟨?_⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hle : ∀ x : unitInterval, ENNReal.ofReal (max (g x) 0) ≤ ENNReal.ofReal (max C 0) := by
    intro x
    apply ENNReal.ofReal_le_ofReal
    have hx := hC x (Set.mem_univ x)
    rw [Real.norm_eq_abs] at hx
    exact max_le_max (le_trans (le_abs_self _) hx) le_rfl
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  calc ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂lebI
      ≤ ∫⁻ _x, ENNReal.ofReal (max C 0) ∂lebI := lintegral_mono hle
    _ = ENNReal.ofReal (max C 0) * lebI Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top lebI Set.univ)

private noncomputable def signedOfDensity (ρ : unitInterval → ℝ) :
    SignedMeasure unitInterval :=
  open Classical in
  if hρ : Continuous ρ then
    @Measure.toSignedMeasure _ _ (lebI.withDensity (posDen ρ))
      (isFiniteMeasure_withDensity_of_continuous hρ) -
    @Measure.toSignedMeasure _ _ (lebI.withDensity (negDen ρ))
      (isFiniteMeasure_withDensity_of_continuous hρ.neg)
  else 0

private lemma signedIntegral_signedOfDensity {ρ φ : unitInterval → ℝ}
    (hρ : Continuous ρ) (hφ : Continuous φ) :
    signedIntegral (signedOfDensity ρ) φ = ∫ x : unitInterval, ρ x * φ x ∂lebI := by
  let ν₁ := lebI.withDensity (posDen ρ)
  let ν₂ := lebI.withDensity (negDen ρ)
  have hν₁ : IsFiniteMeasure ν₁ := isFiniteMeasure_withDensity_of_continuous hρ
  have hν₂ : IsFiniteMeasure ν₂ := isFiniteMeasure_withDensity_of_continuous hρ.neg
  let s := signedOfDensity ρ
  have hmeas_eq : s.toJordanDecomposition.posPart + ν₂ =
      s.toJordanDecomposition.negPart + ν₁ := by
    ext1 i hi
    have hdiff : s.toJordanDecomposition.posPart.real i - s.toJordanDecomposition.negPart.real i =
        ν₁.real i - ν₂.real i := by
      rw [← s.apply_eq_posPart_real_sub_negPart_real hi]
      dsimp only [s, signedOfDensity]
      rw [dif_pos hρ]
      exact @Measure.toSignedMeasure_sub_apply _ _ ν₁ ν₂ hν₁ hν₂ _ hi
    have hreal : s.toJordanDecomposition.posPart.real i + ν₂.real i =
        s.toJordanDecomposition.negPart.real i + ν₁.real i := by linarith
    rw [Measure.coe_add, Pi.add_apply, Measure.coe_add, Pi.add_apply]
    rw [← ENNReal.ofReal_toReal (measure_ne_top s.toJordanDecomposition.posPart i),
      ← ENNReal.ofReal_toReal (measure_ne_top ν₂ i),
      ← ENNReal.ofReal_toReal (measure_ne_top s.toJordanDecomposition.negPart i),
      ← ENNReal.ofReal_toReal (measure_ne_top ν₁ i),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    simp only [Measure.real] at hreal
    rw [hreal]
  have hint_eq : ∫ x, φ x ∂(s.toJordanDecomposition.posPart + ν₂) =
      ∫ x, φ x ∂(s.toJordanDecomposition.negPart + ν₁) := by rw [hmeas_eq]
  have hi_pos : Integrable φ s.toJordanDecomposition.posPart :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hi_neg : Integrable φ s.toJordanDecomposition.negPart :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hi₁ : Integrable φ ν₁ :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hi₂ : Integrable φ ν₂ :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  rw [integral_add_measure hi_pos hi₂, integral_add_measure hi_neg hi₁] at hint_eq
  have hsub : signedIntegral s φ = (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂ := by
    dsimp [signedIntegral, s]
    linarith
  have hm1 : Measurable (posDen ρ) :=
    (ENNReal.continuous_ofReal.comp (hρ.max continuous_const)).measurable
  have hm2 : Measurable (negDen ρ) :=
    (ENNReal.continuous_ofReal.comp (hρ.neg.max continuous_const)).measurable
  have hlt1 : ∀ᵐ x ∂lebI, posDen ρ x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hlt2 : ∀ᵐ x ∂lebI, negDen ρ x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [hsub, integral_withDensity_eq_integral_toReal_smul hm1 hlt1 φ,
    integral_withDensity_eq_integral_toReal_smul hm2 hlt2 φ]
  have hInt1 : Integrable (fun x => (posDen ρ x).toReal • φ x) lebI := by
    have heq1 : (fun x => (posDen ρ x).toReal • φ x) = fun x => max (ρ x) 0 * φ x := by
      ext x; dsimp only [posDen]; rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
    rw [heq1]
    exact lebI_integrable ((hρ.max continuous_const).mul hφ)
  have hInt2 : Integrable (fun x => (negDen ρ x).toReal • φ x) lebI := by
    have heq2 : (fun x => (negDen ρ x).toReal • φ x) = fun x => max (-ρ x) 0 * φ x := by
      ext x; dsimp only [negDen]; rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
    rw [heq2]
    exact lebI_integrable ((hρ.neg.max continuous_const).mul hφ)
  have heq_fun : (fun x : unitInterval => (posDen ρ x).toReal • φ x - (negDen ρ x).toReal • φ x) =
      fun x => ρ x * φ x := by
    ext x
    simp only [smul_eq_mul, posDen, negDen, ENNReal.toReal_ofReal (le_max_right _ _)]
    have hpm : max (ρ x) 0 - max (-ρ x) 0 = ρ x := by
      rcases le_total 0 (ρ x) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
    rw [← sub_mul, hpm]
  rw [← integral_sub hInt1 hInt2]
  exact integral_congr_ae (ae_of_all _ fun x => congrFun heq_fun x)

private noncomputable def kernelTerm (k : ℕ) (p : unitInterval × unitInterval) : ℝ :=
  (2 : ℝ)⁻¹ ^ (k + 1) *
    Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (p.1 : ℝ)) *
    Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (p.2 : ℝ))

private lemma kernelTerm_norm_le (k : ℕ) (p : unitInterval × unitInterval) :
    ‖kernelTerm k p‖ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
  dsimp [kernelTerm]
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) _)]
  have h1 := Real.abs_cos_le_one (2 * Real.pi * ((k : ℝ) + 1) * (p.1 : ℝ))
  have h2 := Real.abs_cos_le_one (2 * Real.pi * ((k : ℝ) + 1) * (p.2 : ℝ))
  calc (2 : ℝ)⁻¹ ^ (k + 1) * |Real.cos _| * |Real.cos _|
      ≤ (2 : ℝ)⁻¹ ^ (k + 1) * 1 * 1 := by gcongr
    _ = (2 : ℝ)⁻¹ ^ (k + 1) := by ring

private lemma summable_half_pow : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective

private noncomputable def kernelBCF :
    BoundedContinuousFunction (unitInterval × unitInterval) ℝ := by
  refine BoundedContinuousFunction.mkOfCompact ⟨fun p => 2 - ∑' k : ℕ, kernelTerm k p, ?_⟩
  refine continuous_const.sub (continuous_tsum (fun k => ?_) summable_half_pow kernelTerm_norm_le)
  exact ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).mul
    (Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))

private noncomputable def trigSum (m : ℕ) (c : Fin m → ℝ) (x : unitInterval) : ℝ :=
  ∑ j : Fin m, c j * Real.cos (2 * Real.pi * (((j : ℕ) : ℝ) + 1) * (x : ℝ))

private lemma continuous_trigSum (m : ℕ) (c : Fin m → ℝ) : Continuous (trigSum m c) :=
  continuous_finsetSum Finset.univ fun _ _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))

private lemma integral_trigSum_mul_cos (m : ℕ) (c : Fin m → ℝ) (k : ℕ) :
    (∫ x : unitInterval,
        trigSum m c x * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ)) ∂lebI) =
      if hk : k < m then c ⟨k, hk⟩ / 2 else 0 := by
  dsimp [trigSum]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [mul_assoc (c _), integral_const_mul]
    have hsum_c : (∑ j : Fin m, c j * ∫ x : unitInterval,
        Real.cos (2 * Real.pi * (((j : ℕ) : ℝ) + 1) * (x : ℝ)) *
          Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ)) ∂lebI) =
        ∑ j : Fin m, c j * (if (j : ℕ) = k then (1 : ℝ) / 2 else 0) :=
      Finset.sum_congr rfl fun j _ => by rw [integral_cos_mul_cos_lebI (j : ℕ) k]
    rw [hsum_c]
    by_cases hk : k < m
    · rw [dif_pos hk, Finset.sum_eq_single ⟨k, hk⟩]
      · simp [div_eq_mul_inv]
      · intro j _ hne
        have hjk : (j : ℕ) ≠ k := fun h => hne (Fin.ext h)
        simp [hjk]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dif_neg hk, Finset.sum_eq_zero]
      intro j _
      have hjk : (j : ℕ) ≠ k := fun h => hk (h ▸ j.2)
      simp [hjk]
  · intro j _
    exact lebI_integrable (by fun_prop)

private lemma quad_trigDensity (m : ℕ) (c : Fin m → ℝ) (R : ℝ) :
    signedIntegral (signedOfDensity (fun x => 1 + R * trigSum m c x))
      (fun x => signedIntegral (signedOfDensity (fun x => 1 + R * trigSum m c x))
        (fun y => kernelBCF (x, y))) =
      2 - R ^ 2 * ∑ j : Fin m, (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) * (c j ^ 2 / 4) := by
  let ρ : unitInterval → ℝ := fun x => 1 + R * trigSum m c x
  have hρ : Continuous ρ := continuous_const.add (continuous_const.mul (continuous_trigSum m c))
  let G : unitInterval → ℝ := fun x =>
    2 - ∑ j : Fin m, (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) * (R * c j / 2) *
      Real.cos (2 * Real.pi * (((j : ℕ) : ℝ) + 1) * (x : ℝ))
  have hG : Continuous G := continuous_const.sub (continuous_finsetSum Finset.univ fun _ _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)))
  have h_inner : ∀ x : unitInterval,
      signedIntegral (signedOfDensity ρ) (fun y => kernelBCF (x, y)) = G x := by
    intro x
    have hcont_y : Continuous (fun y : unitInterval => kernelBCF (x, y)) :=
      kernelBCF.continuous.comp (continuous_const.prodMk continuous_id)
    rw [signedIntegral_signedOfDensity hρ hcont_y]
    have hfun : (fun y : unitInterval => ρ y * kernelBCF (x, y)) =
        fun y => 2 * ρ y - ∑' k : ℕ, ρ y * kernelTerm k (x, y) := by
      ext y
      dsimp [kernelBCF]
      rw [mul_sub, tsum_mul_left]
      ring
    rw [hfun]
    have hi_2ρ : Integrable (fun y => 2 * ρ y) lebI :=
      lebI_integrable (continuous_const.mul hρ)
    have hterm_cont : ∀ k : ℕ, Continuous (fun y : unitInterval => ρ y * kernelTerm k (x, y)) := by
      intro k
      dsimp [kernelTerm]
      exact hρ.mul (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)))
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (Set.mem_univ _))
    have hsum_bound : Summable (fun k : ℕ => C * (2 : ℝ)⁻¹ ^ (k + 1)) :=
      summable_half_pow.mul_left C
    have htsum_cont : Continuous (fun y : unitInterval => ∑' k : ℕ, ρ y * kernelTerm k (x, y)) := by
      refine continuous_tsum hterm_cont hsum_bound fun k y => ?_
      rw [norm_mul]
      exact mul_le_mul (hC y (Set.mem_univ y)) (kernelTerm_norm_le k (x, y)) (norm_nonneg _) hC0
    have hi_tsum : Integrable (fun y => ∑' k : ℕ, ρ y * kernelTerm k (x, y)) lebI :=
      lebI_integrable htsum_cont
    rw [integral_sub hi_2ρ hi_tsum]
    have hint_tsum : (∫ y : unitInterval, ∑' k : ℕ, ρ y * kernelTerm k (x, y) ∂lebI) =
        ∑' k : ℕ, ∫ y : unitInterval, ρ y * kernelTerm k (x, y) ∂lebI := by
      refine integral_tsum (fun k => (hterm_cont k).aestronglyMeasurable) ?_
      have hle_k : ∀ k : ℕ, (∫⁻ y : unitInterval, ‖ρ y * kernelTerm k (x, y)‖ₑ ∂lebI) ≤
          (ENNReal.ofReal C * lebI Set.univ) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := by
        intro k
        calc ∫⁻ y : unitInterval, ‖ρ y * kernelTerm k (x, y)‖ₑ ∂lebI
            ≤ ∫⁻ _y : unitInterval, ENNReal.ofReal (C * (2 : ℝ)⁻¹ ^ (k + 1)) ∂lebI := by
              refine lintegral_mono fun y => ?_
              rw [← ofReal_norm, norm_mul]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul (hC y (Set.mem_univ y)) (kernelTerm_norm_le k (x, y)) (norm_nonneg _) hC0)
          _ = ENNReal.ofReal (C * (2 : ℝ)⁻¹ ^ (k + 1)) * lebI Set.univ := lintegral_const _
          _ = (ENNReal.ofReal C * lebI Set.univ) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := by
              rw [ENNReal.ofReal_mul hC0]; ring
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle_k) ?_)
      rw [ENNReal.tsum_mul_left]
      have hsum_en : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1))) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg (by positivity) _) summable_half_pow]
        exact ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top lebI Set.univ)) hsum_en
    rw [hint_tsum]
    have hint_ρ : ∫ y : unitInterval, ρ y ∂lebI = 1 := by
      have hi1 : Integrable (fun _ : unitInterval => (1 : ℝ)) lebI := integrable_const 1
      have hi2 : Integrable (fun y : unitInterval => R * trigSum m c y) lebI :=
        lebI_integrable (continuous_const.mul (continuous_trigSum m c))
      have hts : ∫ y : unitInterval, trigSum m c y ∂lebI = 0 := by
        dsimp [trigSum]
        rw [integral_finsetSum Finset.univ]
        · simp [integral_const_mul, integral_cos_lebI]
        · intro j _
          exact lebI_integrable (continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)))
      change ∫ y : unitInterval, (1 + R * trigSum m c y) ∂lebI = 1
      rw [integral_add hi1 hi2, integral_const_mul, hts, mul_zero, add_zero, integral_const,
        smul_eq_mul, mul_one]
      have hleb1 : lebI Set.univ = 1 := by
        rw [lebI, lebI_emb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
        norm_num
      simp [Measure.real, hleb1]
    have h2ρ : ∫ y : unitInterval, 2 * ρ y ∂lebI = 2 := by
      rw [integral_const_mul, hint_ρ, mul_one]
    rw [h2ρ]
    have hterm_int : ∀ k : ℕ,
        (∫ y : unitInterval, ρ y * kernelTerm k (x, y) ∂lebI) =
          if hk : k < m then (2 : ℝ)⁻¹ ^ (k + 1) * (R * c ⟨k, hk⟩ / 2) *
            Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ)) else 0 := by
      intro k
      have heq_y : (fun y : unitInterval => ρ y * kernelTerm k (x, y)) =
          fun y => ((2 : ℝ)⁻¹ ^ (k + 1) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ))) *
            (ρ y * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (y : ℝ))) := by
        ext y; dsimp [kernelTerm]; ring
      rw [heq_y, integral_const_mul]
      have hi_c1 : Integrable (fun y : unitInterval =>
          Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (y : ℝ))) lebI :=
        lebI_integrable (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
      have hi_c2 : Integrable (fun y : unitInterval =>
          R * (trigSum m c y * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (y : ℝ)))) lebI :=
        lebI_integrable (continuous_const.mul ((continuous_trigSum m c).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))))
      have hsplit : (fun y : unitInterval => ρ y * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (y : ℝ))) =
          fun y : unitInterval => Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (y : ℝ)) +
            R * (trigSum m c y * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (y : ℝ))) := by
        ext y; dsimp [ρ]; ring
      rw [hsplit, integral_add hi_c1 hi_c2, integral_cos_lebI, zero_add, integral_const_mul,
        integral_trigSum_mul_cos]
      by_cases hk : k < m
      · rw [dif_pos hk, dif_pos hk]; ring
      · rw [dif_neg hk, dif_neg hk]; ring
    simp_rw [hterm_int]
    have hfin : (∑' k : ℕ, if hk : k < m then (2 : ℝ)⁻¹ ^ (k + 1) * (R * c ⟨k, hk⟩ / 2) *
        Real.cos (2 * Real.pi * ((k : ℝ) + 1) * (x : ℝ)) else 0) =
        ∑ j : Fin m, (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) * (R * c j / 2) *
          Real.cos (2 * Real.pi * (((j : ℕ) : ℝ) + 1) * (x : ℝ)) := by
      rw [tsum_eq_sum (s := Finset.range m) fun k hk => by simp [Finset.mem_range.not.mp hk]]
      refine Finset.sum_bij (fun k hk => ⟨k, Finset.mem_range.mp hk⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
      · intro j _; exact ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩
      · intro k hk; simp [Finset.mem_range.mp hk]
    rw [hfin]
  change signedIntegral (signedOfDensity ρ)
      (fun x => signedIntegral (signedOfDensity ρ) (fun y => kernelBCF (x, y))) =
    2 - R ^ 2 * ∑ j : Fin m, (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) * (c j ^ 2 / 4)
  simp_rw [h_inner]
  rw [signedIntegral_signedOfDensity hρ hG]
  let c' : Fin m → ℝ := fun j => (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) * (R * c j / 2)
  have hfun_x : (fun x : unitInterval => ρ x * G x) =
      fun x => (2 * ρ x) - (trigSum m c' x + R * (trigSum m c x * trigSum m c' x)) := by
    ext x
    dsimp [ρ, G, trigSum, c']
    ring
  rw [hfun_x]
  have hi_2ρ : Integrable (fun x => 2 * ρ x) lebI :=
    lebI_integrable (continuous_const.mul hρ)
  have hi_c' : Integrable (trigSum m c') lebI :=
    lebI_integrable (continuous_trigSum m c')
  have hi_prod : Integrable (fun x => R * (trigSum m c x * trigSum m c' x)) lebI :=
    lebI_integrable (continuous_const.mul ((continuous_trigSum m c).mul (continuous_trigSum m c')))
  have hi_rhs : Integrable (fun x => trigSum m c' x + R * (trigSum m c x * trigSum m c' x)) lebI :=
    hi_c'.add hi_prod
  rw [integral_sub hi_2ρ hi_rhs, integral_add hi_c' hi_prod]
  have h2ρ_val : ∫ x : unitInterval, 2 * ρ x ∂lebI = 2 := by
    have hi1 : Integrable (fun _ : unitInterval => (1 : ℝ)) lebI := integrable_const 1
    have hi2 : Integrable (fun y : unitInterval => R * trigSum m c y) lebI :=
      lebI_integrable (continuous_const.mul (continuous_trigSum m c))
    have hts : ∫ y : unitInterval, trigSum m c y ∂lebI = 0 := by
      dsimp [trigSum]
      rw [integral_finsetSum Finset.univ]
      · simp [integral_const_mul, integral_cos_lebI]
      · intro j _
        exact lebI_integrable (by fun_prop)
    have hleb1 : lebI Set.univ = 1 := by
      rw [lebI, lebI_emb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
      norm_num
    rw [integral_const_mul]
    change 2 * (∫ y : unitInterval, (1 + R * trigSum m c y) ∂lebI) = 2
    rw [integral_add hi1 hi2, integral_const_mul, hts, mul_zero, add_zero, integral_const,
      smul_eq_mul, mul_one]
    simp [Measure.real, hleb1]
  have hc'_zero : ∫ x : unitInterval, trigSum m c' x ∂lebI = 0 := by
    dsimp [trigSum]
    rw [integral_finsetSum Finset.univ]
    · simp [integral_const_mul, integral_cos_lebI]
    · intro j _
      exact lebI_integrable (by fun_prop)
  have hcross : ∫ x : unitInterval, trigSum m c x * trigSum m c' x ∂lebI =
      ∑ j : Fin m, c j * c' j / 2 := by
    have hsum : (fun x : unitInterval => trigSum m c x * trigSum m c' x) =
        fun x => ∑ j : Fin m, c' j * (trigSum m c x *
          Real.cos (2 * Real.pi * (((j : ℕ) : ℝ) + 1) * (x : ℝ))) := by
      ext x
      dsimp [trigSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, integral_finsetSum Finset.univ]
    · simp_rw [integral_const_mul, integral_trigSum_mul_cos]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]
      simp [Fin.eta]
      ring
    · intro j _
      exact lebI_integrable (continuous_const.mul ((continuous_trigSum m c).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))))
  rw [h2ρ_val, hc'_zero, zero_add, integral_const_mul, hcross]
  have hsum_eq : R * ∑ j : Fin m, c j * c' j / 2 =
      R ^ 2 * ∑ j : Fin m, (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) * (c j ^ 2 / 4) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by dsimp [c']; ring
  rw [hsum_eq]

private lemma disproof_proof : ¬ (type_of% @OMA.S_mo_210742.main) := by
  intro hmain
  have hclosed := hmain kernelBCF
  let μ0 : SignedMeasure unitInterval := signedOfDensity (fun _ => 1)
  have hnot : μ0 ∉ quadSet kernelBCF := by
    have h2 : signedIntegral μ0 (fun x => signedIntegral μ0 (fun y => kernelBCF (x, y))) = 2 := by
      have h := quad_trigDensity 0 Fin.elim0 0
      simpa [trigSum, μ0] using h
    simp [quadSet, h2]
  let τ : TopologicalSpace (MeasureTheory.SignedMeasure unitInterval) :=
    TopologicalSpace.induced
      (fun (μ : MeasureTheory.SignedMeasure unitInterval)
        (φ : BoundedContinuousFunction unitInterval ℝ) => signedIntegral μ φ)
      Pi.topologicalSpace
  have hopen : @IsOpen _ τ (quadSet kernelBCF)ᶜ := hclosed.isOpen_compl
  have hnhds : (quadSet kernelBCF)ᶜ ∈ @nhds _ τ μ0 := @IsOpen.mem_nhds _ τ _ _ hopen hnot
  rw [nhds_induced, Filter.mem_comap] at hnhds
  obtain ⟨V, hV, hsub⟩ := hnhds
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨s, hs, t, ht, htV⟩ := hV
  let sf : Finset (BoundedContinuousFunction unitInterval ℝ) := hs.toFinset
  let m : ℕ := sf.card + 1
  let L : (Fin m → ℝ) →ₗ[ℝ] (sf → ℝ) :=
    { toFun := fun c φ => ∫ x : unitInterval, trigSum m c x * φ.1 x ∂lebI
      map_add' := fun c₁ c₂ => by
        ext φ
        have hadd : (fun x : unitInterval =>
            trigSum m (c₁ + c₂) x * φ.1 x) =
            fun x => trigSum m c₁ x * φ.1 x + trigSum m c₂ x * φ.1 x := by
          ext x
          simp [trigSum, add_mul, Finset.sum_add_distrib]
        rw [hadd, integral_add]
        · rfl
        · exact lebI_integrable ((continuous_trigSum m c₁).mul φ.1.continuous)
        · exact lebI_integrable ((continuous_trigSum m c₂).mul φ.1.continuous)
      map_smul' := fun r c => by
        ext φ
        have hsmul : (fun x : unitInterval =>
            trigSum m (r • c) x * φ.1 x) =
            fun x => r * (trigSum m c x * φ.1 x) := by
          ext x
          unfold trigSum
          simp only [Pi.smul_apply, smul_eq_mul]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, mul_assoc]
        rw [hsmul, integral_const_mul]
        rfl }
  have hfin_lt : Module.finrank ℝ (sf → ℝ) < Module.finrank ℝ (Fin m → ℝ) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Module.finrank_fin_fun]
    simp [m]
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hr := LinearMap.finrank_range_add_finrank_ker L
    rw [hbot, finrank_bot, add_zero] at hr
    have hle := Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_ker : ∀ φ ∈ s,
      (∫ x : unitInterval, trigSum m c x * (φ : unitInterval → ℝ) x ∂lebI) = 0 := by
    intro φ hφ
    have := congrFun (LinearMap.mem_ker.mp hc_mem) ⟨φ, hs.mem_toFinset.mpr hφ⟩
    exact this
  let C : ℝ := ∑ j : Fin m, (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) * (c j ^ 2 / 4)
  have hC_pos : 0 < C := by
    have hj0 : ∃ j₀ : Fin m, c j₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hc_ne (funext hnone)
    obtain ⟨j₀, hj₀⟩ := hj0
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    have hj0_sq : 0 < c j₀ ^ 2 := sq_pos_of_ne_zero hj₀
    positivity
  let R : ℝ := Real.sqrt (1 / C) + 1
  have hR_pos : 0 < R := by positivity
  have hRC : 1 ≤ R ^ 2 * C := by
    have hsq : 1 / C ≤ R ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 1 / C)]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / C)]) (by linarith)
    calc 1 = (1 / C) * C := by field_simp
      _ ≤ R ^ 2 * C := mul_le_mul_of_nonneg_right hsq hC_pos.le
  let ρ : unitInterval → ℝ := fun x => 1 + R * trigSum m c x
  have hρ : Continuous ρ := continuous_const.add (continuous_const.mul (continuous_trigSum m c))
  let μR : SignedMeasure unitInterval := signedOfDensity ρ
  have hμR_U : μR ∈ (quadSet kernelBCF)ᶜ := by
    apply hsub
    apply htV
    intro φ hφ
    have heq_φ : signedIntegral μR φ = signedIntegral μ0 φ := by
      rw [signedIntegral_signedOfDensity hρ φ.continuous,
        signedIntegral_signedOfDensity continuous_const φ.continuous]
      have hi1 : Integrable (fun x : unitInterval => (1 : ℝ) * φ x) lebI :=
        (continuous_const.mul φ.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun x : unitInterval => R * (trigSum m c x * φ x)) lebI :=
        (continuous_const.mul ((continuous_trigSum m c).mul φ.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsplit : (fun x : unitInterval => ρ x * φ x) =
          fun x => (1 : ℝ) * φ x + R * (trigSum m c x * φ x) := by
        ext x; dsimp [ρ]; ring
      rw [hsplit, integral_add hi1 hi2]
      rw [integral_const_mul R, hc_ker φ hφ, mul_zero, add_zero]
    change signedIntegral μR φ ∈ t φ
    rw [heq_φ]
    exact mem_of_mem_nhds (ht φ)
  have hμR_A : μR ∈ quadSet kernelBCF := by
    dsimp [quadSet, μR, ρ]
    rw [quad_trigDensity m c R]
    change 2 - R ^ 2 * C ≤ 1
    linarith [hRC]
  exact hμR_U hμR_A

end OMA.Proof_mo_210742

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210742.main) :=
  OMA.Proof_mo_210742.disproof_proof
