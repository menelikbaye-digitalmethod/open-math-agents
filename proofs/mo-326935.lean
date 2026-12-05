import OMAStatements.S_mo_326935
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

namespace MO326935Proof

open scoped SchwartzMap
open MeasureTheory FourierTransform Real

lemma isFiniteMeasure_variation_complex {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ) :
    IsFiniteMeasure μ.variation := by
  let μre : SignedMeasure X := μ.mapRange Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
  let μim : SignedMeasure X := μ.mapRange Complex.imCLM.toAddMonoidHom Complex.imCLM.continuous
  have hle : ∀ s : Set X, MeasurableSet s → ‖μ s‖ₑ ≤ μre.variation s + μim.variation s := by
    intro s _
    have hnorm : ‖μ s‖ ≤ ‖μre s‖ + ‖μim s‖ := by
      simpa [μre, μim, Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (μ s)
    calc ‖μ s‖ₑ = ENNReal.ofReal ‖μ s‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (‖μre s‖ + ‖μim s‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = ‖μre s‖ₑ + ‖μim s‖ₑ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
      _ ≤ μre.variation s + μim.variation s :=
          add_le_add (μre.enorm_measure_le_variation s) (μim.enorm_measure_le_variation s)
  have hvar_le : μ.variation ≤ μre.variation + μim.variation :=
    VectorMeasure.variation_le_of_forall_enorm_le (fun s hs => by
      simpa [Measure.add_apply] using hle s hs)
  have hre_fin : μre.variation Set.univ < ⊤ := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact measure_lt_top _ _
  have him_fin : μim.variation Set.univ < ⊤ := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact measure_lt_top _ _
  refine ⟨lt_of_le_of_lt (hvar_le Set.univ) ?_⟩
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hre_fin, him_fin⟩

noncomputable def e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

lemma inner_e₀ (x : EuclideanSpace ℝ (Fin 1)) : inner ℝ x e₀ = x 0 := by
  simp [e₀, EuclideanSpace.inner_single_right]

lemma inner_e₀_self : inner ℝ e₀ e₀ = 1 := by
  simp [e₀]

lemma fourier_x_integral (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    (𝓕 ψ) 0 = ∫ x : EuclideanSpace ℝ (Fin 1), ψ x := by
  have h := SchwartzMap.fourier_coe ψ
  have h0 := congr_fun h 0
  rw [Real.fourier_eq] at h0
  simpa using h0

lemma fourierInv_fourier_zero (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin 1), (𝓕 ψ) x = ψ 0 := by
  have h : (𝓕⁻ (𝓕 ψ) : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) = ψ :=
    FourierPair.fourierInv_fourier_eq ψ
  have h0 := congr_arg (fun f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) => f 0) h
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h0
  simpa using h0

lemma disproof :
    ¬ (∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)),
      Measurable u →
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        Integrable (fun x => φ x * u x) ∧ T φ = ∫ x, φ x * u x) →
      OMA.S_mo_326935.IsComplexMeasureRep (𝓕 T)) := by
  intro hmain
  let u : EuclideanSpace ℝ (Fin 1) → ℂ := fun x => (x 0 : ℂ)
  have hu_meas : Measurable u :=
    Complex.continuous_ofReal.measurable.comp ((PiLp.continuous_apply 2 _ 0).measurable)
  have hu_tg : u.HasTemperateGrowth := by
    have h1 : (fun x : EuclideanSpace ℝ (Fin 1) => inner ℝ x e₀).HasTemperateGrowth := by fun_prop
    have h2 : u = Complex.ofRealCLM ∘ (fun x : EuclideanSpace ℝ (Fin 1) => inner ℝ x e₀) := by
      ext x
      simp [u, inner_e₀]
    rw [h2]
    exact Complex.ofRealCLM.hasTemperateGrowth.comp h1
  let T : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) := hu_tg.toTemperedDistribution volume
  have hT_rep : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      Integrable (fun x => φ x * u x) ∧ T φ = ∫ x, φ x * u x := by
    intro φ
    refine ⟨?_, ?_⟩
    · have hsmul : (fun x : EuclideanSpace ℝ (Fin 1) => φ x * u x) =
          (SchwartzMap.smulLeftCLM ℂ u φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) := by
        ext x
        rw [SchwartzMap.smulLeftCLM_apply_apply hu_tg φ x, smul_eq_mul, mul_comm]
      rw [hsmul]
      exact (SchwartzMap.smulLeftCLM ℂ u φ).integrable
    · simp only [T, Function.HasTemperateGrowth.toTemperedDistribution_apply, smul_eq_mul]
  obtain ⟨μ, hμ⟩ := hmain 1 u T hu_meas hT_rep
  have hfin : IsFiniteMeasure μ.variation := isFiniteMeasure_variation_complex μ
  have hFT_eq : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      (𝓕 T) φ = (2 * ↑Real.pi * Complex.I)⁻¹ * (LineDeriv.lineDerivOp e₀ φ) 0 := by
    intro φ
    rw [TemperedDistribution.fourier_apply, (hT_rep (𝓕 φ)).2]
    have hfl := SchwartzMap.fourier_lineDerivOp_eq φ e₀
    have hconst : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hint : (fun x : EuclideanSpace ℝ (Fin 1) => (𝓕 φ) x * u x) =
        fun x => (2 * ↑Real.pi * Complex.I)⁻¹ * (𝓕 (LineDeriv.lineDerivOp e₀ φ)) x := by
      funext x
      have hx := congr_arg (fun g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) => g x) hfl
      have htg : (fun y : EuclideanSpace ℝ (Fin 1) => inner ℝ y e₀).HasTemperateGrowth := by
        fun_prop
      rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg (𝓕 φ) x,
        Complex.real_smul, smul_eq_mul] at hx
      change (𝓕 (LineDeriv.lineDerivOp e₀ φ)) x =
        (2 * ↑Real.pi * Complex.I) * ((inner ℝ x e₀ : ℂ) * (𝓕 φ) x) at hx
      rw [inner_e₀] at hx
      calc (𝓕 φ) x * u x = (u x) * (𝓕 φ) x := mul_comm _ _
        _ = (2 * ↑Real.pi * Complex.I)⁻¹ * ((2 * ↑Real.pi * Complex.I) * (u x * (𝓕 φ) x)) := by
            field_simp [hconst]
        _ = (2 * ↑Real.pi * Complex.I)⁻¹ * (𝓕 (LineDeriv.lineDerivOp e₀ φ)) x := by
            rw [← hx]
    rw [hint, integral_const_mul, fourierInv_fourier_zero]
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : ℕ → EuclideanSpace ℝ (Fin 1) → ℂ := fun k x =>
    Complex.ofReal (Real.sin ((k : ℝ) * inner ℝ x e₀) * b x)
  have hg_supp : ∀ k : ℕ, HasCompactSupport (g k) := by
    intro k
    refine (b.hasCompactSupport.mul_left).comp_left Complex.ofReal_zero
  have hg_cd : ∀ k : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞)) (g k) := by
    intro k
    have hinner0 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin 1) => inner ℝ x e₀) := by
      have hinner_eq : (fun x : EuclideanSpace ℝ (Fin 1) => inner ℝ x e₀) = ⇑(innerSL ℝ e₀) :=
        funext (fun x => real_inner_comm e₀ x)
      rw [hinner_eq]
      exact (innerSL ℝ e₀).contDiff
    have hinner : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin 1) => (k : ℝ) * inner ℝ x e₀) :=
      contDiff_const.mul hinner0
    have hsin : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin 1) => Real.sin ((k : ℝ) * inner ℝ x e₀)) :=
      Real.contDiff_sin.comp hinner
    have hb : ContDiff ℝ (↑(⊤ : ℕ∞)) b := b.contDiff
    exact Complex.ofRealCLM.contDiff.comp (hsin.mul hb)
  let φ : ℕ → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := fun k => (hg_supp k).toSchwartzMap (hg_cd k)
  have hφ_bound : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin 1), ‖φ k x‖ ≤ 1 := by
    intro k x
    change ‖Complex.ofReal (Real.sin ((k : ℝ) * inner ℝ x e₀) * b x)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hb0 : 0 ≤ b x := b.nonneg
    have hb1 : b x ≤ 1 := b.le_one
    calc |Real.sin ((k : ℝ) * inner ℝ x e₀)| * |b x|
        ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (by rw [abs_of_nonneg hb0]; exact hb1)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hφ_deriv : ∀ k : ℕ, (LineDeriv.lineDerivOp e₀ (φ k)) 0 = (k : ℂ) := by
    intro k
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    let f0 : EuclideanSpace ℝ (Fin 1) → ℂ := fun x =>
      Complex.ofReal (Real.sin ((k : ℝ) * inner ℝ x e₀))
    have hev : (φ k : EuclideanSpace ℝ (Fin 1) → ℂ) =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin 1))] f0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one] with x hx
      have hb1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      change Complex.ofReal (Real.sin ((k : ℝ) * inner ℝ x e₀) * b x) =
        Complex.ofReal (Real.sin ((k : ℝ) * inner ℝ x e₀))
      rw [hb1, mul_one]
    have hL : HasFDerivAt f0 (Complex.ofRealCLM.comp ((k : ℝ) • innerSL ℝ e₀)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t)) (k : ℝ) ((innerSL ℝ e₀) 0) := by
        have h0 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t)) (k : ℝ) 0 := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_sin ((k : ℝ) * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (k : ℝ))
        simpa using h0
      have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) =>
          Real.sin ((k : ℝ) * inner ℝ x e₀)) ((k : ℝ) • innerSL ℝ e₀) 0 := by
        have hcomp := h1.comp_hasFDerivAt 0 (innerSL ℝ e₀).hasFDerivAt
        simpa [Function.comp_def, real_inner_comm] using hcomp
      exact Complex.ofRealCLM.hasFDerivAt.comp 0 h2
    rw [hev.fderiv_eq, hL.fderiv]
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    simp [he₀_norm]
  let B := ContinuousLinearMap.mul ℝ ℂ
  let M : ℝ := 1 * ‖B‖ * μ.variation.real Set.univ
  have hbound_k : ∀ k : ℕ, ‖(𝓕 T) (φ k)‖ ≤ M := by
    intro k
    rw [hμ (φ k)]
    exact VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hφ_bound k))
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi * max M 0)
  have hlower : (K : ℝ) / (2 * Real.pi) ≤ ‖(𝓕 T) (φ K)‖ := by
    rw [hFT_eq (φ K), hφ_deriv K, norm_mul, norm_inv, Complex.norm_natCast]
    have hnorm_c : ‖(2 * ↑Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [hnorm_c, inv_mul_eq_div]
  have hle := le_trans hlower (hbound_k K)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hKlt : (K : ℝ) ≤ 2 * Real.pi * max M 0 := by
    calc (K : ℝ) = (2 * Real.pi) * ((K : ℝ) / (2 * Real.pi)) := by field_simp [h2pi.ne']
      _ ≤ (2 * Real.pi) * M := mul_le_mul_of_nonneg_left hle h2pi.le
      _ ≤ (2 * Real.pi) * max M 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) h2pi.le
  linarith

end MO326935Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326935.main) := @MO326935Proof.disproof
