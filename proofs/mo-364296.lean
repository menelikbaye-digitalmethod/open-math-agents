import OMAStatements.S_mo_364296
import Mathlib

/-!
Proof of `OMA.S_mo_364296.main`. `f'` is continuous with compact support, hence integrable.
For the Fourier transform: a bridge lemma shows that for `g ∈ L¹ ∩ L²` the pointwise Fourier
transform agrees a.e. with Mathlib's `L²` Fourier transform (via tempered distributions and the
self-adjointness of the Fourier integral), so `𝓕 f` and `𝓕 f' = 2πiξ · 𝓕 f` are in `L²`. Then
`|𝓕 f(ξ)| ≤ (1 + |ξ|)⁻¹ (|𝓕 f(ξ)| + |𝓕 f'(ξ)|)` is a product of two `L²` functions, hence integrable.
The bounded-variation hypothesis is not needed.
-/

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap

namespace Mo364296

lemma continuous_fourier {g : ℝ → ℂ} (h1 : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h1

/-- Bridge: for `g ∈ L¹ ∩ L²` the pointwise Fourier transform agrees a.e. with the `L²` one. -/
lemma fourier_ae_eq_L2 {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    (𝓕 g) =ᵐ[volume] ((𝓕 (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq (continuous_fourier h1).locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro φ hφ hφs
  have hψs : HasCompactSupport (fun x => (φ x : ℂ)) := hφs.comp_left Complex.ofReal_zero
  have hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  set ψ : 𝓢(ℝ, ℂ) := hψs.toSchwartzMap hψd with hψ
  have key := congrArg (fun T : 𝓢'(ℝ, ℂ) => T ψ)
    (Lp.fourier_toTemperedDistribution_eq (h2.toLp g))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at key
  have e1 : ∀ x, φ x • 𝓕 g x = ψ x • 𝓕 g x := fun x => by
    simp [ψ, Complex.real_smul]
  have e2 : ∀ x, φ x • ((𝓕 (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x
      = ψ x • ((𝓕 (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x := fun x => by
    simp [ψ, Complex.real_smul]
  simp_rw [e1, e2, ← key]
  have hψi : Integrable (ψ : ℝ → ℂ) := ψ.integrable
  have sa := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner h1 hψi
  have hcalc : ∫ x, ψ x • 𝓕 g x = ∫ x, (𝓕 ψ) x • (h2.toLp g) x := calc
    ∫ x, ψ x • 𝓕 g x = ∫ x, 𝓕 g x • ψ x := by simp_rw [smul_eq_mul, mul_comm]
    _ = ∫ x, g x • 𝓕 (ψ : ℝ → ℂ) x := by simpa using! sa
    _ = ∫ x, (𝓕 ψ) x • (h2.toLp g) x := by
        apply integral_congr_ae
        filter_upwards [h2.coeFn_toLp] with x hx
        rw [hx, smul_eq_mul, smul_eq_mul, mul_comm, SchwartzMap.fourier_coe]
  exact hcalc

lemma memLp_fourier {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) : MemLp (𝓕 g) 2 :=
  (Lp.memLp _).ae_eq (fourier_ae_eq_L2 h1 h2).symm

theorem solve : type_of% @OMA.S_mo_364296.main := by
  intro f _ hcs hC1 _
  have hc : Continuous f := hC1.continuous
  have hd : Continuous (deriv f) := hC1.continuous_deriv le_rfl
  have hdcs : HasCompactSupport (deriv f) := hcs.deriv
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hcs
  have hdi : Integrable (deriv f) := hd.integrable_of_hasCompactSupport hdcs
  have hf2 : MemLp f 2 := hc.memLp_of_hasCompactSupport hcs
  have hd2 : MemLp (deriv f) 2 := hd.memLp_of_hasCompactSupport hdcs
  refine ⟨hdi, ?_⟩
  have hdiff : Differentiable ℝ f := hC1.differentiable one_ne_zero
  have hFd : 𝓕 (deriv f) = fun ξ : ℝ => (2 * Real.pi * I * ξ) • 𝓕 f ξ :=
    Real.fourier_deriv hfi hdiff hdi
  have A : MemLp (𝓕 f) 2 := memLp_fourier hfi hf2
  have B : MemLp (𝓕 (deriv f)) 2 := memLp_fourier hdi hd2
  -- weight
  have W : MemLp (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-(1 : ℝ))) 2 := by
    have hint : Integrable (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-(2 : ℝ))) :=
      integrable_one_add_norm (by norm_num)
    rw [memLp_two_iff_integrable_sq]
    · refine hint.congr (Filter.Eventually.of_forall fun ξ => ?_)
      have hpos : 0 < 1 + ‖ξ‖ := by positivity
      simp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
    · exact ((continuous_const.add continuous_norm).rpow_const
        (fun x => Or.inl (ne_of_gt (by positivity : (0:ℝ) < 1 + ‖x‖)))).aestronglyMeasurable
  have H : MemLp (fun ξ => ‖𝓕 f ξ‖ + ‖𝓕 (deriv f) ξ‖) 2 := A.norm.add B.norm
  have P : Integrable (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-(1 : ℝ)) * (‖𝓕 f ξ‖ + ‖𝓕 (deriv f) ξ‖)) :=
    W.integrable_mul H
  refine P.mono' (continuous_fourier hfi).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hpos : 0 < 1 + ‖ξ‖ := by positivity
  have hD : ‖𝓕 (deriv f) ξ‖ = 2 * Real.pi * ‖ξ‖ * ‖𝓕 f ξ‖ := by
    rw [hFd]; simp [abs_of_pos Real.pi_pos]
  rw [Real.rpow_neg_one, ← div_eq_inv_mul, le_div_iff₀ hpos, hD]
  have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [norm_nonneg (𝓕 f ξ), norm_nonneg ξ, mul_le_mul_of_nonneg_right h1
    (mul_nonneg (norm_nonneg ξ) (norm_nonneg (𝓕 f ξ)))]

end Mo364296

theorem OMA.solution : type_of% @OMA.S_mo_364296.main := Mo364296.solve
