import OMAStatements.S_mo_486401

/-!
# Disproof of non-negative Shannon-Whittaker interpolation formula (MathOverflow 486401)

For any `α ∈ (0, 1)`, we construct a Schwartz function `f : ℝ → ℝ` (hence continuous and
integrable) whose Fourier transform has support in `[-1/2, 1/2]`, such that `f (α * n) ≥ 0`
for every `n : ℤ` while `f (α / 2) < 0`. Concretely, starting from an even smooth bump
function `b` supported in `[-1/8, 1/8]` and `Φ = b ⋆ b` supported in `[-1/4, 1/4]`, we take
`g x = (𝓕⁻ Φ x).re = (𝓕⁻ b x).re ^ 2 ≥ 0` and set
`f x = ((x - α / 2) ^ 2 - α ^ 2 / 8) * g (x - α / 2)`.
At every integer sample `α * n`, `(α * n - α / 2) ^ 2 ≥ α ^ 2 / 4 > α ^ 2 / 8`, so `f (α * n) ≥ 0`;
for any `h ≥ 0`, every term `h (α / 2 - α * n) * f (α * n)` is non-negative, making their
`tsum` non-negative, contradicting `f (α / 2) < 0`.
-/

namespace OMA.Mo486401Proof

open MeasureTheory Real Complex SchwartzMap
open scoped FourierTransform LineDeriv Convolution

private noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def phi : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private noncomputable def phiConv : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) phi phi

private noncomputable def psi (c : ℝ) : 𝓢(ℝ, ℂ) :=
  ((-(4 * π ^ 2)⁻¹ : ℝ) : ℂ) • (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} phiConv)) - (c : ℂ) • phiConv

private lemma phi_apply (x : ℝ) : phi x = (bump x : ℂ) := rfl

private lemma fourierInv_phi_im (x : ℝ) : (𝓕⁻ phi x).im = 0 := by
  have him : starRingEnd ℂ (𝓕⁻ phi x) = 𝓕⁻ phi x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul, ← Complex.conjCLE_apply,
      ← Complex.conjCLE.integral_comp_comm]
    trans ∫ v : ℝ, cexp (↑(-2 * π * (-v) * -x) * I) • phi (-v)
    · refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      rw [Complex.conjCLE_apply, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, phi_apply, phi_apply, bump.neg,
        Complex.conj_ofReal]
      congr 2
      push_cast
      ring
    · exact integral_neg_eq_self (fun v : ℝ => cexp (↑(-2 * π * v * -x) * I) • phi v) volume
  exact Complex.conj_eq_iff_im.mp him

private lemma fourierInv_phi_zero_pos : 0 < (𝓕⁻ phi 0).re := by
  have hEq : 𝓕⁻ phi 0 = ((∫ v : ℝ, bump v : ℝ) : ℂ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul]
    simp_rw [neg_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
      phi_apply]
    exact integral_ofReal
  rw [hEq, Complex.ofReal_re]
  refine bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    bump.hasCompactSupport bump.nonneg' (x := 0) ?_
  rw [bump.one_of_mem_closedBall]
  · exact one_ne_zero
  · simp [bump]

private lemma fourierInv_phiConv_eq (x : ℝ) :
    𝓕⁻ phiConv x = (((𝓕⁻ phi x).re ^ 2 : ℝ) : ℂ) := by
  have hRe : 𝓕⁻ phi x = ((𝓕⁻ phi x).re : ℂ) := Complex.ext rfl (fourierInv_phi_im x)
  calc
    𝓕⁻ phiConv x = 𝓕 phiConv (-x) := rfl
    _ = 𝓕 phi (-x) * 𝓕 phi (-x) := by
        rw [phiConv, SchwartzMap.fourier_convolution]
        rfl
    _ = 𝓕⁻ phi x * 𝓕⁻ phi x := rfl
    _ = (((𝓕⁻ phi x).re ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hRe]
        rw [← sq, ← Complex.ofReal_pow]

private lemma fourierInv_lineDeriv_one (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕⁻ (∂_{(1 : ℝ)} F) x = -(2 * π * Complex.I) * (x : ℂ) * 𝓕⁻ F x := by
  have htg : Function.HasTemperateGrowth (inner ℝ · (1 : ℝ)) := by fun_prop
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  change -(2 * π * Complex.I) * (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) (𝓕⁻ F) x) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  simp [Complex.real_smul, mul_assoc]

private lemma fourierInv_psi_eq (c x : ℝ) :
    𝓕⁻ (psi c) x = (((x ^ 2 - c) * (𝓕⁻ phi x).re ^ 2 : ℝ) : ℂ) := by
  have hsub : 𝓕⁻ (psi c) x =
      ((-(4 * π ^ 2)⁻¹ : ℝ) : ℂ) * 𝓕⁻ (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} phiConv)) x -
        (c : ℂ) * 𝓕⁻ phiConv x := by
    change (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)
      (((-(4 * π ^ 2)⁻¹ : ℝ) : ℂ) • (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} phiConv)) -
        (c : ℂ) • phiConv)) x = _
    rw [map_sub, map_smul, map_smul]
    rfl
  rw [hsub, fourierInv_lineDeriv_one, fourierInv_lineDeriv_one, fourierInv_phiConv_eq]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (-(2 * (π : ℂ) * I)) * (-(2 * (π : ℂ) * I)) = -(4 * (π : ℂ) ^ 2) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  calc
    ((-(4 * π ^ 2)⁻¹ : ℝ) : ℂ) *
          (-(2 * ↑π * I) * ↑x * (-(2 * ↑π * I) * ↑x * (((𝓕⁻ phi x).re ^ 2 : ℝ) : ℂ))) -
        ↑c * (((𝓕⁻ phi x).re ^ 2 : ℝ) : ℂ)
        = (-(4 * (π : ℂ) ^ 2)⁻¹ * (-(2 * ↑π * I) * -(2 * ↑π * I)) * ↑x ^ 2 - ↑c) *
            (((𝓕⁻ phi x).re ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
    _ = (((x ^ 2 - c) * (𝓕⁻ phi x).re ^ 2 : ℝ) : ℂ) := by
          rw [hI]
          field_simp [hpi]
          push_cast
          ring

private lemma phiConv_eq_zero_of_notMem {y : ℝ} (hy : y ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    phiConv y = 0 := by
  rw [phiConv, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  have hy_abs : 1 / 2 < |y| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with h | h <;> rw [lt_abs] <;> [right; left] <;> linarith
  by_cases ht : 1 / 8 ≤ |t|
  · have hzero : bump t = 0 := bump.zero_of_le_dist (by simpa [Real.dist_eq, bump] using ht)
    simp [phi_apply, hzero]
  · push Not at ht
    have hyt : 1 / 8 ≤ |y - t| := by
      have := abs_sub_abs_le_abs_sub y t
      linarith
    have hzero : bump (y - t) = 0 :=
      bump.zero_of_le_dist (by simpa [Real.dist_eq, bump] using hyt)
    simp [phi_apply, hzero]

private lemma tsupport_phiConv_subset :
    tsupport (phiConv : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  refine closure_minimal (fun y hy => ?_) isClosed_Icc
  by_contra hnot
  exact hy (phiConv_eq_zero_of_notMem hnot)

private lemma psi_eq_zero_of_notMem (c : ℝ) {ξ : ℝ}
    (hξ : ξ ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : psi c ξ = 0 := by
  have h1 : phiConv ξ = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hξ (tsupport_phiConv_subset h)
  have h2 : (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} phiConv)) ξ = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => hξ (tsupport_phiConv_subset ?_)
    exact (tsupport_lineDerivOp_subset _ _).trans (tsupport_lineDerivOp_subset _ _) h
  simp [psi, h1, h2]

end OMA.Mo486401Proof

section

open scoped FourierTransform

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486401.main) := by
  rintro ⟨α, ⟨hα_pos, _⟩, h, hh_nonneg, hh_interp⟩
  let c : ℝ := α ^ 2 / 8
  let ψ := OMA.Mo486401Proof.psi c
  let f : ℝ → ℝ := fun t => (𝓕⁻ ψ (t - α / 2)).re
  have hf_coe : ∀ t : ℝ, (f t : ℂ) = 𝓕⁻ ψ (t - α / 2) := fun t => by
    have him : (𝓕⁻ ψ (t - α / 2)).im = 0 := by
      rw [OMA.Mo486401Proof.fourierInv_psi_eq]
      exact Complex.ofReal_im _
    exact Complex.ext rfl him.symm
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp ((𝓕⁻ ψ).continuous.comp (continuous_id.sub continuous_const))
  have hf_int : MeasureTheory.Integrable f :=
    Complex.reCLM.integrable_comp ((𝓕⁻ ψ).integrable.comp_sub_right (α / 2))
  have hf_supp :
      Function.support (𝓕 (fun t : ℝ => (f t : ℂ))) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro ξ hξ
    by_contra hnot
    apply hξ
    have hfour :
        𝓕 (fun t : ℝ => (f t : ℂ)) ξ =
          Complex.exp (↑(-Real.pi * α * ξ) * Complex.I) * ψ ξ := by
      simp_rw [hf_coe]
      rw [Real.fourier_real_eq_integral_exp_smul]
      calc
        ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • 𝓕⁻ ψ (t - α / 2)
            = ∫ u : ℝ,
                Complex.exp (↑(-2 * Real.pi * (u + α / 2) * ξ) * Complex.I) • 𝓕⁻ ψ u := by
              rw [← MeasureTheory.integral_add_right_eq_self
                (fun t => Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • 𝓕⁻ ψ (t - α / 2))
                (α / 2)]
              simp_rw [add_sub_cancel_right]
        _ = ∫ u : ℝ,
              Complex.exp (↑(-Real.pi * α * ξ) * Complex.I) *
                (Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) • 𝓕⁻ ψ u) := by
              refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun u => ?_)
              simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
              congr 2
              push_cast
              ring
        _ = Complex.exp (↑(-Real.pi * α * ξ) * Complex.I) * 𝓕 (𝓕⁻ ψ) ξ := by
              rw [MeasureTheory.integral_const_mul, ← Real.fourier_real_eq_integral_exp_smul]
              rfl
        _ = Complex.exp (↑(-Real.pi * α * ξ) * Complex.I) * ψ ξ := by
              rw [FourierInvPair.fourier_fourierInv_eq]
    rw [hfour, OMA.Mo486401Proof.psi_eq_zero_of_notMem c hnot, mul_zero]
  have hf_nonneg : ∀ n : ℤ, 0 ≤ f (α * (n : ℝ)) := fun n => by
    simp only [f]
    rw [OMA.Mo486401Proof.fourierInv_psi_eq, Complex.ofReal_re]
    refine mul_nonneg ?_ (sq_nonneg _)
    have hodd : (1 : ℝ) ≤ |(2 * (n : ℝ) - 1)| := by
      have hz : (2 * n - 1 : ℤ) ≠ 0 := by omega
      have : (1 : ℤ) ≤ |2 * n - 1| := Int.one_le_abs hz
      exact_mod_cast this
    have hsq : (1 / 4 : ℝ) ≤ ((n : ℝ) - 1 / 2) ^ 2 := by
      have : (1 : ℝ) ≤ (2 * (n : ℝ) - 1) ^ 2 := by nlinarith [sq_abs (2 * (n : ℝ) - 1)]
      nlinarith
    have hdiff : α * (n : ℝ) - α / 2 = α * ((n : ℝ) - 1 / 2) := by ring
    rw [hdiff, mul_pow]
    dsimp only [c]
    nlinarith [sq_nonneg α]
  have hf_neg : f (α / 2) < 0 := by
    simp only [f, sub_self]
    rw [OMA.Mo486401Proof.fourierInv_psi_eq, Complex.ofReal_re]
    have hc : 0 < c := by positivity
    have hg : 0 < (𝓕⁻ OMA.Mo486401Proof.phi 0).re ^ 2 :=
      sq_pos_of_pos OMA.Mo486401Proof.fourierInv_phi_zero_pos
    nlinarith
  have hsum : 0 ≤ f (α / 2) := by
    rw [hh_interp f hf_cont hf_int hf_supp (α / 2)]
    exact tsum_nonneg fun n => mul_nonneg (hh_nonneg _) (hf_nonneg n)
  linarith

end
