import OMAStatements.S_mo_129312
import Mathlib

/-!
Transport matrices to the complete normed algebra `E = (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)` by
`T M = toLin' M`. Then `fixedPt Ω = Ring.inverse (T (Ω + λI)) w` for every `Ω` (both sides vanish
when the determinant does), `Ω ↦ T (Ω + λI)` is affine with linear part `H ↦ T H`, and the
derivative of `Ring.inverse` at a unit is `t ↦ -u⁻¹ t u⁻¹` (`hasFDerivAt_ringInverse`). So
`dr = -A⁻¹ H r`, and `dq = (2r - w) ⬝ dr = -(A⁻ᵀ (2r - w)) ⬝ (H r) = ∑ i j, (∇q)ᵢⱼ Hᵢⱼ`.
-/

open Matrix OMA.S_mo_129312

private noncomputable def T {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

private lemma T_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    T M v = M *ᵥ v := by
  simp [T, Matrix.toLin'_apply]

private lemma T_mul {N : ℕ} (M M' : Matrix (Fin N) (Fin N) ℝ) : T (M * M') = T M * T M' := by
  apply ContinuousLinearMap.ext; intro v
  show T (M * M') v = T M (T M' v)
  simp only [T_apply, mulVec_mulVec]

private lemma T_one (N : ℕ) : T (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  apply ContinuousLinearMap.ext; intro v
  show T 1 v = v
  simp only [T_apply, one_mulVec]

private lemma T_inj {N : ℕ} {M M' : Matrix (Fin N) (Fin N) ℝ} (h : T M = T M') : M = M' := by
  have : Matrix.toLin' M = Matrix.toLin' M' := by
    apply LinearMap.ext; intro v
    have := congrArg (fun S => S v) h
    simpa [T_apply, Matrix.toLin'_apply] using this
  exact Matrix.toLin'.injective this

private noncomputable def LinP (N : ℕ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) where
  toFun H := T (Matrix.of H)
  map_add' H K := by
    apply ContinuousLinearMap.ext; intro v
    rw [ContinuousLinearMap.add_apply, T_apply, T_apply, T_apply]
    show (Matrix.of H + Matrix.of K) *ᵥ v = _
    rw [add_mulVec]
  map_smul' c H := by
    apply ContinuousLinearMap.ext; intro v
    rw [ContinuousLinearMap.smul_apply, T_apply, T_apply, RingHom.id_apply]
    show (c • Matrix.of H) *ᵥ v = _
    rw [smul_mulVec]

private noncomputable def LinC (N : ℕ) :
    (Fin N → Fin N → ℝ) →L[ℝ] ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :=
  LinearMap.toContinuousLinearMap (LinP N)

private lemma LinC_apply {N : ℕ} (H : Fin N → Fin N → ℝ) : LinC N H = T (Matrix.of H) := by
  simp [LinC, LinP]

private lemma T_sys {N : ℕ} (lam : ℝ) (Ω : Fin N → Fin N → ℝ) :
    T (sysMat lam Ω) = LinC N Ω + lam • 1 := by
  apply ContinuousLinearMap.ext; intro v
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    LinC_apply, T_apply, T_apply, sysMat, add_mulVec, smul_mulVec, one_mulVec]

private lemma inv_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    Ring.inverse (T M) w = M⁻¹ *ᵥ w := by
  by_cases hM : IsUnit M.det
  · let u : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ))ˣ :=
      ⟨T M, T M⁻¹, by rw [← T_mul, mul_nonsing_inv _ hM, T_one],
        by rw [← T_mul, nonsing_inv_mul _ hM, T_one]⟩
    have : Ring.inverse (T M) = T M⁻¹ := Ring.inverse_unit u
    rw [this, T_apply]
  · have hnu : ¬ IsUnit (T M) := by
      rintro ⟨v, hv⟩
      let B : Matrix (Fin N) (Fin N) ℝ := LinearMap.toMatrix' (↑(↑v⁻¹ : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)))
      have hB : T B = ↑v⁻¹ := by
        apply ContinuousLinearMap.ext; intro x
        rw [T_apply, LinearMap.toMatrix'_mulVec]
        rfl
      have h1 : T (M * B) = T 1 := by
        rw [T_mul, hB, T_one, ← hv, Units.mul_inv]
      exact hM (isUnit_det_of_right_inverse (T_inj h1))
    rw [Ring.inverse_non_unit _ hnu, nonsing_inv_apply_not_isUnit _ hM, zero_mulVec]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_129312.main := by
  intro N lam w Ω hdet
  set A := sysMat lam Ω with hA
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨?_, ?_⟩
  · show w - A *ᵥ (A⁻¹ *ᵥ w) = 0
    rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec, sub_self]
  -- derivative of the fixed point
  let u : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ))ˣ :=
    ⟨T A, T A⁻¹, by rw [← T_mul, mul_nonsing_inv _ hAu, T_one],
      by rw [← T_mul, nonsing_inv_mul _ hAu, T_one]⟩
  have hL : HasFDerivAt (fun Ω' => T (sysMat lam Ω')) (LinC N) Ω := by
    have : (fun Ω' => T (sysMat lam Ω')) = fun Ω' => LinC N Ω' + lam • 1 := funext (T_sys lam)
    rw [this]
    exact (LinC N).hasFDerivAt.add_const _
  have hI := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp Ω hL
  have hR0 := (ContinuousLinearMap.apply ℝ (Fin N → ℝ) w).hasFDerivAt.comp Ω hI
  have hRfun : fixedPt lam w = fun Ω' => Ring.inverse (T (sysMat lam Ω')) w := by
    funext Ω'; rw [inv_eq]; rfl
  set Dr := (ContinuousLinearMap.apply ℝ (Fin N → ℝ) w).comp
    ((-ContinuousLinearMap.mulLeftRight ℝ _ (↑u⁻¹) (↑u⁻¹)).comp (LinC N)) with hDr
  have hR : HasFDerivAt (fixedPt lam w) Dr Ω := by
    rw [hRfun]; exact hR0
  have hDrH : ∀ H, Dr H = -(A⁻¹ *ᵥ (Matrix.of H *ᵥ fixedPt lam w Ω)) := by
    intro H
    rw [hDr]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.apply_apply, LinC_apply]
    show -(T A⁻¹ * T (Matrix.of H) * T A⁻¹) w = _
    rw [← T_mul, ← T_mul, T_apply, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  -- derivative of q
  have hRi : ∀ i, HasFDerivAt (fun Ω' => fixedPt lam w Ω' i)
      ((ContinuousLinearMap.proj i).comp Dr) Ω := fun i => hasFDerivAt_pi'.1 hR i
  have hqfun : q lam w = fun Ω' => ∑ i, (fixedPt lam w Ω' i * fixedPt lam w Ω' i -
      w i * fixedPt lam w Ω' i) := by
    funext Ω'
    simp only [q, dotProduct, Finset.sum_sub_distrib]
  have hq : HasFDerivAt (q lam w) (∑ i, ((fixedPt lam w Ω i) • (ContinuousLinearMap.proj i).comp Dr
      + (fixedPt lam w Ω i) • (ContinuousLinearMap.proj i).comp Dr
      - w i • (ContinuousLinearMap.proj i).comp Dr)) Ω := by
    rw [hqfun]
    have h1 := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
      ((hRi i).mul (hRi i)).sub ((hRi i).const_mul (w i))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Ω' => ?_)
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.mul_apply]
  refine ⟨hq.differentiableAt, fun H => ?_⟩
  rw [hq.fderiv]
  simp only [ContinuousLinearMap.sum_apply, Finset.sum_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hDrH]
  set r := fixedPt lam w Ω
  -- algebra
  have key : ∑ i, ∑ j, gradQ lam w Ω i j * H i j =
      -((((2 : ℝ) • r - w) ᵥ* A⁻¹) ⬝ᵥ (Matrix.of H *ᵥ r)) := by
    simp only [gradQ, mulVec_transpose]
    rw [← hA]
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [key, ← dotProduct_mulVec]
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
