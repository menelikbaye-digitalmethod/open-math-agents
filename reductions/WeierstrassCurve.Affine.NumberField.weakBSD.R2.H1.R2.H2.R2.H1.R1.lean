import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2
import Mathlib

/-! Weight-two modularity and local transport give the degree-one theta estimate. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1
-- Credit: @theopavlove

open Asymptotics Complex Filter IsDedekindDomain NumberField Set
open scoped MatrixGroups ModularForm Topology

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1

lemma eulerProduct_reindex {ι κ : Type*} (e : ι ≃ κ) (f : κ → ArithmeticFunction ℤ) :
    ArithmeticFunction.eulerProduct (fun i ↦ f (e i)) = ArithmeticFunction.eulerProduct f := by
  unfold ArithmeticFunction.eulerProduct
  refine @Equiv.tprod_eq _ _ _ _ ?_ e f

lemma theta_axis_from_cusp (E : WeierstrassCurve.Affine ℚ) {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (ha : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ)) =
      f (UpperHalfPlane.ofComplex (I * ↑(x / (2 * Real.pi)))) := by
  let z := UpperHalfPlane.ofComplex (I * ↑(x / (2 * Real.pi)))
  have hden : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hip : 0 < (I * ↑(x / (2 * Real.pi)) : ℂ).im := by
    simpa only [I_mul_im, ofReal_re] using div_pos hx hden
  have hpar : Function.Periodic.qParam 1 (z : ℂ) = ↑(Real.exp (-x)) := by
    rw [Function.Periodic.qParam, ofReal_exp]
    congr 1
    simp only [z, UpperHalfPlane.ofComplex_apply_of_im_pos hip, ofReal_one, div_one,
      ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_neg]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring_nf
    simp [I_sq]
  have hp : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  have hq := ModularForm.hasSum_qExpansion f one_pos hp z
  rw [← hq.tsum_eq]
  apply tsum_congr
  intro n
  rw [hpar, ← ofReal_pow, ← Real.exp_nat_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [CuspFormClass.qExpansion_coeff_zero f one_pos hp]
    simp
  · rw [ha n hn, mul_neg]

lemma rescale_zero {g : ℝ → ℂ} {c : ℝ} (hc : 0 < c) {r : ℝ}
    (h : g =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r)) :
    (fun x : ℝ ↦ g (x / c)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) := by
  have hT : Tendsto (fun x : ℝ ↦ x / c) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : ContinuousAt (fun x : ℝ ↦ x / c) 0 := by fun_prop
      simpa only [zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
      exact div_pos hx hc
  obtain ⟨C, hC⟩ := (h.comp_tendsto hT).bound
  refine IsBigO.of_bound (C * c ^ (-r)) ?_
  filter_upwards [hC, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hbound hx
  change 0 < x at hx
  change ‖g (x / c)‖ ≤ C * ‖(x / c) ^ r‖ at hbound
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_pos hx hc).le _), Real.div_rpow hx.le hc.le] at hbound
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hc.le]
  convert hbound using 1
  ring

lemma theta_flat_from_cusp (E : WeierstrassCurve.Affine ℚ) {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (ha : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (r : ℝ) :
    (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ))
      =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) := by
  have he := (CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) f).hf_zero r
  change (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (I * t))) =O[𝓝[>] 0] (fun t ↦ t ^ r) at he
  apply (rescale_zero (mul_pos (by norm_num : 0 < (2 : ℝ)) Real.pi_pos) he).congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  exact (theta_axis_from_cusp E f ha hx).symm

/-- Rational modularity with the Fourier coefficients taken at the width-one cusp. -/
def H1 : Prop := ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic],
  ∃ N : ℕ, ∃ _ : NeZero N,
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)

/-- Local Euler factors are unchanged under transport of a model to an isomorphic rational field. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (e : K ≃+* ℚ),
    ∀ p : HeightOneSpectrum (𝓞 K),
      let q := (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)) p
      let A := E.map e.toRingHom
      (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) =
        (A.baseChange (q.adicCompletion ℚ)).localEulerFactor (q.adicCompletionIntegers ℚ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.H1 := by
  intro hmod hlocal K _ _ _ E _ hd r
  let e : K ≃+* ℚ := (RingEquiv.ofBijective (algebraMap ℚ K)
    ((Algebra.finrank_eq_one_iff_bijective_algebraMap (F := ℚ) (E := K)).mp hd)).symm
  let A := E.map e.toRingHom
  let _ : A.IsElliptic := by dsimp [A]; infer_instance
  let φ := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  let F (q : HeightOneSpectrum (𝓞 ℚ)) :=
    (A.baseChange (q.adicCompletion ℚ)).localEulerFactor (q.adicCompletionIntegers ℚ)
  have hcoeff : E.LFunction = A.LFunction := by
    unfold WeierstrassCurve.LFunction
    calc
      _ = ArithmeticFunction.eulerProduct (fun p ↦ F (φ p)) := by
        congr 1
        funext p
        exact hlocal K E e p
      _ = _ := eulerProduct_reindex φ F
  obtain ⟨N, hN, f, hf⟩ := hmod A
  let _ : NeZero N := hN
  rw [hcoeff]
  exact theta_flat_from_cusp A f hf r

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1
