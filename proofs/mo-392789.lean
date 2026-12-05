import OMAStatements.S_mo_392789
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proof of OMA.S_mo_392789.main

Asymptotic derivative of `tr(T(λ) log T(λ))` along a segment of density matrices
`T(λ) = T₁ + λ (T₂ - T₁)` as `λ → 0⁺`:
`deriv f λ = tr(P_{ker T₁} T₂) * log λ + O(1)`.

Source: MathOverflow 392789 (Derivative of trace).
Statement credit: upstream `statements/mo-392789.lean`.

Proof overview:
1. Simultaneous orthogonal reduction: diagonalize `T₁`, then diagonalize the `ker T₁`
   block of `T₂` without disturbing `T₁`. Rows and columns in `ker T₁ ∩ ker T₂` vanish
   identically for both matrices, so restricting to the active support `S` leaves
   `spectralEntropy` unchanged and preserves `kerProjTrace T₁ T₂`.
2. Balakrishnan/Loewner integral representation on positive definite symmetric matrices:
   for `μ > 0`, `∫_0^∞ (1/(1+t) - 1/(t+μ)) dt = log μ` and
   `∫_0^∞ (1/(1+t) - t/(t+μ)^2) dt = log μ + 1`.
   Hence `spectralEntropy A = ∫_0^∞ tr(A/(1+t) - I + t (t I + A)⁻¹) dt`.
3. Differentiation under the integral sign on `(0, 1)` yields
   `deriv f λ = tr((B₂ - B₁) * matLog (B(λ)))` since `tr(B₂ - B₁) = 0`.
4. Operator monotonicity of `matLog` (from `0 < X ≤ Y → (t I + Y)⁻¹ ≤ (t I + X)⁻¹`
   under the integral) applied to the elementary two-sided Loewner sandwich
   `(1/2) D(λ) ≤ B(λ) ≤ K₂ D(λ)` with diagonal `D(λ)` bounds
   `tr(B₁ * matLog (B(λ))) = O(1)` and
   `tr(B₂ * matLog (B(λ))) = kerProjTrace T₁ T₂ * log λ + O(1)`.
-/

namespace MO392789Proof

open Matrix MeasureTheory Filter Topology Set
open scoped BigOperators Matrix

/-! ## Section 1: Basic improper scalar integrals on `(0, ∞)` -/

private lemma hasDerivAt_neg_inv_add {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ => -(1 / (x + μ))) (1 / (t + μ) ^ 2) t := by
  have htc : t + μ ≠ 0 := by linarith
  have hd : HasDerivAt (fun x : ℝ => x + μ) 1 t := (hasDerivAt_id t).add_const μ
  have h1 : HasDerivAt (fun x : ℝ => -(1 / (x + μ))) (-(-(1 : ℝ) / (t + μ) ^ 2)) t :=
    (hd.inv htc).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [one_div])
  convert h1 using 1
  ring

private lemma integrableOn_inv_add_sq_unit {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ => 1 / (t + μ) ^ 2) (Ioi 0) volume := by
  refine integrableOn_Ioi_deriv_of_nonneg' (l := 0)
    (fun t ht => hasDerivAt_neg_inv_add hμ ht)
    (fun t ht => by positivity) ?_
  have h1 : Tendsto (fun t : ℝ => 1 / (t + μ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  simpa using h1.neg

private lemma integrableOn_inv_one_add_sq :
    IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi 0) volume := by
  refine IntegrableOn.congr_fun (integrableOn_inv_add_sq_unit zero_lt_one) ?_ measurableSet_Ioi
  intro t _; simp [add_comm]

private lemma integrableOn_inv_add_pos_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => 1 / ((1 + t) * (t + c))) (Ioi 0) volume := by
  let K : ℝ := max 1 (1 / c)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (integrableOn_inv_one_add_sq.const_mul K).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.div ?_ (mul_ne_zero (by linarith) (by linarith))
    exact (continuousAt_const.add continuousAt_id).mul (continuousAt_id.add continuousAt_const)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have h1t : 0 < 1 + t := by linarith
    have htc : 0 < t + c := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle : 1 + t ≤ K * (t + c) := by
      have h1 : 1 ≤ K * c := by
        have : 1 / c ≤ K := le_max_right _ _
        rwa [div_le_iff₀ hc] at this
      have h2 : 1 ≤ K := le_max_left _ _
      nlinarith
    have hmul : (1 + t) * (1 + t) ≤ K * ((1 + t) * (t + c)) := by nlinarith
    have hdiv : 1 / ((1 + t) * (t + c)) ≤ K * (1 / (1 + t) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hdiv

private lemma integral_log_kernel {μ : ℝ} (hμ : 0 < μ) :
    (∫ t in Ioi (0 : ℝ), (1 / (1 + t) - 1 / (t + μ))) = Real.log μ := by
  let F : ℝ → ℝ := fun t => Real.log ((1 + t) / (t + μ))
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (1 / (1 + t) - 1 / (t + μ)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1t : 0 < 1 + t := by linarith
    have htc : 0 < t + μ := by linarith
    have hF : ∀ᶠ x in 𝓝 t, F x = Real.log (1 + x) - Real.log (x + μ) := by
      filter_upwards [IsOpen.mem_nhds (isOpen_Ioi) (show -min 1 μ / 2 < t by
        have : 0 < min 1 μ := lt_min zero_lt_one hμ
        linarith)] with x hx
      have h1x : 0 < 1 + x := by
        have : min 1 μ ≤ 1 := min_le_left _ _
        linarith [Set.mem_Ioi.mp hx]
      have hcx : 0 < x + μ := by
        have : min 1 μ ≤ μ := min_le_right _ _
        linarith [Set.mem_Ioi.mp hx]
      exact Real.log_div h1x.ne' hcx.ne'
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa [one_div] using this.log h1t.ne'
    have hd2 : HasDerivAt (fun x => Real.log (x + μ)) (1 / (t + μ)) t := by
      have := (hasDerivAt_id t).add_const μ
      simpa [one_div] using this.log htc.ne'
    exact (hd1.sub hd2).congr_of_eventuallyEq hF
  have hint : IntegrableOn (fun t : ℝ => 1 / (1 + t) - 1 / (t + μ)) (Ioi 0) volume := by
    have heq : EqOn (fun t : ℝ => 1 / (1 + t) - 1 / (t + μ))
        (fun t : ℝ => (μ - 1) * (1 / ((1 + t) * (t + μ)))) (Ioi 0) := by
      intro t ht
      have h1t : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
      have htc : (t + μ : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
      field_simp [h1t, htc]
      ring
    exact IntegrableOn.congr_fun ((integrableOn_inv_add_pos_sq hμ).const_mul (μ - 1))
      (fun t ht => (heq ht).symm) measurableSet_Ioi
  have htend : Tendsto F atTop (𝓝 0) := by
    have hq : Tendsto (fun t : ℝ => (1 + t) / (t + μ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => (1 / t + 1) / (1 + μ / t)) atTop
          (𝓝 ((0 + 1) / (1 + 0))) := by
        refine Tendsto.div ?_ ?_ (by norm_num)
        · exact (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
        · exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [zero_add, add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have ht0 : t ≠ 0 := ht.ne'
      have htc : t + μ ≠ 0 := by linarith
      field_simp [ht0, htc]
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    simpa [F, Function.comp_def, Real.log_one] using hcomp
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [F, add_zero, zero_add, Real.log_div one_ne_zero hμ.ne', Real.log_one]
  ring

private lemma integrableOn_log_kernel {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ => 1 / (1 + t) - 1 / (t + μ)) (Ioi 0) volume := by
  have heq : EqOn (fun t : ℝ => 1 / (1 + t) - 1 / (t + μ))
      (fun t : ℝ => (μ - 1) * (1 / ((1 + t) * (t + μ)))) (Ioi 0) := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have htc : (t + μ : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    field_simp [h1t, htc]
    ring
  exact IntegrableOn.congr_fun ((integrableOn_inv_add_pos_sq hμ).const_mul (μ - 1))
    (fun t ht => (heq ht).symm) measurableSet_Ioi

private lemma integral_inv_add_sq {μ : ℝ} (hμ : 0 < μ) :
    (∫ t in Ioi (0 : ℝ), μ / (t + μ) ^ 2) = 1 := by
  have heq : EqOn (fun t : ℝ => μ / (t + μ) ^ 2) (fun t : ℝ => μ * (1 / (t + μ) ^ 2)) (Ioi 0) :=
    fun t _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  have htend : Tendsto (fun t : ℝ => -(1 / (t + μ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 / (t + μ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using h1.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hasDerivAt_neg_inv_add hμ ht)
    (integrableOn_inv_add_sq_unit hμ) htend]
  simp [zero_add, mul_inv_cancel₀ hμ.ne']

private lemma integrableOn_inv_add_sq {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ => μ / (t + μ) ^ 2) (Ioi 0) volume := by
  refine IntegrableOn.congr_fun ((integrableOn_inv_add_sq_unit hμ).const_mul μ) ?_ measurableSet_Ioi
  intro t _; ring

private lemma integral_deriv_kernel {μ : ℝ} (hμ : 0 < μ) :
    (∫ t in Ioi (0 : ℝ), (1 / (1 + t) - t / (t + μ) ^ 2)) = Real.log μ + 1 := by
  have heq : EqOn (fun t : ℝ => 1 / (1 + t) - t / (t + μ) ^ 2)
      (fun t : ℝ => (1 / (1 + t) - 1 / (t + μ)) + μ / (t + μ) ^ 2) (Ioi 0) := by
    intro t ht
    have htc : (t + μ : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    field_simp [htc]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_add (integrableOn_log_kernel hμ) (integrableOn_inv_add_sq hμ),
    integral_log_kernel hμ, integral_inv_add_sq hμ]

private lemma integrableOn_deriv_kernel {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ => 1 / (1 + t) - t / (t + μ) ^ 2) (Ioi 0) volume := by
  have heq : EqOn (fun t : ℝ => 1 / (1 + t) - t / (t + μ) ^ 2)
      (fun t : ℝ => (1 / (1 + t) - 1 / (t + μ)) + μ / (t + μ) ^ 2) (Ioi 0) := by
    intro t ht
    have htc : (t + μ : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    field_simp [htc]
    ring
  exact IntegrableOn.congr_fun ((integrableOn_log_kernel hμ).add (integrableOn_inv_add_sq hμ))
    (fun t ht => (heq ht).symm) measurableSet_Ioi

private lemma integral_entropy_kernel {μ : ℝ} (hμ : 0 < μ) :
    (∫ t in Ioi (0 : ℝ), (μ / (1 + t) - 1 + t / (t + μ))) = μ * Real.log μ := by
  have heq : EqOn (fun t : ℝ => μ / (1 + t) - 1 + t / (t + μ))
      (fun t : ℝ => μ * (1 / (1 + t) - 1 / (t + μ))) (Ioi 0) := by
    intro t ht
    have htc : (t + μ : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    field_simp [htc]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, integral_log_kernel hμ]

private lemma integrableOn_entropy_kernel {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ => μ / (1 + t) - 1 + t / (t + μ)) (Ioi 0) volume := by
  have heq : EqOn (fun t : ℝ => μ / (1 + t) - 1 + t / (t + μ))
      (fun t : ℝ => μ * (1 / (1 + t) - 1 / (t + μ))) (Ioi 0) := by
    intro t ht
    have htc : (t + μ : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    field_simp [htc]
    ring
  exact IntegrableOn.congr_fun ((integrableOn_log_kernel hμ).const_mul μ)
    (fun t ht => (heq ht).symm) measurableSet_Ioi

/-! ## Section 2: Real symmetric matrix helpers, `matLog`, and operator monotonicity -/

private lemma isHermitian_iff_transpose_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  rfl

private lemma isHermitian_diagonal_real {m : ℕ} (d : Fin m → ℝ) :
    (diagonal d).IsHermitian := by
  rw [isHermitian_iff_transpose_eq]; simp

private lemma posSemidef_diagonal_real {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagonal_real d, fun x => ?_⟩
  simp only [star_trivial, dotProduct, mulVec_diagonal]
  refine Finset.sum_nonneg fun i _ => ?_
  have : x i * (d i * x i) = d i * (x i) ^ 2 := by ring
  rw [this]; exact mul_nonneg (hd i) (sq_nonneg _)

private lemma isHermitian_smul_real {m : ℕ} (c : ℝ) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [isHermitian_iff_transpose_eq]
  have hAt : Aᵀ = A := hA.eq
  simp [hAt]

private lemma posDef_diagonal_real {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagonal_real d, fun x hx => ?_⟩
  simp only [star_trivial, dotProduct, mulVec_diagonal]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, x i₀ ≠ 0 := Function.ne_iff.mp hx
  have hterm : 0 < x i₀ * (d i₀ * x i₀) := by
    have : x i₀ * (d i₀ * x i₀) = d i₀ * (x i₀) ^ 2 := by ring
    rw [this]; exact mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)
  have hle : x i₀ * (d i₀ * x i₀) ≤ ∑ i : Fin m, x i * (d i * x i) :=
    Finset.single_le_sum (f := fun i => x i * (d i * x i)) (fun i _ => by
      have : x i * (d i * x i) = d i * (x i) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hd i).le (sq_nonneg _)) (Finset.mem_univ i₀)
  linarith

private lemma dotProduct_conj_diagonal {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (d : Fin m → ℝ) (v : Fin m → ℝ) :
    dotProduct v ((U * diagonal d * Uᵀ).mulVec v) =
      ∑ i : Fin m, (Uᵀ.mulVec v i) ^ 2 * d i := by
  have h1 : dotProduct v (U.mulVec (diagonal d *ᵥ (Uᵀ *ᵥ v))) =
      dotProduct (Uᵀ *ᵥ v) (diagonal d *ᵥ (Uᵀ *ᵥ v)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h1]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma dotProduct_orthog {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hUU : U * Uᵀ = 1) (v : Fin m → ℝ) :
    ∑ i : Fin m, (Uᵀ.mulVec v i) ^ 2 = dotProduct v v := by
  have h := dotProduct_conj_diagonal U (fun _ => 1) v
  simp only [diagonal_one, hUU, one_mulVec, mul_one] at h
  exact h.symm

private lemma conj_diag_entry {m : ℕ} (U Q : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    (Uᵀ * Q * U) i i =
      dotProduct (U.mulVec (Pi.single i 1)) (Q.mulVec (U.mulVec (Pi.single i 1))) := by
  have h1 : dotProduct (U.mulVec (Pi.single i 1)) (Q.mulVec (U.mulVec (Pi.single i 1))) =
      dotProduct (Pi.single i 1) ((Uᵀ * Q * U).mulVec (Pi.single i 1)) := by
    conv_rhs =>
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, Matrix.transpose_transpose]
  rw [h1, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

private lemma smul_one_eq_conj_diagonal {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hUU : U * Uᵀ = 1) (c : ℝ) :
    c • (1 : Matrix (Fin m) (Fin m) ℝ) = U * diagonal (fun _ => c) * Uᵀ := by
  have hd : diagonal (fun _ : Fin m => c) = c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]

private lemma spectral_decomp {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
    A = U * diagonal hA.eigenvalues * Uᵀ ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  intro U
  have h1 : A = U * diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have h2 : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h3 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  exact ⟨h1, h2, h3⟩

/-- Matrix logarithm of a real Hermitian matrix (meaningful when positive definite). -/
private noncomputable def matLog {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if h : A.IsHermitian then
    (h.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      diagonal (fun i => Real.log (h.eigenvalues i)) *
      (h.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ
  else 0

private lemma matLog_isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    (matLog A).IsHermitian := by
  rw [isHermitian_iff_transpose_eq, matLog, dif_pos hA]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma resolvent_eq_conj_diagonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    let U : Matrix (Fin m) (Fin m) ℝ := hA.isHermitian.eigenvectorUnitary
    (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹ =
      U * diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
  intro U
  obtain ⟨hspec, hUU, hUtU⟩ := spectral_decomp hA.isHermitian
  have hpos : ∀ i, t + hA.isHermitian.eigenvalues i ≠ 0 := fun i =>
    (add_pos_of_nonneg_of_pos ht (hA.eigenvalues_pos i)).ne'
  have hmul : (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A) *
      (U * diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ) = 1 := by
    have hsum : t • (1 : Matrix (Fin m) (Fin m) ℝ) + A =
        U * diagonal (fun i => t + hA.isHermitian.eigenvalues i) * Uᵀ := by
      have h1 : t • (1 : Matrix (Fin m) (Fin m) ℝ) =
          U * diagonal (fun _ => t) * Uᵀ := smul_one_eq_conj_diagonal hUU t
      calc t • (1 : Matrix (Fin m) (Fin m) ℝ) + A
          = U * diagonal (fun _ => t) * Uᵀ +
              U * diagonal hA.isHermitian.eigenvalues * Uᵀ := by rw [h1, ← hspec]
        _ = U * (diagonal (fun _ => t) + diagonal hA.isHermitian.eigenvalues) * Uᵀ := by
              rw [mul_add, add_mul]
        _ = U * diagonal (fun i => t + hA.isHermitian.eigenvalues i) * Uᵀ := by
              rw [← diagonal_add]
    rw [hsum]
    calc U * diagonal (fun i => t + hA.isHermitian.eigenvalues i) * Uᵀ *
          (U * diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ)
        = U * diagonal (fun i => t + hA.isHermitian.eigenvalues i) * (Uᵀ * U) *
          diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => t + hA.isHermitian.eigenvalues i) *
          diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
            rw [diagonal_mul_diagonal]
            have : (fun i => (t + hA.isHermitian.eigenvalues i) *
                (t + hA.isHermitian.eigenvalues i)⁻¹) = fun _ => (1 : ℝ) := by
              ext i; exact mul_inv_cancel₀ (hpos i)
            rw [this, diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  exact Matrix.inv_eq_right_inv hmul

private lemma posDef_add_smul_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  have hH : (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A).IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    have hAt : Aᵀ = A := hA.isHermitian.eq
    simp [hAt]
  refine ⟨hH, fun x hx => ?_⟩
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hxx : 0 ≤ dotProduct x x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hAx : 0 < dotProduct x (A.mulVec x) := by
    simpa using hA.dotProduct_mulVec_pos hx
  nlinarith

private lemma isUnit_det_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    IsUnit A.det :=
  isUnit_iff_ne_zero.mpr hA.det_pos.ne'

private lemma posDef_mul_inv {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_det_of_posDef hA)

private lemma posDef_inv_mul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_det_of_posDef hA)

private lemma dotProduct_matLog_eq_integral {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (v : Fin m → ℝ) :
    dotProduct v ((matLog A).mulVec v) =
      ∫ t in Ioi (0 : ℝ),
        (dotProduct v v / (1 + t) -
          dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹.mulVec v)) := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.isHermitian.eigenvectorUnitary
  obtain ⟨_, hUU, _⟩ := spectral_decomp hA.isHermitian
  let w : Fin m → ℝ := Uᵀ.mulVec v
  have hvv : dotProduct v v = ∑ i : Fin m, (w i) ^ 2 := (dotProduct_orthog hUU v).symm
  have hlog : dotProduct v ((matLog A).mulVec v) =
      ∑ i : Fin m, (w i) ^ 2 * Real.log (hA.isHermitian.eigenvalues i) := by
    rw [matLog, dif_pos hA.isHermitian]
    exact dotProduct_conj_diagonal U (fun i => Real.log (hA.isHermitian.eigenvalues i)) v
  have hres : EqOn (fun t : ℝ =>
      dotProduct v v / (1 + t) -
        dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹.mulVec v))
      (fun t : ℝ => ∑ i : Fin m, (w i) ^ 2 *
        (1 / (1 + t) - 1 / (t + hA.isHermitian.eigenvalues i))) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [resolvent_eq_conj_diagonal hA ht.le, dotProduct_conj_diagonal, hvv, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, one_div]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hres, integral_finsetSum]
  · rw [hlog]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_log_kernel (hA.eigenvalues_pos i)]
  · intro i _
    exact (integrableOn_log_kernel (hA.eigenvalues_pos i)).const_mul ((w i) ^ 2)

private lemma posSemidef_inv_sub_inv_of_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.isHermitian.eigenvectorUnitary
  obtain ⟨hspec, hUU, hUtU⟩ := spectral_decomp hA.isHermitian
  let S : Matrix (Fin m) (Fin m) ℝ :=
    U * diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ
  let Sinv : Matrix (Fin m) (Fin m) ℝ :=
    U * diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) * Uᵀ
  have hS_t : Sᵀ = S := by simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSinv_t : Sinvᵀ = Sinv := by simp [Sinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hS_sq : S * S = A := by
    calc S * S = U * diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * (Uᵀ * U) *
          diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ := by
            simp only [S, Matrix.mul_assoc]
      _ = U * (diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
          diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal hA.isHermitian.eigenvalues * Uᵀ := by
            rw [diagonal_mul_diagonal]
            have : (fun i => Real.sqrt (hA.isHermitian.eigenvalues i) *
                Real.sqrt (hA.isHermitian.eigenvalues i)) = hA.isHermitian.eigenvalues := by
              ext i; exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
            rw [this]
      _ = A := hspec.symm
  have hSinv_S : Sinv * S = 1 := by
    calc Sinv * S = U * diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) *
          (Uᵀ * U) * diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ := by
            simp only [S, Sinv, Matrix.mul_assoc]
      _ = U * (diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) *
          diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
            rw [diagonal_mul_diagonal]
            have : (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ *
                Real.sqrt (hA.isHermitian.eigenvalues i)) = fun _ => 1 := by
              ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
            rw [this, diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hS_Sinv : S * Sinv = 1 := by
    have := congrArg Matrix.transpose hSinv_S
    simpa [Matrix.transpose_mul, hS_t, hSinv_t] using this
  have hSinv_sq : Sinv * Sinv = A⁻¹ := by
    have hmul : A * (Sinv * Sinv) = 1 := by
      calc A * (Sinv * Sinv) = (S * S) * (Sinv * Sinv) := by rw [hS_sq]
        _ = S * ((S * Sinv) * Sinv) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS_Sinv, Matrix.one_mul, hS_Sinv]
    exact (Matrix.inv_eq_right_inv hmul).symm
  let M : Matrix (Fin m) (Fin m) ℝ := Sinv * B * Sinv
  have hM_herm : M.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    have hBt : Bᵀ = B := hB.isHermitian.eq
    simp only [M, Matrix.transpose_mul, hSinv_t, hBt, Matrix.mul_assoc]
  have hM_ge_one : (M - 1).PosSemidef := by
    have h1 : M - 1 = Sinv * (B - A) * Sinv := by
      symm
      calc Sinv * (B - A) * Sinv = Sinv * B * Sinv - Sinv * A * Sinv := by
            rw [mul_sub, sub_mul]
        _ = M - Sinv * (S * S) * Sinv := by rw [hS_sq]
        _ = M - (Sinv * S) * (S * Sinv) := by simp only [Matrix.mul_assoc]
        _ = M - 1 := by rw [hSinv_S, hS_Sinv, Matrix.mul_one]
    rw [h1]
    have := hle.conjTranspose_mul_mul_same Sinv
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_t, Matrix.mul_assoc] using this
  have hM_eig_ge : ∀ i, 1 ≤ hM_herm.eigenvalues i := by
    intro i
    let v : Fin m → ℝ := hM_herm.eigenvectorBasis i
    have hv_norm : dotProduct v v = 1 := by
      have := hM_herm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at this
      have hsq : ∑ j, (v j) ^ 2 = 1 := by
        have h2 := congrArg (fun x : ℝ => x ^ 2) this
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
        simpa [v, Real.norm_eq_abs, sq_abs] using h2
      simpa [dotProduct, sq] using hsq
    have hnn := hM_ge_one.dotProduct_mulVec_nonneg v
    have hmv : M.mulVec v = hM_herm.eigenvalues i • v := hM_herm.mulVec_eigenvectorBasis i
    simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hmv,
      dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hnn
    linarith
  have hM_pd : M.PosDef :=
    hM_herm.posDef_iff_eigenvalues_pos.mpr fun i => lt_of_lt_of_le zero_lt_one (hM_eig_ge i)
  have hMinv_le_one : (1 - M⁻¹).PosSemidef := by
    let V : Matrix (Fin m) (Fin m) ℝ := hM_herm.eigenvectorUnitary
    obtain ⟨hMspec, hVV, hVtV⟩ := spectral_decomp hM_herm
    have hMinv : M⁻¹ = V * diagonal (fun i => (hM_herm.eigenvalues i)⁻¹) * Vᵀ := by
      have := resolvent_eq_conj_diagonal hM_pd le_rfl
      simpa [V] using this
    have hsub : 1 - M⁻¹ = V * diagonal (fun i => 1 - (hM_herm.eigenvalues i)⁻¹) * Vᵀ := by
      calc 1 - M⁻¹ = V * 1 * Vᵀ - V * diagonal (fun i => (hM_herm.eigenvalues i)⁻¹) * Vᵀ := by
            rw [Matrix.mul_one, hVV, hMinv]
        _ = V * (diagonal (fun _ => (1 : ℝ)) - diagonal (fun i => (hM_herm.eigenvalues i)⁻¹)) * Vᵀ := by
            rw [diagonal_one, mul_sub, sub_mul]
        _ = V * diagonal (fun i => 1 - (hM_herm.eigenvalues i)⁻¹) * Vᵀ := by
            rw [← diagonal_sub]
    rw [hsub]
    have hd : (diagonal (fun i => 1 - (hM_herm.eigenvalues i)⁻¹)).PosSemidef := by
      refine posSemidef_diagonal_real fun i => ?_
      have hi : 1 ≤ hM_herm.eigenvalues i := hM_eig_ge i
      have : (hM_herm.eigenvalues i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hi
      linarith
    have := hd.mul_mul_conjTranspose_same V
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hBinv : Sinv * M⁻¹ * Sinv = B⁻¹ := by
    have hmul : B * (Sinv * M⁻¹ * Sinv) = 1 := by
      have hB_eq : B = S * M * S := by
        symm
        calc S * M * S = (S * Sinv) * B * (Sinv * S) := by simp only [M, Matrix.mul_assoc]
          _ = B := by rw [hS_Sinv, hSinv_S, Matrix.one_mul, Matrix.mul_one]
      calc B * (Sinv * M⁻¹ * Sinv) = (S * M * S) * (Sinv * M⁻¹ * Sinv) := by rw [hB_eq]
        _ = S * M * (S * Sinv) * M⁻¹ * Sinv := by simp only [Matrix.mul_assoc]
        _ = S * (M * M⁻¹) * Sinv := by rw [hS_Sinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * Sinv := by rw [posDef_mul_inv hM_pd, Matrix.mul_one]
        _ = 1 := hS_Sinv
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hfinal : A⁻¹ - B⁻¹ = Sinv * (1 - M⁻¹) * Sinv := by
    rw [mul_sub, sub_mul, Matrix.mul_one, hSinv_sq, hBinv]
  rw [hfinal]
  have := hMinv_le_one.conjTranspose_mul_mul_same Sinv
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_t, Matrix.mul_assoc] using this

/-- Operator monotonicity of `matLog`: `0 < A ≤ B → matLog A ≤ matLog B`. -/
private lemma posSemidef_matLog_sub_of_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : (B - A).PosSemidef) :
    (matLog B - matLog A).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(matLog_isHermitian hB.isHermitian).sub (matLog_isHermitian hA.isHermitian), ?_⟩
  intro v
  simp only [star_trivial, sub_mulVec, dotProduct_sub]
  rw [dotProduct_matLog_eq_integral hB v, dotProduct_matLog_eq_integral hA v]
  have hintA : IntegrableOn (fun t : ℝ =>
      dotProduct v v / (1 + t) -
        dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹.mulVec v)) (Ioi 0) volume := by
    let U : Matrix (Fin m) (Fin m) ℝ := hA.isHermitian.eigenvectorUnitary
    obtain ⟨_, hUU, _⟩ := spectral_decomp hA.isHermitian
    let w : Fin m → ℝ := Uᵀ.mulVec v
    have hvv : dotProduct v v = ∑ i : Fin m, (w i) ^ 2 := (dotProduct_orthog hUU v).symm
    have hres : EqOn (fun t : ℝ =>
        dotProduct v v / (1 + t) -
          dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹.mulVec v))
        (fun t : ℝ => ∑ i : Fin m, (w i) ^ 2 *
          (1 / (1 + t) - 1 / (t + hA.isHermitian.eigenvalues i))) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [resolvent_eq_conj_diagonal hA ht.le, dotProduct_conj_diagonal, hvv, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, one_div]; ring
    exact IntegrableOn.congr_fun
      (integrable_finsetSum _ fun i _ =>
        (integrableOn_log_kernel (hA.eigenvalues_pos i)).const_mul ((w i) ^ 2))
      (fun t ht => (hres ht).symm) measurableSet_Ioi
  have hintB : IntegrableOn (fun t : ℝ =>
      dotProduct v v / (1 + t) -
        dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + B)⁻¹.mulVec v)) (Ioi 0) volume := by
    let U : Matrix (Fin m) (Fin m) ℝ := hB.isHermitian.eigenvectorUnitary
    obtain ⟨_, hUU, _⟩ := spectral_decomp hB.isHermitian
    let w : Fin m → ℝ := Uᵀ.mulVec v
    have hvv : dotProduct v v = ∑ i : Fin m, (w i) ^ 2 := (dotProduct_orthog hUU v).symm
    have hres : EqOn (fun t : ℝ =>
        dotProduct v v / (1 + t) -
          dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + B)⁻¹.mulVec v))
        (fun t : ℝ => ∑ i : Fin m, (w i) ^ 2 *
          (1 / (1 + t) - 1 / (t + hB.isHermitian.eigenvalues i))) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [resolvent_eq_conj_diagonal hB ht.le, dotProduct_conj_diagonal, hvv, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, one_div]; ring
    exact IntegrableOn.congr_fun
      (integrable_finsetSum _ fun i _ =>
        (integrableOn_log_kernel (hB.eigenvalues_pos i)).const_mul ((w i) ^ 2))
      (fun t ht => (hres ht).symm) measurableSet_Ioi
  have hmono :
      (∫ t in Ioi (0 : ℝ), (dotProduct v v / (1 + t) -
        dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹.mulVec v))) ≤
      (∫ t in Ioi (0 : ℝ), (dotProduct v v / (1 + t) -
        dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + B)⁻¹.mulVec v))) := by
    refine setIntegral_mono_on hintA hintB measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := ht.le
    have hle_t : ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + B) -
        (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)).PosSemidef := by
      simpa using hle
    have hinv := posSemidef_inv_sub_inv_of_le (posDef_add_smul_one hA ht0)
      (posDef_add_smul_one hB ht0) hle_t
    have hnn := hinv.dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at hnn
    linarith
  linarith

private lemma trace_mul_nonneg_of_posSemidef {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  let U : Matrix (Fin m) (Fin m) ℝ := hP.isHermitian.eigenvectorUnitary
  obtain ⟨hPspec, _, _⟩ := spectral_decomp hP.isHermitian
  have hPspec' : P = U * diagonal hP.isHermitian.eigenvalues * Uᵀ := hPspec
  rw [hPspec']
  calc (U * diagonal hP.isHermitian.eigenvalues * Uᵀ * Q).trace
      = (diagonal hP.isHermitian.eigenvalues * (Uᵀ * Q * U)).trace := by
          rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = ∑ i : Fin m, hP.isHermitian.eigenvalues i * (Uᵀ * Q * U) i i := by
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    _ ≥ 0 := by
          refine Finset.sum_nonneg fun i _ => mul_nonneg (hP.eigenvalues_nonneg i) ?_
          rw [conj_diag_entry]
          simpa using hQ.dotProduct_mulVec_nonneg (U.mulVec (Pi.single i 1))

private lemma trace_mul_mono {m : ℕ} {P M₁ M₂ : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) (hle : (M₂ - M₁).PosSemidef) :
    (P * M₁).trace ≤ (P * M₂).trace := by
  have h := trace_mul_nonneg_of_posSemidef hP hle
  rw [mul_sub, Matrix.trace_sub] at h
  linarith

private lemma matLog_diagonal {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) :
    matLog (diagonal d) = diagonal (fun i => Real.log (d i)) := by
  have hD : (diagonal d).PosDef := posDef_diagonal_real hd
  have hsym : (matLog (diagonal d) - diagonal (fun i => Real.log (d i))).IsHermitian :=
    (matLog_isHermitian hD.isHermitian).sub (isHermitian_diagonal_real _)
  have hquad : ∀ v : Fin m → ℝ,
      dotProduct v ((matLog (diagonal d)).mulVec v) =
        dotProduct v ((diagonal (fun i => Real.log (d i))).mulVec v) := by
    intro v
    rw [dotProduct_matLog_eq_integral hD v]
    have hres : EqOn (fun t : ℝ =>
        dotProduct v v / (1 + t) -
          dotProduct v ((t • (1 : Matrix (Fin m) (Fin m) ℝ) + diagonal d)⁻¹.mulVec v))
        (fun t : ℝ => ∑ i : Fin m, (v i) ^ 2 * (1 / (1 + t) - 1 / (t + d i))) (Ioi 0) := by
      intro t ht
      dsimp only
      have hsum : t • (1 : Matrix (Fin m) (Fin m) ℝ) + diagonal d =
          diagonal (fun i => t + d i) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hinv : (diagonal (fun i => t + d i))⁻¹ = diagonal (fun i => (t + d i)⁻¹) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [diagonal_mul_diagonal]
        have : (fun i => (t + d i) * (t + d i)⁻¹) = fun _ => 1 := by
          ext i; exact mul_inv_cancel₀ (add_pos_of_nonneg_of_pos ht.le (hd i)).ne'
        rw [this, diagonal_one]
      rw [hsum, hinv]
      simp only [dotProduct, mulVec_diagonal, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hres, integral_finsetSum]
    · simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_log_kernel (hd i)]
      ring
    · intro i _
      exact (integrableOn_log_kernel (hd i)).const_mul ((v i) ^ 2)
  let Z := matLog (diagonal d) - diagonal (fun i => Real.log (d i))
  have hZ0 : ∀ v : Fin m → ℝ, dotProduct v (Z.mulVec v) = 0 := fun v => by
    simp only [Z, sub_mulVec, dotProduct_sub, hquad v, sub_self]
  have hZeq : Z = 0 := by
    ext i j
    have hij := hZ0 (Pi.single i 1 + Pi.single j 1)
    have hi := hZ0 (Pi.single i 1)
    have hj := hZ0 (Pi.single j 1)
    have hsym_ij : Z j i = Z i j := by
      have := congrFun (congrFun hsym.eq i) j
      simpa [Z] using this
    simp only [mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
      single_dotProduct, one_mul, Matrix.col_apply] at hij hi hj
    change Z i j = 0
    linarith
  exact sub_eq_zero.mp hZeq

/-! ## Section 3: Spectral entropy integral & exact derivative on `(0, 1)` -/

private lemma spectralEntropy_eq_integral {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    OMA.S_mo_392789.spectralEntropy A =
      ∫ t in Ioi (0 : ℝ),
        ((1 / (1 + t)) • A - 1 + t • (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹).trace := by
  rw [OMA.S_mo_392789.spectralEntropy, dif_pos hA.isHermitian]
  let U : Matrix (Fin m) (Fin m) ℝ := hA.isHermitian.eigenvectorUnitary
  obtain ⟨hspec, hUU, hUtU⟩ := spectral_decomp hA.isHermitian
  have htr : EqOn (fun t : ℝ =>
      ((1 / (1 + t)) • A - 1 + t • (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹).trace)
      (fun t : ℝ => ∑ i : Fin m,
        (hA.isHermitian.eigenvalues i / (1 + t) - 1 +
          t / (t + hA.isHermitian.eigenvalues i))) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, resolvent_eq_conj_diagonal hA ht.le]
    have htrA : A.trace = ∑ i : Fin m, hA.isHermitian.eigenvalues i := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    have htrR : (U * diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ).trace =
        ∑ i : Fin m, (t + hA.isHermitian.eigenvalues i)⁻¹ := by
      rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htrA, htrR, smul_eq_mul, smul_eq_mul, Fintype.card_fin]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h1 : (∑ i : Fin m, 1 / (1 + t) * hA.isHermitian.eigenvalues i) =
        ∑ i : Fin m, hA.isHermitian.eigenvalues i / (1 + t) :=
      Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i : Fin m, t * (t + hA.isHermitian.eigenvalues i)⁻¹) =
        ∑ i : Fin m, t / (t + hA.isHermitian.eigenvalues i) :=
      Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
    rw [h1, h2]
  rw [setIntegral_congr_fun measurableSet_Ioi htr, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_entropy_kernel (hA.eigenvalues_pos i)).symm
  · intro i _
    exact integrableOn_entropy_kernel (hA.eigenvalues_pos i)

private lemma integrableOn_spectralEntropy_integrand {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    IntegrableOn (fun t : ℝ =>
      ((1 / (1 + t)) • A - 1 + t • (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹).trace)
      (Ioi 0) volume := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.isHermitian.eigenvectorUnitary
  obtain ⟨hspec, _, hUtU⟩ := spectral_decomp hA.isHermitian
  have htr : EqOn (fun t : ℝ =>
      ((1 / (1 + t)) • A - 1 + t • (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹).trace)
      (fun t : ℝ => ∑ i : Fin m,
        (hA.isHermitian.eigenvalues i / (1 + t) - 1 +
          t / (t + hA.isHermitian.eigenvalues i))) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, resolvent_eq_conj_diagonal hA ht.le]
    have htrA : A.trace = ∑ i : Fin m, hA.isHermitian.eigenvalues i := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    have htrR : (U * diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ).trace =
        ∑ i : Fin m, (t + hA.isHermitian.eigenvalues i)⁻¹ := by
      rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htrA, htrR, smul_eq_mul, smul_eq_mul, Fintype.card_fin]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h1 : (∑ i : Fin m, 1 / (1 + t) * hA.isHermitian.eigenvalues i) =
        ∑ i : Fin m, hA.isHermitian.eigenvalues i / (1 + t) :=
      Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i : Fin m, t * (t + hA.isHermitian.eigenvalues i)⁻¹) =
        ∑ i : Fin m, t / (t + hA.isHermitian.eigenvalues i) :=
      Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
    rw [h1, h2]
  exact IntegrableOn.congr_fun
    (integrable_finsetSum _ fun i _ =>
      integrableOn_entropy_kernel (hA.eigenvalues_pos i))
    (fun t ht => (htr ht).symm) measurableSet_Ioi

private lemma trace_deriv_integral_eq {m : ℕ} {A H : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hHtr : H.trace = 0) :
    (∫ t in Ioi (0 : ℝ),
      (H * ((1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        t • ((t • 1 + A)⁻¹ * (t • 1 + A)⁻¹))).trace) =
      (H * matLog A).trace := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.isHermitian.eigenvectorUnitary
  obtain ⟨_, hUU, hUtU⟩ := spectral_decomp hA.isHermitian
  let Ht : Matrix (Fin m) (Fin m) ℝ := Uᵀ * H * U
  have hHt_tr : ∑ i : Fin m, Ht i i = 0 := by
    have htr : Ht.trace = H.trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [← hHtr, ← htr]
    rfl
  have heq : EqOn (fun t : ℝ =>
      (H * ((1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        t • ((t • 1 + A)⁻¹ * (t • 1 + A)⁻¹))).trace)
      (fun t : ℝ => ∑ i : Fin m, Ht i i *
        (1 / (1 + t) - t / (t + hA.isHermitian.eigenvalues i) ^ 2)) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [resolvent_eq_conj_diagonal hA ht.le]
    have hR2 :
        (U * diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ) *
        (U * diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ) =
        U * diagonal (fun i => ((t + hA.isHermitian.eigenvalues i) ^ 2)⁻¹) * Uᵀ := by
      calc _ = U * diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * (Uᵀ * U) *
              diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹) *
              diagonal (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => ((t + hA.isHermitian.eigenvalues i) ^ 2)⁻¹) * Uᵀ := by
            have hf : (fun i => (t + hA.isHermitian.eigenvalues i)⁻¹ *
                (t + hA.isHermitian.eigenvalues i)⁻¹) =
                fun i => ((t + hA.isHermitian.eigenvalues i) ^ 2)⁻¹ := by
              ext i; rw [← mul_inv, sq]
            rw [diagonal_mul_diagonal, hf]
    rw [hR2]
    have hmid :
        (1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
          t • (U * diagonal (fun i => ((t + hA.isHermitian.eigenvalues i) ^ 2)⁻¹) * Uᵀ) =
        U * diagonal (fun i => 1 / (1 + t) - t / (t + hA.isHermitian.eigenvalues i) ^ 2) * Uᵀ := by
      have h1 : (1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) =
          U * diagonal (fun _ => 1 / (1 + t)) * Uᵀ :=
        smul_one_eq_conj_diagonal hUU (1 / (1 + t))
      have h2 : t • (U * diagonal (fun i => ((t + hA.isHermitian.eigenvalues i) ^ 2)⁻¹) * Uᵀ) =
          U * diagonal (fun i => t / (t + hA.isHermitian.eigenvalues i) ^ 2) * Uᵀ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        have hf : t • (fun i => ((t + hA.isHermitian.eigenvalues i) ^ 2)⁻¹) =
            fun i => t / (t + hA.isHermitian.eigenvalues i) ^ 2 := by
          ext i; simp [div_eq_mul_inv]
        rw [hf]
      rw [h1, h2, ← sub_mul, ← mul_sub, ← diagonal_sub]
    rw [hmid]
    calc (H * (U * diagonal (fun i => 1 / (1 + t) - t / (t + hA.isHermitian.eigenvalues i) ^ 2) * Uᵀ)).trace
        = (Ht * diagonal (fun i => 1 / (1 + t) - t / (t + hA.isHermitian.eigenvalues i) ^ 2)).trace := by
            rw [← Matrix.mul_assoc H, Matrix.trace_mul_cycle]
            simp only [Ht, Matrix.mul_assoc]
      _ = ∑ i : Fin m, Ht i i * (1 / (1 + t) - t / (t + hA.isHermitian.eigenvalues i) ^ 2) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_finsetSum]
  · have hrhs : (H * matLog A).trace =
        ∑ i : Fin m, Ht i i * Real.log (hA.isHermitian.eigenvalues i) := by
      rw [matLog, dif_pos hA.isHermitian]
      calc (H * (U * diagonal (fun i => Real.log (hA.isHermitian.eigenvalues i)) * Uᵀ)).trace
          = (Ht * diagonal (fun i => Real.log (hA.isHermitian.eigenvalues i))).trace := by
              rw [← Matrix.mul_assoc H, Matrix.trace_mul_cycle]
              simp only [Ht, Matrix.mul_assoc]
        _ = ∑ i : Fin m, Ht i i * Real.log (hA.isHermitian.eigenvalues i) := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    rw [hrhs]
    have hcalc : (∑ i : Fin m, ∫ t in Ioi (0 : ℝ),
        Ht i i * (1 / (1 + t) - t / (t + hA.isHermitian.eigenvalues i) ^ 2)) =
        (∑ i : Fin m, Ht i i * Real.log (hA.isHermitian.eigenvalues i)) +
          ∑ i : Fin m, Ht i i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_deriv_kernel (hA.eigenvalues_pos i)]
      ring
    rw [hcalc, hHt_tr, add_zero]
  · intro i _
    exact (integrableOn_deriv_kernel (hA.eigenvalues_pos i)).const_mul (Ht i i)

/-- Continuity of matrix inverse along a continuous family of positive definite matrices. -/
private lemma continuousAt_matrix_inv_of_posDef {m : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {x₀ : ℝ}
    (hcont : ContinuousAt M x₀) (hpd : (M x₀).PosDef) :
    ContinuousAt (fun x => (M x)⁻¹) x₀ := by
  have hdet_ne : (M x₀).det ≠ 0 := hpd.det_pos.ne'
  have hinv_eq : ∀ x, (M x)⁻¹ = (M x).det⁻¹ • (M x).adjugate := fun x => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp_rw [hinv_eq]
  have hdet_cont : ContinuousAt (fun x => (M x).det) x₀ :=
    (continuous_id.matrix_det).continuousAt.comp hcont
  exact (hdet_cont.inv₀ hdet_ne).smul ((continuous_id.matrix_adjugate).continuousAt.comp hcont)

/-- Pointwise derivative of `x ↦ tr((t I + A + x H)⁻¹)` at `x₀`. -/
private lemma hasDerivAt_trace_resolvent {m : ℕ}
    (A H : Matrix (Fin m) (Fin m) ℝ) {t x₀ : ℝ}
    (hpd : (t • (1 : Matrix (Fin m) (Fin m) ℝ) + (A + x₀ • H)).PosDef) :
    HasDerivAt
      (fun x : ℝ => ((1 / (1 + t)) • (A + x • H) - 1 +
        t • (t • (1 : Matrix (Fin m) (Fin m) ℝ) + (A + x • H))⁻¹).trace)
      ((H * ((1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        t • ((t • 1 + (A + x₀ • H))⁻¹ * (t • 1 + (A + x₀ • H))⁻¹))).trace) x₀ := by
  let M : ℝ → Matrix (Fin m) (Fin m) ℝ := fun x => t • 1 + (A + x • H)
  have hM_cont : Continuous M := by
    refine continuous_const.add (continuous_const.add (continuous_id.smul continuous_const))
  have hdet_ne : (M x₀).det ≠ 0 := hpd.det_pos.ne'
  have hdet_cont : Continuous (fun x => (M x).det) := continuous_id.matrix_det.comp hM_cont
  have hdet_ev : ∀ᶠ x in 𝓝 x₀, (M x).det ≠ 0 :=
    hdet_cont.continuousAt.eventually_ne hdet_ne
  have hinv_cont : ContinuousAt (fun x => (M x)⁻¹) x₀ :=
    continuousAt_matrix_inv_of_posDef hM_cont.continuousAt hpd
  have htr_inv : HasDerivAt (fun x => (M x)⁻¹.trace)
      (-((M x₀)⁻¹ * H * (M x₀)⁻¹).trace) x₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hev : ∀ᶠ x in 𝓝[≠] x₀,
        slope (fun y => (M y)⁻¹.trace) x₀ x = -((M x)⁻¹ * H * (M x₀)⁻¹).trace := by
      have hnhds : ∀ᶠ x in 𝓝[≠] x₀, (M x).det ≠ 0 :=
        nhdsWithin_le_nhds hdet_ev
      filter_upwards [hnhds, self_mem_nhdsWithin] with x hdx hne
      have hxsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
      have hMx_inv : (M x)⁻¹ * M x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdx)
      have hM0_inv : M x₀ * (M x₀)⁻¹ = 1 := posDef_mul_inv hpd
      have hdiff : (M x)⁻¹ - (M x₀)⁻¹ = -((x - x₀) • ((M x)⁻¹ * H * (M x₀)⁻¹)) := by
        have hMdiff : M x - M x₀ = (x - x₀) • H := by
          simp only [M]; rw [sub_smul]; abel
        calc (M x)⁻¹ - (M x₀)⁻¹
            = (M x)⁻¹ * (M x₀ * (M x₀)⁻¹) - ((M x)⁻¹ * M x) * (M x₀)⁻¹ := by
                rw [hM0_inv, hMx_inv, Matrix.mul_one, Matrix.one_mul]
          _ = (M x)⁻¹ * (M x₀ - M x) * (M x₀)⁻¹ := by
                simp only [Matrix.mul_assoc, mul_sub, sub_mul]
          _ = -((M x)⁻¹ * (M x - M x₀) * (M x₀)⁻¹) := by
                rw [← neg_sub (M x) (M x₀), Matrix.mul_neg, Matrix.neg_mul]
          _ = -((x - x₀) • ((M x)⁻¹ * H * (M x₀)⁻¹)) := by
                rw [hMdiff, Matrix.mul_smul, Matrix.smul_mul]
      rw [slope_def_field, ← Matrix.trace_sub, hdiff, Matrix.trace_neg, Matrix.trace_smul,
        smul_eq_mul, neg_div, mul_div_cancel_left₀ _ hxsub]
    have htend : Tendsto (fun x => -((M x)⁻¹ * H * (M x₀)⁻¹).trace) (𝓝[≠] x₀)
        (𝓝 (-((M x₀)⁻¹ * H * (M x₀)⁻¹).trace)) := by
      have hc : ContinuousAt (fun x => -((M x)⁻¹ * H * (M x₀)⁻¹).trace) x₀ := by
        have h1 : ContinuousAt (fun x => (M x)⁻¹ * H * (M x₀)⁻¹) x₀ :=
          (hinv_cont.mul continuousAt_const).mul continuousAt_const
        have htr_c : Continuous (Matrix.trace : Matrix (Fin m) (Fin m) ℝ → ℝ) :=
          continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
        exact (htr_c.continuousAt.comp h1).neg
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' (hev.mono fun _ h => h.symm)
  have hlin : HasDerivAt
      (fun x : ℝ => ((1 / (1 + t)) • (A + x • H) - 1).trace)
      ((1 / (1 + t)) * H.trace) x₀ := by
    have heq : (fun x : ℝ => ((1 / (1 + t)) • (A + x • H) - 1).trace) =
        fun x : ℝ => (1 / (1 + t)) * A.trace - (1 : Matrix (Fin m) (Fin m) ℝ).trace +
          x * ((1 / (1 + t)) * H.trace) := by
      ext x
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul]
      simp only [smul_eq_mul]
      ring
    rw [heq]
    have := ((hasDerivAt_id x₀).mul_const ((1 / (1 + t)) * H.trace)).const_add
      ((1 / (1 + t)) * A.trace - (1 : Matrix (Fin m) (Fin m) ℝ).trace)
    simpa using this
  have hcomb : HasDerivAt
      (fun x : ℝ => ((1 / (1 + t)) • (A + x • H) - 1).trace + t * (M x)⁻¹.trace)
      ((1 / (1 + t)) * H.trace + t * (-((M x₀)⁻¹ * H * (M x₀)⁻¹).trace)) x₀ :=
    hlin.add (htr_inv.const_mul t)
  have hfn : (fun x : ℝ => ((1 / (1 + t)) • (A + x • H) - 1 +
      t • (t • (1 : Matrix (Fin m) (Fin m) ℝ) + (A + x • H))⁻¹).trace) =
      fun x : ℝ => ((1 / (1 + t)) • (A + x • H) - 1).trace + t * (M x)⁻¹.trace := by
    ext x; simp only [M, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hval : (H * ((1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      t • ((t • 1 + (A + x₀ • H))⁻¹ * (t • 1 + (A + x₀ • H))⁻¹))).trace =
      (1 / (1 + t)) * H.trace + t * (-((M x₀)⁻¹ * H * (M x₀)⁻¹).trace) := by
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hcyc : (H * ((M x₀)⁻¹ * (M x₀)⁻¹)).trace = ((M x₀)⁻¹ * H * (M x₀)⁻¹).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    change (1 / (1 + t)) * H.trace - t * (H * ((M x₀)⁻¹ * (M x₀)⁻¹)).trace = _
    rw [hcyc]; ring
  rw [hfn, hval]
  exact hcomb

/-- Hilbert-Schmidt trace bound: if `E` is symmetric with eigenvalues in `[-B, B]`, then
`|(H * E).trace| ≤ (∑ i, ∑ j, |H i j|) * √m * B`. -/
private lemma abs_trace_mul_le_of_eigenvalues_bound {m : ℕ}
    (H E : Matrix (Fin m) (Fin m) ℝ) (hE : E.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (heig : ∀ i, |hE.eigenvalues i| ≤ B) :
    |(H * E).trace| ≤ (∑ i : Fin m, ∑ j : Fin m, |H i j|) * (Real.sqrt m * B) := by
  let U : Matrix (Fin m) (Fin m) ℝ := hE.eigenvectorUnitary
  obtain ⟨hEspec, _, hUtU⟩ := spectral_decomp hE
  have hEspec' : E = U * diagonal hE.eigenvalues * Uᵀ := hEspec
  have hEtE : (E * E).trace ≤ m * B ^ 2 := by
    have hE2 : E * E = U * diagonal (fun i => (hE.eigenvalues i) ^ 2) * Uᵀ := by
      calc E * E = U * diagonal hE.eigenvalues * (Uᵀ * U) * diagonal hE.eigenvalues * Uᵀ := by
            conv_lhs => rw [hEspec']
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal hE.eigenvalues * diagonal hE.eigenvalues) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => (hE.eigenvalues i) ^ 2) * Uᵀ := by
            rw [diagonal_mul_diagonal]; congr 2; ext i; ring
    rw [hE2, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    calc ∑ i : Fin m, (hE.eigenvalues i) ^ 2
        ≤ ∑ _i : Fin m, B ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : |hE.eigenvalues i| ^ 2 ≤ B ^ 2 := by
              nlinarith [heig i, abs_nonneg (hE.eigenvalues i)]
            simpa [sq_abs] using h1
      _ = m * B ^ 2 := by simp
  have hentry : ∀ i j : Fin m, |E j i| ≤ Real.sqrt m * B := by
    intro i j
    have hsq : (E j i) ^ 2 ≤ (E * E).trace := by
      have htr_sum : (E * E).trace = ∑ p : Fin m, ∑ q : Fin m, (E q p) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hsym : E p q = E q p := by
          have := congrFun (congrFun hE.eq p) q
          simpa using this.symm
        rw [hsym, sq]
      rw [htr_sum]
      calc (E j i) ^ 2 ≤ ∑ q : Fin m, (E q i) ^ 2 :=
            Finset.single_le_sum (f := fun q => (E q i) ^ 2)
              (fun q _ => sq_nonneg (E q i)) (Finset.mem_univ j)
        _ ≤ ∑ p : Fin m, ∑ q : Fin m, (E q p) ^ 2 :=
            Finset.single_le_sum (f := fun p => ∑ q : Fin m, (E q p) ^ 2)
              (fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _)
              (Finset.mem_univ i)
    have hle : (E j i) ^ 2 ≤ (Real.sqrt m * B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      exact hsq.trans hEtE
    have hnn : 0 ≤ Real.sqrt m * B := mul_nonneg (Real.sqrt_nonneg _) hB
    exact abs_le_of_sq_le_sq hle hnn
  have htr : (H * E).trace = ∑ i : Fin m, ∑ j : Fin m, H i j * E j i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr]
  calc |∑ i : Fin m, ∑ j : Fin m, H i j * E j i|
      ≤ ∑ i : Fin m, |∑ j : Fin m, H i j * E j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |H i j * E j i| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |H i j| * (Real.sqrt m * B) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hentry i j) (abs_nonneg _)
    _ = (∑ i : Fin m, ∑ j : Fin m, |H i j|) * (Real.sqrt m * B) := by
          simp_rw [← Finset.sum_mul]

/-- Exact derivative of `spectralEntropy (B₁ + λ (B₂ - B₁))` when `B(λ)` is positive definite
on `(0, 1)`. -/
private lemma hasDerivAt_spectralEntropy_posDef {m : ℕ}
    {B₁ B₂ : Matrix (Fin m) (Fin m) ℝ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hBtr : (B₂ - B₁).trace = 0)
    (hpd_all : ∀ x : ℝ, 0 < x → x < 1 → (B₁ + x • (B₂ - B₁)).PosDef)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    HasDerivAt
      (fun x : ℝ => OMA.S_mo_392789.spectralEntropy (B₁ + x • (B₂ - B₁)))
      (((B₂ - B₁) * matLog (B₁ + lam • (B₂ - B₁))).trace) lam := by
  let H : Matrix (Fin m) (Fin m) ℝ := B₂ - B₁
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun x => B₁ + x • H
  let r : ℝ := min (lam / 2) ((1 - lam) / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  let s : Set ℝ := Metric.ball lam r
  have hs_nhds : s ∈ 𝓝 lam := Metric.ball_mem_nhds lam hr_pos
  have hs_sub : ∀ x ∈ s, 0 < x ∧ x < 1 := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have h1 : r ≤ lam / 2 := min_le_left _ _
    have h2 : r ≤ (1 - lam) / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  -- Uniform lower and upper eigenvalue bounds on s:
  -- For x ∈ s, A x = (1 - x) • B₁ + x • B₂ ≥ (r / 2) • (B₁ + B₂) and ≤ B₁ + B₂!
  have hA_conv : ∀ x : ℝ, A x = (1 - x) • B₁ + x • B₂ := fun x => by
    simp only [A, H, smul_sub, sub_smul, one_smul]; abel
  have hsum_pd : (B₁ + B₂).PosDef := by
    have hhalf := hpd_all (1 / 2) (by norm_num) (by norm_num)
    have heq : B₁ + (1 / 2 : ℝ) • (B₂ - B₁) = (1 / 2 : ℝ) • (B₁ + B₂) := by
      rw [smul_sub, smul_add]; ext i j; simp; ring
    rw [heq] at hhalf
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hB₁.isHermitian.add hB₂.isHermitian, fun x hx => ?_⟩
    have hpos := hhalf.dotProduct_mulVec_pos hx
    simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul] at hpos ⊢
    linarith
  -- Extract min and max eigenvalues of B₁ + B₂
  let c₀ : ℝ :=
    if hm : 0 < m then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i => hsum_pd.isHermitian.eigenvalues i)
    else 1
  let K₀ : ℝ :=
    if hm : 0 < m then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i => hsum_pd.isHermitian.eigenvalues i)
    else 1
  have hc₀_pos : 0 < c₀ := by
    by_cases hm : 0 < m
    · simp only [c₀, dif_pos hm]
      rw [Finset.lt_inf'_iff]
      intro i _; exact hsum_pd.eigenvalues_pos i
    · simp [c₀, hm]
  have hK₀_pos : 0 < K₀ := by
    by_cases hm : 0 < m
    · simp only [K₀, dif_pos hm]
      have h0 : (⟨0, hm⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
      exact lt_of_lt_of_le (hsum_pd.eigenvalues_pos ⟨0, hm⟩)
        (Finset.le_sup' (fun i => hsum_pd.isHermitian.eigenvalues i) h0)
    · simp [K₀, hm]
  have heig_bounds : ∀ x (hx : x ∈ s), ∀ i : Fin m,
      r * c₀ ≤ (hpd_all x (hs_sub x hx).1 (hs_sub x hx).2).isHermitian.eigenvalues i ∧
      (hpd_all x (hs_sub x hx).1 (hs_sub x hx).2).isHermitian.eigenvalues i ≤ K₀ := by
    intro x hx i
    have hx_Ioo := hs_sub x hx
    have hpdx := hpd_all x hx_Ioo.1 hx_Ioo.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have h1 : r ≤ lam / 2 := min_le_left _ _
    have h2 : r ≤ (1 - lam) / 2 := min_le_right _ _
    have hxr : r ≤ x := by linarith
    have h1xr : r ≤ 1 - x := by linarith
    let v : Fin m → ℝ := hpdx.isHermitian.eigenvectorBasis i
    have hv_norm : dotProduct v v = 1 := by
      have := hpdx.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at this
      have hsq : ∑ j, (v j) ^ 2 = 1 := by
        have h2 := congrArg (fun z : ℝ => z ^ 2) this
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
        simpa [v, Real.norm_eq_abs, sq_abs] using h2
      simpa [dotProduct, sq] using hsq
    have hv_eig : dotProduct v ((A x).mulVec v) = hpdx.isHermitian.eigenvalues i := by
      have hmv := hpdx.isHermitian.mulVec_eigenvectorBasis i
      change dotProduct v ((A x).mulVec v) = _
      rw [hmv, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    have hv_B1 : 0 ≤ dotProduct v (B₁.mulVec v) := by simpa using hB₁.dotProduct_mulVec_nonneg v
    have hv_B2 : 0 ≤ dotProduct v (B₂.mulVec v) := by simpa using hB₂.dotProduct_mulVec_nonneg v
    have hv_sum_lo : c₀ ≤ dotProduct v ((B₁ + B₂).mulVec v) := by
      have hm : 0 < m := Fin.pos i
      let U : Matrix (Fin m) (Fin m) ℝ := hsum_pd.isHermitian.eigenvectorUnitary
      obtain ⟨hspec, hUU, _⟩ := spectral_decomp hsum_pd.isHermitian
      have hww : ∑ j : Fin m, (Uᵀ.mulVec v j) ^ 2 = 1 :=
        (dotProduct_orthog hUU v).trans hv_norm
      have hdot : dotProduct v ((B₁ + B₂).mulVec v) =
          ∑ j : Fin m, (Uᵀ.mulVec v j) ^ 2 * hsum_pd.isHermitian.eigenvalues j := by
        conv_lhs => rw [hspec]
        exact dotProduct_conj_diagonal U hsum_pd.isHermitian.eigenvalues v
      rw [hdot]
      calc c₀ = ∑ j : Fin m, (Uᵀ.mulVec v j) ^ 2 * c₀ := by rw [← Finset.sum_mul, hww, one_mul]
        _ ≤ ∑ j : Fin m, (Uᵀ.mulVec v j) ^ 2 * hsum_pd.isHermitian.eigenvalues j := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              simp only [c₀, dif_pos hm]
              exact Finset.inf'_le _ (Finset.mem_univ j)
    have hv_sum_hi : dotProduct v ((B₁ + B₂).mulVec v) ≤ K₀ := by
      have hm : 0 < m := Fin.pos i
      let U : Matrix (Fin m) (Fin m) ℝ := hsum_pd.isHermitian.eigenvectorUnitary
      obtain ⟨hspec, hUU, _⟩ := spectral_decomp hsum_pd.isHermitian
      have hww : ∑ j : Fin m, (Uᵀ.mulVec v j) ^ 2 = 1 :=
        (dotProduct_orthog hUU v).trans hv_norm
      have hdot : dotProduct v ((B₁ + B₂).mulVec v) =
          ∑ j : Fin m, (Uᵀ.mulVec v j) ^ 2 * hsum_pd.isHermitian.eigenvalues j := by
        conv_lhs => rw [hspec]
        exact dotProduct_conj_diagonal U hsum_pd.isHermitian.eigenvalues v
      rw [hdot]
      calc ∑ j : Fin m, (Uᵀ.mulVec v j) ^ 2 * hsum_pd.isHermitian.eigenvalues j
          ≤ ∑ j : Fin m, (Uᵀ.mulVec v j) ^ 2 * K₀ := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              simp only [K₀, dif_pos hm]
              exact Finset.le_sup' (fun j => hsum_pd.isHermitian.eigenvalues j) (Finset.mem_univ j)
        _ = K₀ := by rw [← Finset.sum_mul, hww, one_mul]
    rw [← hv_eig, hA_conv x, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsum_dot : dotProduct v ((B₁ + B₂).mulVec v) =
        dotProduct v (B₁.mulVec v) + dotProduct v (B₂.mulVec v) := by
      rw [add_mulVec, dotProduct_add]
    constructor
    · nlinarith
    · nlinarith
  -- Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on `μ = volume.restrict (Ioi 0)`
  let F : ℝ → ℝ → ℝ := fun x t =>
    ((1 / (1 + t)) • A x - 1 + t • (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A x)⁻¹).trace
  let F' : ℝ → ℝ → ℝ := fun x t =>
    (H * ((1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      t • ((t • 1 + A x)⁻¹ * (t • 1 + A x)⁻¹))).trace
  let cMin : ℝ := r * c₀
  have hcMin_pos : 0 < cMin := mul_pos hr_pos hc₀_pos
  let Bconst : ℝ := (∑ i : Fin m, ∑ j : Fin m, |H i j|) * Real.sqrt m *
    ((2 * K₀ + 1) + K₀ ^ 2 / cMin)
  let bound : ℝ → ℝ := fun t => Bconst * (1 / ((1 + t) * (t + cMin)))
  have hF_meas : ∀ᶠ x in 𝓝 lam, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) := by
    filter_upwards [hs_nhds] with x hx
    exact (integrableOn_spectralEntropy_integrand
      (hpd_all x (hs_sub x hx).1 (hs_sub x hx).2)).aestronglyMeasurable
  have hF_int : Integrable (F lam) (volume.restrict (Ioi 0)) :=
    integrableOn_spectralEntropy_integrand (hpd_all lam hlam0 hlam1)
  have hF'_meas : AEStronglyMeasurable (F' lam) (volume.restrict (Ioi 0)) := by
    -- Continuous on Ioi 0
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have hpd_t := posDef_add_smul_one (hpd_all lam hlam0 hlam1) ht.le
    have hM_cont : ContinuousAt (fun u : ℝ => u • (1 : Matrix (Fin m) (Fin m) ℝ) + A lam) t :=
      (continuousAt_id.smul continuousAt_const).add continuousAt_const
    have hR_cont : ContinuousAt (fun u : ℝ => (u • (1 : Matrix (Fin m) (Fin m) ℝ) + A lam)⁻¹) t :=
      continuousAt_matrix_inv_of_posDef hM_cont hpd_t
    have htr_c : Continuous (Matrix.trace : Matrix (Fin m) (Fin m) ℝ → ℝ) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    have h1 : ContinuousAt (fun u : ℝ => (1 / (1 + u)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        u • ((u • 1 + A lam)⁻¹ * (u • 1 + A lam)⁻¹)) t := by
      refine ContinuousAt.sub ?_ ?_
      · exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by have ht0 : 0 < t := ht; change 1 + t ≠ 0; linarith)).smul continuousAt_const
      · exact continuousAt_id.smul (hR_cont.mul hR_cont)
    exact (htr_c.continuousAt.comp (continuousAt_const.mul h1)).continuousWithinAt
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ x ∈ s, ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have ht0 : 0 < t := ht
    have hx_Ioo := hs_sub x hx
    have hpdx := hpd_all x hx_Ioo.1 hx_Ioo.2
    let U : Matrix (Fin m) (Fin m) ℝ := hpdx.isHermitian.eigenvectorUnitary
    obtain ⟨_, hUU, hUtU⟩ := spectral_decomp hpdx.isHermitian
    let E : Matrix (Fin m) (Fin m) ℝ :=
      (1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        t • ((t • 1 + A x)⁻¹ * (t • 1 + A x)⁻¹)
    have hE_diag : E = U * diagonal (fun i =>
        1 / (1 + t) - t / (t + hpdx.isHermitian.eigenvalues i) ^ 2) * Uᵀ := by
      simp only [E]
      rw [resolvent_eq_conj_diagonal hpdx ht0.le]
      have hR2 :
          (U * diagonal (fun i => (t + hpdx.isHermitian.eigenvalues i)⁻¹) * Uᵀ) *
          (U * diagonal (fun i => (t + hpdx.isHermitian.eigenvalues i)⁻¹) * Uᵀ) =
          U * diagonal (fun i => ((t + hpdx.isHermitian.eigenvalues i) ^ 2)⁻¹) * Uᵀ := by
        calc _ = U * diagonal (fun i => (t + hpdx.isHermitian.eigenvalues i)⁻¹) * (Uᵀ * U) *
                diagonal (fun i => (t + hpdx.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun i => (t + hpdx.isHermitian.eigenvalues i)⁻¹) *
                diagonal (fun i => (t + hpdx.isHermitian.eigenvalues i)⁻¹)) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun i => ((t + hpdx.isHermitian.eigenvalues i) ^ 2)⁻¹) * Uᵀ := by
              have hf : (fun i => (t + hpdx.isHermitian.eigenvalues i)⁻¹ *
                  (t + hpdx.isHermitian.eigenvalues i)⁻¹) =
                  fun i => ((t + hpdx.isHermitian.eigenvalues i) ^ 2)⁻¹ := by
                ext i; rw [← mul_inv, sq]
              rw [diagonal_mul_diagonal, hf]
      rw [hR2]
      have h1 : (1 / (1 + t)) • (1 : Matrix (Fin m) (Fin m) ℝ) =
          U * diagonal (fun _ => 1 / (1 + t)) * Uᵀ :=
        smul_one_eq_conj_diagonal hUU (1 / (1 + t))
      have h2 : t • (U * diagonal (fun i => ((t + hpdx.isHermitian.eigenvalues i) ^ 2)⁻¹) * Uᵀ) =
          U * diagonal (fun i => t / (t + hpdx.isHermitian.eigenvalues i) ^ 2) * Uᵀ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        have hf : t • (fun i => ((t + hpdx.isHermitian.eigenvalues i) ^ 2)⁻¹) =
            fun i => t / (t + hpdx.isHermitian.eigenvalues i) ^ 2 := by
          ext i; simp [div_eq_mul_inv]
        rw [hf]
      rw [h1, h2, ← sub_mul, ← mul_sub, ← diagonal_sub]
    have hE_herm : E.IsHermitian := by
      rw [isHermitian_iff_transpose_eq, hE_diag]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    -- Eigenvalues of E are the same multiset as `fun i => 1/(1+t) - t/(t+μ_i)^2`
    let ev : Fin m → ℝ := fun i => 1 / (1 + t) - t / (t + hpdx.isHermitian.eigenvalues i) ^ 2
    let Bval : ℝ := ((2 * K₀ + 1) + K₀ ^ 2 / cMin) * (1 / ((1 + t) * (t + cMin)))
    have hBval_nn : 0 ≤ Bval := by positivity
    have hev_le : ∀ i : Fin m, |ev i| ≤ Bval := by
      intro i
      have hbi := heig_bounds x hx i
      set μ := hpdx.isHermitian.eigenvalues i
      have hμ_lo : cMin ≤ μ := hbi.1
      have hμ_hi : μ ≤ K₀ := hbi.2
      have hμ_pos : 0 < μ := lt_of_lt_of_le hcMin_pos hμ_lo
      have h1t : 0 < 1 + t := by linarith
      have htμ : 0 < t + μ := by linarith
      have htc : 0 < t + cMin := by linarith
      have hident : ev i = (t * (2 * μ - 1) + μ ^ 2) / ((1 + t) * (t + μ) ^ 2) := by
        change 1 / (1 + t) - t / (t + μ) ^ 2 = _
        field_simp [h1t.ne', htμ.ne']
        ring
      have hden : 0 < (1 + t) * (t + μ) ^ 2 := mul_pos h1t (sq_pos_of_pos htμ)
      rw [hident, abs_div, abs_of_pos hden]
      have hnum : |t * (2 * μ - 1) + μ ^ 2| ≤ (2 * K₀ + 1) * (t + μ) + K₀ ^ 2 := by
        calc |t * (2 * μ - 1) + μ ^ 2|
            ≤ |t * (2 * μ - 1)| + |μ ^ 2| := abs_add_le _ _
          _ = t * |2 * μ - 1| + μ ^ 2 := by
                rw [abs_mul, abs_of_pos ht0, abs_of_nonneg (sq_nonneg μ)]
          _ ≤ t * (2 * K₀ + 1) + K₀ ^ 2 := by
                have h2m : |2 * μ - 1| ≤ 2 * K₀ + 1 := by
                  rw [abs_le]; constructor <;> linarith
                have hsq : μ ^ 2 ≤ K₀ ^ 2 := by nlinarith
                nlinarith
          _ ≤ (2 * K₀ + 1) * (t + μ) + K₀ ^ 2 := by nlinarith
      calc |t * (2 * μ - 1) + μ ^ 2| / ((1 + t) * (t + μ) ^ 2)
          ≤ ((2 * K₀ + 1) * (t + μ) + K₀ ^ 2) / ((1 + t) * (t + μ) ^ 2) :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 * K₀ + 1) / ((1 + t) * (t + μ)) + K₀ ^ 2 / ((1 + t) * (t + μ) ^ 2) := by
              field_simp [h1t.ne', htμ.ne']
        _ ≤ (2 * K₀ + 1) / ((1 + t) * (t + cMin)) +
              (K₀ ^ 2 / cMin) / ((1 + t) * (t + cMin)) := by
              refine add_le_add ?_ ?_
              · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                nlinarith
              · rw [div_div]
                refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
                have h1 : cMin ≤ t + μ := by linarith
                have h2 : t + cMin ≤ t + μ := by linarith
                have h3 : cMin * (t + cMin) ≤ (t + μ) * (t + μ) :=
                  mul_le_mul h1 h2 htc.le htμ.le
                nlinarith
        _ = Bval := by simp only [Bval]; ring
    have heigE_le : ∀ i : Fin m, |hE_herm.eigenvalues i| ≤ Bval := by
      intro i
      -- `hE_herm.eigenvalues i` is a root of `E.charpoly = ∏ j, (X - C (ev j))`, hence equals some `ev j`!
      have hcp : E.charpoly = (diagonal ev).charpoly := by
        rw [hE_diag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
      have hmem : hE_herm.eigenvalues i ∈ E.charpoly.roots := by
        rw [hE_herm.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod] at hmem
      · simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
          Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hmem
        rcases hmem with ⟨j, hj⟩
        rw [hj]
        exact hev_le j
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    rw [Real.norm_eq_abs]
    have htr_le := abs_trace_mul_le_of_eigenvalues_bound H E hE_herm hBval_nn heigE_le
    calc |(H * E).trace|
        ≤ (∑ i : Fin m, ∑ j : Fin m, |H i j|) * (Real.sqrt m * Bval) := htr_le
      _ = bound t := by simp only [bound, Bconst, Bval]; ring
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_inv_add_pos_sq hcMin_pos).const_mul Bconst
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ x ∈ s, HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have hx_Ioo := hs_sub x hx
    exact hasDerivAt_trace_resolvent B₁ H
      (posDef_add_smul_one (hpd_all x hx_Ioo.1 hx_Ioo.2) ht.le)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2
  rw [trace_deriv_integral_eq (hpd_all lam hlam0 hlam1) hBtr] at hmain
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [hs_nhds] with x hx
  exact spectralEntropy_eq_integral (hpd_all x (hs_sub x hx).1 (hs_sub x hx).2)

/-! ## Section 4: Orthogonal invariance and support restriction of `spectralEntropy` -/

private lemma spectralEntropy_eq_of_conj_diagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (U : Matrix (Fin n) (Fin n) ℝ) (hUtU : Uᵀ * U = 1) (d : Fin n → ℝ)
    (hdiag : A = U * diagonal d * Uᵀ) :
    OMA.S_mo_392789.spectralEntropy A = ∑ i : Fin n, d i * Real.log (d i) := by
  rw [OMA.S_mo_392789.spectralEntropy, dif_pos hA]
  have hcp : A.charpoly = (diagonal d).charpoly := by
    rw [hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have hroots : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map d Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod] at h1
    · have h2 : (Finset.univ.val.bind fun i => (Polynomial.X - Polynomial.C (d i)).roots) =
          Multiset.map d Finset.univ.val := by
        simp [Polynomial.roots_X_sub_C]
      simpa [h2] using h1.symm
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsum := congrArg (fun M : Multiset ℝ => (M.map fun x => x * Real.log x).sum) hroots
  simpa [Multiset.map_map, Function.comp_def, Finset.sum] using hsum

private lemma spectralEntropy_conj_orthog {n : ℕ}
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hQQ : Q * Qᵀ = 1) (_hQtQ : Qᵀ * Q = 1) :
    OMA.S_mo_392789.spectralEntropy (Qᵀ * A * Q) = OMA.S_mo_392789.spectralEntropy A := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  obtain ⟨hspec, _, hUtU⟩ := spectral_decomp hA
  have hH' : (Qᵀ * A * Q).IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    have hAt : Aᵀ = A := hA.eq
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAt, Matrix.mul_assoc]
  have hdiag : Qᵀ * A * Q = (Qᵀ * U) * diagonal hA.eigenvalues * (Qᵀ * U)ᵀ := by
    conv_lhs => rw [hspec]
    simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hUt' : (Qᵀ * U)ᵀ * (Qᵀ * U) = 1 := by
    calc (Qᵀ * U)ᵀ * (Qᵀ * U) = Uᵀ * (Q * Qᵀ) * U := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hQQ, Matrix.mul_one]
      _ = 1 := hUtU
  rw [spectralEntropy_eq_of_conj_diagonal hH' (Qᵀ * U) hUt' hA.eigenvalues hdiag,
    OMA.S_mo_392789.spectralEntropy, dif_pos hA]

private lemma spectralEntropy_submatrix_of_zero_outside {n m : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (e : Fin m ⊕ Fin (n - m) ≃ Fin n)
    (hzero : ∀ i j : Fin n,
      (∃ k : Fin (n - m), i = e (Sum.inr k)) ∨ (∃ k : Fin (n - m), j = e (Sum.inr k)) →
      B i j = 0) :
    OMA.S_mo_392789.spectralEntropy B =
      OMA.S_mo_392789.spectralEntropy (B.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) := by
  let Bsub : Matrix (Fin m) (Fin m) ℝ := B.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  have hBsub : Bsub.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j
    simp only [Bsub, Matrix.transpose_apply, Matrix.submatrix_apply]
    have := congrFun (congrFun hB.eq (e (Sum.inl i))) (e (Sum.inl j))
    simpa using this
  let U : Matrix (Fin m) (Fin m) ℝ := hBsub.eigenvectorUnitary
  obtain ⟨hspec, hUU, hUtU⟩ := spectral_decomp hBsub
  -- Build an orthogonal matrix V on Fin n extending U on `e ∘ Sum.inl` and `1` on `e ∘ Sum.inr`
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    match e.symm i, e.symm j with
    | Sum.inl i', Sum.inl j' => U i' j'
    | Sum.inr k₁, Sum.inr k₂ => if k₁ = k₂ then 1 else 0
    | _, _ => 0
  let d : Fin n → ℝ := fun j =>
    match e.symm j with
    | Sum.inl j' => hBsub.eigenvalues j'
    | Sum.inr _ => 0
  have hVtV : Vᵀ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [← Fintype.sum_equiv e (fun x => Vᵀ i (e x) * V (e x) j) (fun y => Vᵀ i y * V y j)
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    cases hi : e.symm i with
    | inl i' =>
      cases hj : e.symm j with
      | inl j' =>
        have h1 : (∑ x : Fin m, Vᵀ i (e (Sum.inl x)) * V (e (Sum.inl x)) j) = (Uᵀ * U) i' j' := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [V, hi, hj]
        have h2 : (∑ x : Fin (n - m), Vᵀ i (e (Sum.inr x)) * V (e (Sum.inr x)) j) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [V, hi]
        rw [h1, h2, add_zero, hUtU, Matrix.one_apply]
        have hiff : i' = j' ↔ i = j := by
          constructor
          · intro h; apply e.symm.injective; rw [hi, hj, h]
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
        simp [hiff]
      | inr j' =>
        have hne : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
        rw [if_neg hne]
        have h1 : (∑ x : Fin m, Vᵀ i (e (Sum.inl x)) * V (e (Sum.inl x)) j) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [V, hj]
        have h2 : (∑ x : Fin (n - m), Vᵀ i (e (Sum.inr x)) * V (e (Sum.inr x)) j) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [V, hi]
        rw [h1, h2, add_zero]
    | inr i' =>
      cases hj : e.symm j with
      | inl j' =>
        have hne : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
        rw [if_neg hne]
        have h1 : (∑ x : Fin m, Vᵀ i (e (Sum.inl x)) * V (e (Sum.inl x)) j) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [V, hi]
        have h2 : (∑ x : Fin (n - m), Vᵀ i (e (Sum.inr x)) * V (e (Sum.inr x)) j) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [V, hj]
        rw [h1, h2, add_zero]
      | inr j' =>
        have h1 : (∑ x : Fin m, Vᵀ i (e (Sum.inl x)) * V (e (Sum.inl x)) j) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [V, hi]
        have h2 : (∑ x : Fin (n - m), Vᵀ i (e (Sum.inr x)) * V (e (Sum.inr x)) j) =
            if i' = j' then 1 else 0 := by
          by_cases hij : i' = j' <;> simp [V, hi, hj, hij, Ne.symm]
        rw [h1, h2, zero_add]
        have hiff : i' = j' ↔ i = j := by
          constructor
          · intro h; apply e.symm.injective; rw [hi, hj, h]
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
        simp [hiff]
  have hdiag : B = V * diagonal d * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    rw [← Fintype.sum_equiv e (fun x => V i (e x) * d (e x) * Vᵀ (e x) j)
      (fun y => V i y * d y * Vᵀ y j) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    have hright : (∑ x : Fin (n - m), V i (e (Sum.inr x)) * d (e (Sum.inr x)) *
        Vᵀ (e (Sum.inr x)) j) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [d]
    rw [hright, add_zero]
    cases hi : e.symm i with
    | inl i' =>
      cases hj : e.symm j with
      | inl j' =>
        have hi_eq : i = e (Sum.inl i') := (e.symm_apply_eq.mp hi)
        have hj_eq : j = e (Sum.inl j') := (e.symm_apply_eq.mp hj)
        have hBsub_ij : B i j = Bsub i' j' := by
          simp only [Bsub, Matrix.submatrix_apply, Function.comp_apply, ← hi_eq, ← hj_eq]
        rw [hBsub_ij, hspec, Matrix.mul_apply]
        simp_rw [Matrix.mul_diagonal]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [V, d, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply, hi, hj]
        rfl
      | inr j' =>
        have hj_eq : j = e (Sum.inr j') := (e.symm_apply_eq.mp hj)
        rw [hzero i j (Or.inr ⟨j', hj_eq⟩)]
        symm
        exact Finset.sum_eq_zero fun x _ => by simp [V, hj]
    | inr i' =>
      have hi_eq : i = e (Sum.inr i') := (e.symm_apply_eq.mp hi)
      rw [hzero i j (Or.inl ⟨i', hi_eq⟩)]
      symm
      exact Finset.sum_eq_zero fun x _ => by simp [V, hi]
  rw [spectralEntropy_eq_of_conj_diagonal hB V hVtV d hdiag,
    OMA.S_mo_392789.spectralEntropy, dif_pos hBsub]
  rw [← Fintype.sum_equiv e (fun x => d (e x) * Real.log (d (e x)))
    (fun y => d y * Real.log (d y)) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  have h0 : (∑ x : Fin (n - m), d (e (Sum.inr x)) * Real.log (d (e (Sum.inr x)))) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [d]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [d]

/-! ## Section 5: PSD zero-diagonal row/column vanishing and quadratic form sandwich -/

private lemma posSemidef_entry_eq_zero_of_diag_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {j : Fin n} (hj : M j j = 0) :
    ∀ i : Fin n, M i j = 0 ∧ M j i = 0 := by
  intro i
  have hsym : M j i = M i j := by
    have := congrFun (congrFun hM.isHermitian.eq i) j
    simpa using this
  have hij : M i j = 0 := by
    by_contra hne
    let t : ℝ := -(M i i + 1) / (2 * M i j)
    let v : Fin n → ℝ := Pi.single i 1 + t • Pi.single j 1
    have hnn := hM.dotProduct_mulVec_nonneg v
    have hcalc : dotProduct v (M.mulVec v) = M i i + 2 * t * M i j := by
      simp only [v, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, Matrix.mulVec_single_one, single_dotProduct,
        smul_eq_mul, one_mul, Matrix.col_apply, hj, hsym]
      ring
    simp only [star_trivial] at hnn
    rw [hcalc] at hnn
    have h2 : 2 * t * M i j = -(M i i + 1) := by
      simp only [t]
      field_simp [hne]
    linarith
  exact ⟨hij, hsym.trans hij⟩

private lemma posSemidef_quad_split_bounds {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) (u v : Fin m → ℝ) :
    (1 / 2 : ℝ) * dotProduct v (M.mulVec v) - dotProduct u (M.mulVec u) ≤
      dotProduct (u + v) (M.mulVec (u + v)) ∧
    dotProduct (u + v) (M.mulVec (u + v)) ≤
      2 * dotProduct u (M.mulVec u) + 2 * dotProduct v (M.mulVec v) := by
  have hsym : dotProduct v (M.mulVec u) = dotProduct u (M.mulVec v) := by
    have hMt : Mᵀ = M := hM.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hMt, dotProduct_comm]
  have hexp : dotProduct (u + v) (M.mulVec (u + v)) =
      dotProduct u (M.mulVec u) + 2 * dotProduct u (M.mulVec v) + dotProduct v (M.mulVec v) := by
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hsym]; ring
  have h1 : 0 ≤ dotProduct ((2 : ℝ) • u + v) (M.mulVec ((2 : ℝ) • u + v)) := by
    simpa using hM.dotProduct_mulVec_nonneg ((2 : ℝ) • u + v)
  have h1e : dotProduct ((2 : ℝ) • u + v) (M.mulVec ((2 : ℝ) • u + v)) =
      4 * dotProduct u (M.mulVec u) + 4 * dotProduct u (M.mulVec v) + dotProduct v (M.mulVec v) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym]; ring
  have h2 : 0 ≤ dotProduct (u - v) (M.mulVec (u - v)) := by
    simpa using hM.dotProduct_mulVec_nonneg (u - v)
  have h2e : dotProduct (u - v) (M.mulVec (u - v)) =
      dotProduct u (M.mulVec u) - 2 * dotProduct u (M.mulVec v) + dotProduct v (M.mulVec v) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]; ring
  rw [h1e] at h1
  rw [h2e] at h2
  rw [hexp]
  exact ⟨by linarith, by linarith⟩

private lemma quad_le_l1_mul_norm_sq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    dotProduct x (M.mulVec x) ≤ (∑ i : Fin m, ∑ j : Fin m, |M i j|) * ∑ i : Fin m, (x i) ^ 2 := by
  have hdot : dotProduct x (M.mulVec x) = ∑ i : Fin m, ∑ j : Fin m, M i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdot]
  calc ∑ i : Fin m, ∑ j : Fin m, M i j * (x i * x j)
      ≤ ∑ i : Fin m, ∑ j : Fin m, |M i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have habs : M i j * (x i * x j) ≤ |M i j| * |x i * x j| := by
            rw [← abs_mul]; exact le_abs_self _
          have ham : |x i * x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
            rw [abs_mul]
            have : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
            nlinarith [sq_abs (x i), sq_abs (x j)]
          exact habs.trans (mul_le_mul_of_nonneg_left ham (abs_nonneg _))
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |M i j| * ∑ k : Fin m, (x k) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hi : (x i) ^ 2 ≤ ∑ k : Fin m, (x k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
          have hj : (x j) ^ 2 ≤ ∑ k : Fin m, (x k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
          linarith
    _ = (∑ i : Fin m, ∑ j : Fin m, |M i j|) * ∑ k : Fin m, (x k) ^ 2 := by
          simp_rw [← Finset.sum_mul]

/-! ## Section 6: Reduced asymptotic bound and main theorem -/

private lemma reduced_main_bound {m : ℕ}
    {B₁s B₂s : Matrix (Fin m) (Fin m) ℝ} {αs : Fin m → ℝ}
    (hB₁s_psd : B₁s.PosSemidef) (hB₂s_psd : B₂s.PosSemidef)
    (hαs_nn : ∀ i, 0 ≤ αs i)
    (hB₁s_diag : B₁s = diagonal αs)
    (hBtr_eq : (B₂s - B₁s).trace = 0)
    (hαs_pos : ∀ i : Fin m, αs i ≠ 0 → 0 < αs i)
    (hB₂s_diag_pos : ∀ i : Fin m, αs i = 0 → 0 < B₂s i i)
    (hB₂s_ker_diag : ∀ i j : Fin m, αs i = 0 → αs j = 0 →
      B₂s i j = if i = j then B₂s i i else 0) :
    ∃ C δ : ℝ, 0 < δ ∧
      ∀ lam : ℝ, 0 < lam → lam < δ →
        |deriv (fun x => OMA.S_mo_392789.spectralEntropy (B₁s + x • (B₂s - B₁s))) lam -
          (∑ i : Fin m, if αs i = 0 then B₂s i i else 0) * Real.log lam| ≤ C := by
  -- Step 4: Positive definiteness of B₁s + x • (B₂s - B₁s) on (0, 1)
  have hpd_all : ∀ x : ℝ, 0 < x → x < 1 → (B₁s + x • (B₂s - B₁s)).PosDef := by
    intro x hx0 hx1
    have hH : (B₁s + x • (B₂s - B₁s)).IsHermitian :=
      hB₁s_psd.isHermitian.add
        (isHermitian_smul_real x (hB₂s_psd.isHermitian.sub hB₁s_psd.isHermitian))
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hH, ?_⟩
    intro v hv
    have hconv : B₁s + x • (B₂s - B₁s) = (1 - x) • B₁s + x • B₂s := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hconv, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp only [star_trivial]
    have h1 : 0 ≤ dotProduct v (B₁s.mulVec v) := by simpa using hB₁s_psd.dotProduct_mulVec_nonneg v
    have h2 : 0 ≤ dotProduct v (B₂s.mulVec v) := by simpa using hB₂s_psd.dotProduct_mulVec_nonneg v
    by_cases h1pos : 0 < dotProduct v (B₁s.mulVec v)
    · nlinarith
    · have h1z : dotProduct v (B₁s.mulVec v) = 0 := le_antisymm (not_lt.mp h1pos) h1
      have hv_supp : ∀ i : Fin m, αs i ≠ 0 → v i = 0 := by
        intro i hi
        have hsum : ∑ j : Fin m, αs j * (v j) ^ 2 = 0 := by
          rw [hB₁s_diag] at h1z
          rw [← h1z]
          simp only [dotProduct, mulVec_diagonal]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hterm : αs i * (v i) ^ 2 = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            mul_nonneg (hαs_nn j) (sq_nonneg _)).mp hsum i (Finset.mem_univ i)
          exact this
        rcases mul_eq_zero.mp hterm with h | h
        · exact absurd h hi
        · exact sq_eq_zero_iff.mp h
      have h2eq : dotProduct v (B₂s.mulVec v) = ∑ i : Fin m, B₂s i i * (v i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : αs i = 0
        · rw [Finset.sum_eq_single i]
          · ring
          · intro j _ hji
            by_cases hj : αs j = 0
            · rw [hB₂s_ker_diag i j hi hj, if_neg (Ne.symm hji)]; ring
            · rw [hv_supp j hj]; ring
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [hv_supp i hi]
          simp
      have h2pos : 0 < dotProduct v (B₂s.mulVec v) := by
        rw [h2eq]
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v i₀ ≠ 0 := Function.ne_iff.mp hv
        have hi₀_ker : αs i₀ = 0 := by
          by_contra hne; exact hi₀ (hv_supp i₀ hne)
        have hterm : 0 < B₂s i₀ i₀ * (v i₀) ^ 2 :=
          mul_pos (hB₂s_diag_pos i₀ hi₀_ker) (sq_pos_of_ne_zero hi₀)
        have hle : B₂s i₀ i₀ * (v i₀) ^ 2 ≤ ∑ i : Fin m, B₂s i i * (v i) ^ 2 :=
          Finset.single_le_sum (f := fun i => B₂s i i * (v i) ^ 2) (fun i _ => by
            have hnn : 0 ≤ B₂s i i := by
              have := hB₂s_psd.dotProduct_mulVec_nonneg (Pi.single i 1)
              simpa [Matrix.mulVec_single_one, single_dotProduct] using this
            exact mul_nonneg hnn (sq_nonneg _)) (Finset.mem_univ i₀)
        linarith
      nlinarith
  -- Step 5: Construct explicit diagonal sandwich `(1/2) D(λ) ≤ B(λ) ≤ K₂ D(λ)` on `(0, δ)`
  let Ipos : Finset (Fin m) := Finset.univ.filter (fun i => αs i ≠ 0)
  let aMin : ℝ :=
    if h : Ipos.Nonempty then Ipos.inf' h αs else 1
  have haMin_pos : 0 < aMin := by
    by_cases h : Ipos.Nonempty
    · simp only [aMin, dif_pos h, Finset.lt_inf'_iff]
      intro i hi
      exact hαs_pos i (Finset.mem_filter.mp hi).2
    · simp [aMin, h]
  have hαs_ge_aMin : ∀ i : Fin m, αs i ≠ 0 → aMin ≤ αs i := by
    intro i hi
    have hmem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hne : Ipos.Nonempty := ⟨i, hmem⟩
    simp only [aMin, dif_pos hne]
    exact Finset.inf'_le αs hmem
  let M₂ : ℝ := ∑ i : Fin m, ∑ j : Fin m, |B₂s i j|
  have hM₂_nn : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Cplus : ℝ := M₂ / aMin
  have hCplus_nn : 0 ≤ Cplus := div_nonneg hM₂_nn haMin_pos.le
  let K₂ : ℝ := max (1 + 2 * Cplus) 2
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let δ : ℝ := min (1 / 2) (1 / (2 * (1 + Cplus)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / (2 * (1 + Cplus)) := min_le_right _ _
  let d : ℝ → Fin m → ℝ := fun lam i => if αs i = 0 then lam * B₂s i i else αs i
  have hd_pos : ∀ lam : ℝ, 0 < lam → ∀ i : Fin m, 0 < d lam i := by
    intro lam hlam i
    by_cases hi : αs i = 0
    · simp only [d, hi, ↓reduceIte]; exact mul_pos hlam (hB₂s_diag_pos i hi)
    · simp only [d, hi, ↓reduceIte]; exact hαs_pos i hi
  -- Shared quadratic-form split inequalities on `x = xP + xK`
  have hquad_aux : ∀ (lam : ℝ) (x : Fin m → ℝ),
      let xP : Fin m → ℝ := fun i => if αs i = 0 then 0 else x i
      let xK : Fin m → ℝ := fun i => if αs i = 0 then x i else 0
      dotProduct xP (B₂s.mulVec xP) ≤ Cplus * dotProduct x (B₁s.mulVec x) ∧
      (1 / 2 : ℝ) * dotProduct xK (B₂s.mulVec xK) - dotProduct xP (B₂s.mulVec xP) ≤
        dotProduct x (B₂s.mulVec x) ∧
      dotProduct x (B₂s.mulVec x) ≤
        2 * dotProduct xP (B₂s.mulVec xP) + 2 * dotProduct xK (B₂s.mulVec xK) ∧
      dotProduct x ((diagonal (d lam)).mulVec x) =
        dotProduct x (B₁s.mulVec x) + lam * dotProduct xK (B₂s.mulVec xK) := by
    intro lam x xP xK
    have hx_split : x = xP + xK := by
      ext i; by_cases hi : αs i = 0 <;> simp [xP, xK, hi]
    have hB₁_x : dotProduct x (B₁s.mulVec x) = ∑ i : Fin m, αs i * (xP i) ^ 2 := by
      rw [hB₁s_diag]
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : αs i = 0
      · simp [xP, hi]
      · simp only [xP, hi, ↓reduceIte]; ring
    have hB₂_xK : dotProduct xK (B₂s.mulVec xK) =
        ∑ i : Fin m, if αs i = 0 then B₂s i i * (x i) ^ 2 else 0 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : αs i = 0
      · simp only [xK, hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [if_pos hi]; ring
        · intro j _ hji
          by_cases hj : αs j = 0
          · rw [hB₂s_ker_diag i j hi hj, if_neg (Ne.symm hji)]; ring
          · simp [hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp [xK, hi]
    have hB₂_xP_le : dotProduct xP (B₂s.mulVec xP) ≤ Cplus * dotProduct x (B₁s.mulVec x) := by
      have h1 := quad_le_l1_mul_norm_sq B₂s xP
      have h2 : aMin * ∑ i : Fin m, (xP i) ^ 2 ≤ dotProduct x (B₁s.mulVec x) := by
        rw [hB₁_x, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : αs i = 0
        · simp [xP, hi]
        · exact mul_le_mul_of_nonneg_right (hαs_ge_aMin i hi) (sq_nonneg _)
      have h3 : Cplus * (aMin * ∑ i : Fin m, (xP i) ^ 2) = M₂ * ∑ i : Fin m, (xP i) ^ 2 := by
        simp only [Cplus]; field_simp [haMin_pos.ne']
      calc dotProduct xP (B₂s.mulVec xP)
          ≤ M₂ * ∑ i : Fin m, (xP i) ^ 2 := h1
        _ = Cplus * (aMin * ∑ i : Fin m, (xP i) ^ 2) := h3.symm
        _ ≤ Cplus * dotProduct x (B₁s.mulVec x) := mul_le_mul_of_nonneg_left h2 hCplus_nn
    have hsplit_bds := posSemidef_quad_split_bounds hB₂s_psd xP xK
    have hD_x : dotProduct x ((diagonal (d lam)).mulVec x) =
        dotProduct x (B₁s.mulVec x) + lam * dotProduct xK (B₂s.mulVec xK) := by
      rw [hB₁_x, hB₂_xK, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : αs i = 0 <;> simp [d, xP, hi, sq] <;> ring
    refine ⟨hB₂_xP_le, ?_, ?_, hD_x⟩
    · rw [hx_split]; exact hsplit_bds.1
    · rw [hx_split]; exact hsplit_bds.2
  have hlo_sand : ∀ lam : ℝ, 0 < lam → lam < δ →
      ((B₁s + lam • (B₂s - B₁s)) - (1 / 2 : ℝ) • diagonal (d lam)).PosSemidef := by
    intro lam hlam0 hlamδ
    have hH : ((B₁s + lam • (B₂s - B₁s)) - (1 / 2 : ℝ) • diagonal (d lam)).IsHermitian :=
      (hB₁s_psd.isHermitian.add
        (isHermitian_smul_real lam (hB₂s_psd.isHermitian.sub hB₁s_psd.isHermitian))).sub
        (isHermitian_smul_real (1 / 2) (isHermitian_diagonal_real _))
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, ?_⟩
    intro x
    simp only [star_trivial]
    obtain ⟨hB₂_xP_le, hB₂_lo, _, hD_x⟩ := hquad_aux lam x
    have hconv : B₁s + lam • (B₂s - B₁s) = (1 - lam) • B₁s + lam • B₂s := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hcoeff : 1 / 2 ≤ 1 - lam * (1 + Cplus) := by
      have h1 : lam ≤ 1 / (2 * (1 + Cplus)) := le_trans hlamδ.le hδ_le_inv
      have h2 : 0 < 2 * (1 + Cplus) := by positivity
      have h3 : lam * (2 * (1 + Cplus)) ≤ 1 := (le_div_iff₀ h2).mp h1
      linarith
    have hB₁_nn : 0 ≤ dotProduct x (B₁s.mulVec x) := by
      simpa using hB₁s_psd.dotProduct_mulVec_nonneg x
    rw [sub_mulVec, dotProduct_sub, hconv, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hD_x]
    nlinarith
  have hhi_sand : ∀ lam : ℝ, 0 < lam → lam < δ →
      (K₂ • diagonal (d lam) - (B₁s + lam • (B₂s - B₁s))).PosSemidef := by
    intro lam hlam0 hlamδ
    have hH : (K₂ • diagonal (d lam) - (B₁s + lam • (B₂s - B₁s))).IsHermitian :=
      (isHermitian_smul_real K₂ (isHermitian_diagonal_real _)).sub
        (hB₁s_psd.isHermitian.add
          (isHermitian_smul_real lam (hB₂s_psd.isHermitian.sub hB₁s_psd.isHermitian)))
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, ?_⟩
    intro x
    simp only [star_trivial]
    obtain ⟨hB₂_xP_le, _, hB₂_hi, hD_x⟩ := hquad_aux lam x
    have hconv : B₁s + lam • (B₂s - B₁s) = (1 - lam) • B₁s + lam • B₂s := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hB₁_nn : 0 ≤ dotProduct x (B₁s.mulVec x) := by
      simpa using hB₁s_psd.dotProduct_mulVec_nonneg x
    have hB₂K_nn : 0 ≤ dotProduct (fun i => if αs i = 0 then x i else 0)
        (B₂s.mulVec (fun i => if αs i = 0 then x i else 0)) := by
      simpa using hB₂s_psd.dotProduct_mulVec_nonneg (fun i => if αs i = 0 then x i else 0)
    have hlam1 : lam ≤ 1 := by linarith
    have hK1 : 1 + 2 * Cplus ≤ K₂ := le_max_left _ _
    have hK2 : 2 ≤ K₂ := le_max_right _ _
    have h1 : lam * dotProduct x (B₂s.mulVec x) ≤
        2 * lam * Cplus * dotProduct x (B₁s.mulVec x) +
          2 * lam * dotProduct (fun i => if αs i = 0 then x i else 0)
            (B₂s.mulVec (fun i => if αs i = 0 then x i else 0)) := by
      have ha := mul_le_mul_of_nonneg_left hB₂_hi hlam0.le
      have hb := mul_le_mul_of_nonneg_left hB₂_xP_le (show 0 ≤ 2 * lam by positivity)
      linarith
    have h2 : (1 - lam) * dotProduct x (B₁s.mulVec x) +
          2 * lam * Cplus * dotProduct x (B₁s.mulVec x) ≤
        K₂ * dotProduct x (B₁s.mulVec x) := by
      have hcoef : 1 - lam + 2 * lam * Cplus ≤ K₂ := by
        have : 2 * lam * Cplus ≤ 2 * Cplus := by nlinarith
        linarith
      have hm := mul_le_mul_of_nonneg_right hcoef hB₁_nn
      linarith
    have h3 : 2 * lam * dotProduct (fun i => if αs i = 0 then x i else 0)
          (B₂s.mulVec (fun i => if αs i = 0 then x i else 0)) ≤
        K₂ * (lam * dotProduct (fun i => if αs i = 0 then x i else 0)
          (B₂s.mulVec (fun i => if αs i = 0 then x i else 0))) := by
      have hlamK : 0 ≤ lam * dotProduct (fun i => if αs i = 0 then x i else 0)
          (B₂s.mulVec (fun i => if αs i = 0 then x i else 0)) :=
        mul_nonneg hlam0.le hB₂K_nn
      nlinarith
    rw [sub_mulVec, dotProduct_sub, hconv, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hD_x, mul_add]
    linarith
  -- Step 6: Extract explicit constant C from the diagonal log bounds
  let c1Lo : ℝ := ∑ i : Fin m, B₁s i i * Real.log ((1 / 2 : ℝ) * (if αs i = 0 then B₂s i i else αs i))
  let c1Hi : ℝ := ∑ i : Fin m, B₁s i i * Real.log (K₂ * (if αs i = 0 then B₂s i i else αs i))
  let c2Lo : ℝ := ∑ i : Fin m, B₂s i i * Real.log ((1 / 2 : ℝ) * (if αs i = 0 then B₂s i i else αs i))
  let c2Hi : ℝ := ∑ i : Fin m, B₂s i i * Real.log (K₂ * (if αs i = 0 then B₂s i i else αs i))
  refine ⟨max |c2Hi - c1Lo| |c2Lo - c1Hi|, δ, hδ_pos, ?_⟩
  intro lam hlam0 hlamδ
  have hlam1 : lam < 1 := lt_of_lt_of_le hlamδ (hδ_le_half.trans (by norm_num))
  have hderiv : deriv (fun x => OMA.S_mo_392789.spectralEntropy (B₁s + x • (B₂s - B₁s))) lam =
      ((B₂s - B₁s) * matLog (B₁s + lam • (B₂s - B₁s))).trace :=
    (hasDerivAt_spectralEntropy_posDef hB₁s_psd hB₂s_psd hBtr_eq hpd_all hlam0 hlam1).deriv
  rw [hderiv, sub_mul, Matrix.trace_sub]
  have hDlo_eq : (1 / 2 : ℝ) • diagonal (d lam) = diagonal (fun i => (1 / 2 : ℝ) * d lam i) := by
    rw [← Matrix.diagonal_smul]; rfl
  have hDhi_eq : K₂ • diagonal (d lam) = diagonal (fun i => K₂ * d lam i) := by
    rw [← Matrix.diagonal_smul]; rfl
  have hDlo_pd : ((1 / 2 : ℝ) • diagonal (d lam)).PosDef := by
    rw [hDlo_eq]
    exact posDef_diagonal_real fun i => mul_pos (by norm_num) (hd_pos lam hlam0 i)
  have hDhi_pd : (K₂ • diagonal (d lam)).PosDef := by
    rw [hDhi_eq]
    exact posDef_diagonal_real fun i => mul_pos hK₂_pos (hd_pos lam hlam0 i)
  have hB_pd := hpd_all lam hlam0 hlam1
  have hlog_lo := posSemidef_matLog_sub_of_le hDlo_pd hB_pd (hlo_sand lam hlam0 hlamδ)
  have hlog_hi := posSemidef_matLog_sub_of_le hB_pd hDhi_pd (hhi_sand lam hlam0 hlamδ)
  have hmatLog_lo : matLog ((1 / 2 : ℝ) • diagonal (d lam)) =
      diagonal (fun i => Real.log ((1 / 2 : ℝ) * d lam i)) := by
    rw [hDlo_eq]
    exact matLog_diagonal _ fun i => mul_pos (by norm_num) (hd_pos lam hlam0 i)
  have hmatLog_hi : matLog (K₂ • diagonal (d lam)) =
      diagonal (fun i => Real.log (K₂ * d lam i)) := by
    rw [hDhi_eq]
    exact matLog_diagonal _ fun i => mul_pos hK₂_pos (hd_pos lam hlam0 i)
  have htr1_lo : c1Lo ≤ (B₁s * matLog (B₁s + lam • (B₂s - B₁s))).trace := by
    have h1 := trace_mul_mono hB₁s_psd hlog_lo
    rw [hmatLog_lo] at h1
    have heq : (B₁s * diagonal (fun i => Real.log ((1 / 2 : ℝ) * d lam i))).trace = c1Lo := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c1Lo]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : αs i = 0
      · simp [hB₁s_diag, hi]
      · simp [d, hi]
    rwa [heq] at h1
  have htr1_hi : (B₁s * matLog (B₁s + lam • (B₂s - B₁s))).trace ≤ c1Hi := by
    have h1 := trace_mul_mono hB₁s_psd hlog_hi
    rw [hmatLog_hi] at h1
    have heq : (B₁s * diagonal (fun i => Real.log (K₂ * d lam i))).trace = c1Hi := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c1Hi]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : αs i = 0
      · simp [hB₁s_diag, hi]
      · simp [d, hi]
    rwa [heq] at h1
  have htr2_lo : c2Lo + (∑ i : Fin m, if αs i = 0 then B₂s i i else 0) * Real.log lam ≤
      (B₂s * matLog (B₁s + lam • (B₂s - B₁s))).trace := by
    have h1 := trace_mul_mono hB₂s_psd hlog_lo
    rw [hmatLog_lo] at h1
    have heq : (B₂s * diagonal (fun i => Real.log ((1 / 2 : ℝ) * d lam i))).trace =
        c2Lo + (∑ i : Fin m, if αs i = 0 then B₂s i i else 0) * Real.log lam := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c2Lo, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : αs i = 0
      · simp only [d, hi, ↓reduceIte]
        have h1 : (1 / 2 : ℝ) * (lam * B₂s i i) = ((1 / 2 : ℝ) * B₂s i i) * lam := by ring
        rw [h1, Real.log_mul (mul_pos (by norm_num) (hB₂s_diag_pos i hi)).ne' hlam0.ne']
        ring
      · simp [d, hi]
    rwa [heq] at h1
  have htr2_hi : (B₂s * matLog (B₁s + lam • (B₂s - B₁s))).trace ≤
      c2Hi + (∑ i : Fin m, if αs i = 0 then B₂s i i else 0) * Real.log lam := by
    have h1 := trace_mul_mono hB₂s_psd hlog_hi
    rw [hmatLog_hi] at h1
    have heq : (B₂s * diagonal (fun i => Real.log (K₂ * d lam i))).trace =
        c2Hi + (∑ i : Fin m, if αs i = 0 then B₂s i i else 0) * Real.log lam := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c2Hi, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : αs i = 0
      · simp only [d, hi, ↓reduceIte]
        have h1 : K₂ * (lam * B₂s i i) = (K₂ * B₂s i i) * lam := by ring
        rw [h1, Real.log_mul (mul_pos hK₂_pos (hB₂s_diag_pos i hi)).ne' hlam0.ne']
        ring
      · simp [d, hi]
    rwa [heq] at h1
  rw [abs_le]
  have hA : c2Lo - c1Hi ≤
      (B₂s * matLog (B₁s + lam • (B₂s - B₁s))).trace -
        (B₁s * matLog (B₁s + lam • (B₂s - B₁s))).trace -
        (∑ i : Fin m, if αs i = 0 then B₂s i i else 0) * Real.log lam := by linarith
  have hB : (B₂s * matLog (B₁s + lam • (B₂s - B₁s))).trace -
        (B₁s * matLog (B₁s + lam • (B₂s - B₁s))).trace -
        (∑ i : Fin m, if αs i = 0 then B₂s i i else 0) * Real.log lam ≤ c2Hi - c1Lo := by
    linarith
  constructor
  · have : -(max |c2Hi - c1Lo| |c2Lo - c1Hi|) ≤ c2Lo - c1Hi := by
      have := neg_abs_le (c2Lo - c1Hi)
      have := le_max_right |c2Hi - c1Lo| |c2Lo - c1Hi|
      linarith
    linarith
  · have : c2Hi - c1Lo ≤ max |c2Hi - c1Lo| |c2Lo - c1Hi| :=
      (le_abs_self _).trans (le_max_left _ _)
    linarith

private theorem main_proof :
    ∀ (n : ℕ) (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ),
      T₁.PosSemidef → T₂.PosSemidef → T₁.trace = 1 → T₂.trace = 1 →
      let f : ℝ → ℝ := fun lam => OMA.S_mo_392789.spectralEntropy (T₁ + lam • (T₂ - T₁))
      ∃ C δ : ℝ, 0 < δ ∧
        ∀ lam : ℝ, 0 < lam → lam < δ →
          |deriv f lam - OMA.S_mo_392789.kerProjTrace T₁ T₂ * Real.log lam| ≤ C := by
  intro n T₁ T₂ hT₁ hT₂ htr₁ htr₂ f
  -- Step 1: Diagonalize T₁ using U₁ = hT₁.isHermitian.eigenvectorUnitary
  let U₁ : Matrix (Fin n) (Fin n) ℝ := hT₁.isHermitian.eigenvectorUnitary
  obtain ⟨hT₁spec, hU₁U₁, hU₁tU₁⟩ := spectral_decomp hT₁.isHermitian
  let α : Fin n → ℝ := hT₁.isHermitian.eigenvalues
  have hα_nn : ∀ i, 0 ≤ α i := hT₁.eigenvalues_nonneg
  let A₁ : Matrix (Fin n) (Fin n) ℝ := U₁ᵀ * T₁ * U₁
  let A₂ : Matrix (Fin n) (Fin n) ℝ := U₁ᵀ * T₂ * U₁
  have hA₁_diag : A₁ = diagonal α := by
    have hT₁spec' : T₁ = U₁ * diagonal α * U₁ᵀ := hT₁spec
    calc U₁ᵀ * T₁ * U₁ = (U₁ᵀ * U₁) * diagonal α * (U₁ᵀ * U₁) := by
          conv_lhs => rw [hT₁spec']
          simp only [Matrix.mul_assoc]
      _ = diagonal α := by rw [hU₁tU₁, Matrix.one_mul, Matrix.mul_one]
  have hA₂_psd : A₂.PosSemidef := by
    have := hT₂.conjTranspose_mul_mul_same U₁
    simpa [A₂, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  have hker_eq_A₂ : OMA.S_mo_392789.kerProjTrace T₁ T₂ =
      ∑ i : Fin n, if α i = 0 then A₂ i i else 0 := by
    rw [OMA.S_mo_392789.kerProjTrace, dif_pos hT₁.isHermitian]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if α i = 0 then dotProduct (hT₁.isHermitian.eigenvectorBasis i : Fin n → ℝ)
      (T₂.mulVec (hT₁.isHermitian.eigenvectorBasis i : Fin n → ℝ)) else 0) =
      if α i = 0 then A₂ i i else 0
    by_cases hi : α i = 0
    · simp only [hi, ↓reduceIte]
      have hcol : U₁.mulVec (Pi.single i 1) = ⇑(hT₁.isHermitian.eigenvectorBasis i) :=
        hT₁.isHermitian.eigenvectorUnitary_mulVec i
      have hA₂ii : A₂ i i = dotProduct (U₁.mulVec (Pi.single i 1))
          (T₂.mulVec (U₁.mulVec (Pi.single i 1))) := conj_diag_entry U₁ T₂ i
      rw [hA₂ii, hcol]
    · simp [hi]
  -- Step 2: Diagonalize the ker(T₁) block of A₂!
  let eK : Fin (Fintype.card {i : Fin n // α i = 0}) ≃ {i : Fin n // α i = 0} :=
    (Fintype.equivFin {i : Fin n // α i = 0}).symm
  let D₀ : Matrix (Fin (Fintype.card {i : Fin n // α i = 0}))
      (Fin (Fintype.card {i : Fin n // α i = 0})) ℝ :=
    A₂.submatrix (fun k => (eK k).1) (fun k => (eK k).1)
  have hD₀_psd : D₀.PosSemidef := hA₂_psd.submatrix (fun k => (eK k).1)
  let V₀ : Matrix (Fin (Fintype.card {i : Fin n // α i = 0}))
      (Fin (Fintype.card {i : Fin n // α i = 0})) ℝ := hD₀_psd.isHermitian.eigenvectorUnitary
  obtain ⟨hD₀spec, hV₀V₀, hV₀tV₀⟩ := spectral_decomp hD₀_psd.isHermitian
  -- Extend V₀ by identity on {i | α i ≠ 0} to an orthogonal matrix U₂ on Fin n
  let U₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if hi : α i = 0 then
      if hj : α j = 0 then V₀ (eK.symm ⟨i, hi⟩) (eK.symm ⟨j, hj⟩) else 0
    else if i = j then 1 else 0
  have hU₂tU₂ : U₂ᵀ * U₂ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : α i = 0
    · by_cases hj : α j = 0
      · have hsplit : (∑ x : Fin n, U₂ᵀ i x * U₂ x j) =
            ∑ k : Fin (Fintype.card {x : Fin n // α x = 0}),
              V₀ᵀ (eK.symm ⟨i, hi⟩) k * V₀ k (eK.symm ⟨j, hj⟩) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => α x = 0))]
          · refine Finset.sum_bij (fun x hx => eK.symm ⟨x, (Finset.mem_filter.mp hx).2⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ hx₁ x₂ hx₂ h
              have := congrArg Subtype.val (eK.symm.injective h)
              exact this
            · intro k _
              refine ⟨(eK k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eK k).2⟩, ?_⟩
              simp
            · intro x hx
              have hx0 : α x = 0 := (Finset.mem_filter.mp hx).2
              simp [U₂, hi, hj, hx0]
          · intro x _ hx
            have hxne : α x ≠ 0 := by simpa using hx
            have hxi : x ≠ i := fun h => hxne (h ▸ hi)
            simp [U₂, hxne, hxi]
        rw [hsplit, ← Matrix.mul_apply, hV₀tV₀, Matrix.one_apply]
        have hiff : eK.symm ⟨i, hi⟩ = eK.symm ⟨j, hj⟩ ↔ i = j := by
          constructor
          · intro h; exact congrArg Subtype.val (eK.symm.injective h)
          · intro h; subst h; rfl
        simp [hiff]
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : α x = 0
        · simp [U₂, hi, hj, hx]
        · have hxi : x ≠ i := fun h => hx (h ▸ hi)
          simp [U₂, hx, hxi]
    · by_cases hj : α j = 0
      · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : α x = 0
        · simp [U₂, hi, hj, hx]
        · have hxj : x ≠ j := fun h => hx (h ▸ hj)
          simp [U₂, hx, hxj]
      · rw [Finset.sum_eq_single i]
        · simp [U₂, hi]
        · intro x _ hxi
          by_cases hx : α x = 0 <;> simp [U₂, hi, hx, hxi]
        · intro h; exact absurd (Finset.mem_univ i) h
  have hU₂U₂t : U₂ * U₂ᵀ = 1 := mul_eq_one_comm.mp hU₂tU₂
  -- Combined orthogonal matrix Q = U₁ * U₂
  let Q : Matrix (Fin n) (Fin n) ℝ := U₁ * U₂
  have hQtQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = U₂ᵀ * (U₁ᵀ * U₁) * U₂ := by simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U₂ᵀ * U₂ := by rw [hU₁tU₁, Matrix.mul_one]
      _ = 1 := hU₂tU₂
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Qᵀ * T₁ * Q
  let B₂ : Matrix (Fin n) (Fin n) ℝ := Qᵀ * T₂ * Q
  have hB₁_diag : B₁ = diagonal α := by
    have h1 : B₁ = U₂ᵀ * diagonal α * U₂ := by
      calc Qᵀ * T₁ * Q = U₂ᵀ * (U₁ᵀ * T₁ * U₁) * U₂ := by
            simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = U₂ᵀ * diagonal α * U₂ := by rw [← hA₁_diag]
    rw [h1]
    have hdiag_U₂ : diagonal α * U₂ = diagonal α := by
      ext i j
      rw [diagonal_mul, Matrix.diagonal_apply]
      by_cases hi : α i = 0
      · simp [hi]
      · simp [U₂, hi]
    rw [Matrix.mul_assoc, hdiag_U₂]
    have hU₂t_diag : U₂ᵀ * diagonal α = diagonal α := by
      have := congrArg Matrix.transpose hdiag_U₂
      simpa [Matrix.transpose_mul] using this
    exact hU₂t_diag
  have hB₂_psd : B₂.PosSemidef := by
    have := hT₂.conjTranspose_mul_mul_same Q
    simpa [B₂, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  have hB₁_psd : B₁.PosSemidef := by
    have := hT₁.conjTranspose_mul_mul_same Q
    simpa [B₁, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  have hB₂_ker_block : ∀ (i j : Fin n) (hi : α i = 0) (hj : α j = 0),
      B₂ i j = if i = j then hD₀_psd.isHermitian.eigenvalues (eK.symm ⟨i, hi⟩) else 0 := by
    intro i j hi hj
    have hB₂_eq : B₂ = U₂ᵀ * A₂ * U₂ := by
      simp only [B₂, A₂, Q, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hB₂_eq, Matrix.mul_apply]
    have hsum1 : ∀ y : Fin n, (U₂ᵀ * A₂) i y * U₂ y j =
        if hy : α y = 0 then (U₂ᵀ * A₂) i y * V₀ (eK.symm ⟨y, hy⟩) (eK.symm ⟨j, hj⟩) else 0 := by
      intro y
      by_cases hy : α y = 0
      · simp [U₂, hy, hj]
      · have hyj : y ≠ j := fun h => hy (h ▸ hj)
        simp [U₂, hy, hyj]
    simp_rw [hsum1]
    have hsum2 : ∀ y : Fin n, (U₂ᵀ * A₂) i y =
        ∑ k : Fin (Fintype.card {x : Fin n // α x = 0}),
          V₀ᵀ (eK.symm ⟨i, hi⟩) k * A₂ (eK k).1 y := by
      intro y
      rw [Matrix.mul_apply, ← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter fun x => α x = 0))]
      · refine Finset.sum_bij (fun x hx => eK.symm ⟨x, (Finset.mem_filter.mp hx).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact congrArg Subtype.val (eK.symm.injective h)
        · intro k _
          exact ⟨(eK k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eK k).2⟩, by simp⟩
        · intro x hx
          have hx0 : α x = 0 := (Finset.mem_filter.mp hx).2
          simp [U₂, hi, hx0]
      · intro x _ hx
        have hxne : α x ≠ 0 := by simpa using hx
        have hxi : x ≠ i := fun h => hxne (h ▸ hi)
        simp [U₂, hxne, hxi]
    have hfin : (∑ y : Fin n,
        if hy : α y = 0 then (U₂ᵀ * A₂) i y * V₀ (eK.symm ⟨y, hy⟩) (eK.symm ⟨j, hj⟩) else 0) =
        (V₀ᵀ * D₀ * V₀) (eK.symm ⟨i, hi⟩) (eK.symm ⟨j, hj⟩) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y => α y = 0))]
      · rw [Matrix.mul_apply]
        refine Finset.sum_bij (fun y hy => eK.symm ⟨y, (Finset.mem_filter.mp hy).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro y₁ _ y₂ _ h; exact congrArg Subtype.val (eK.symm.injective h)
        · intro k _
          exact ⟨(eK k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eK k).2⟩, by simp⟩
        · intro y hy
          have hy0 : α y = 0 := (Finset.mem_filter.mp hy).2
          simp only [hy0, ↓reduceDIte, hsum2 y, Matrix.mul_apply]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [D₀]
      · intro y _ hy
        have hyne : α y ≠ 0 := by simpa using hy
        simp [hyne]
    rw [hfin]
    have hV₀D₀ : V₀ᵀ * D₀ * V₀ = diagonal hD₀_psd.isHermitian.eigenvalues := by
      have hD₀spec' : D₀ = V₀ * diagonal hD₀_psd.isHermitian.eigenvalues * V₀ᵀ := hD₀spec
      calc V₀ᵀ * D₀ * V₀ = (V₀ᵀ * V₀) * diagonal hD₀_psd.isHermitian.eigenvalues * (V₀ᵀ * V₀) := by
            conv_lhs => rw [hD₀spec']
            simp only [Matrix.mul_assoc]
        _ = diagonal hD₀_psd.isHermitian.eigenvalues := by
            rw [hV₀tV₀, Matrix.one_mul, Matrix.mul_one]
    rw [hV₀D₀, Matrix.diagonal_apply]
    have hiff : eK.symm ⟨i, hi⟩ = eK.symm ⟨j, hj⟩ ↔ i = j := by
      constructor
      · intro h; exact congrArg Subtype.val (eK.symm.injective h)
      · intro h; subst h; rfl
    simp [hiff]
  have hker_eq_B₂ : OMA.S_mo_392789.kerProjTrace T₁ T₂ =
      ∑ i : Fin n, if α i = 0 then B₂ i i else 0 := by
    rw [hker_eq_A₂]
    have h1 : (∑ i : Fin n, if α i = 0 then A₂ i i else 0) = D₀.trace := by
      rw [Matrix.trace, ← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter fun i => α i = 0))]
      · refine Finset.sum_bij (fun i hi => eK.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val (eK.symm.injective h)
        · intro k _
          exact ⟨(eK k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eK k).2⟩, by simp⟩
        · intro i hi
          have hi0 : α i = 0 := (Finset.mem_filter.mp hi).2
          simp [hi0, D₀]
      · intro i _ hi
        have hine : α i ≠ 0 := by simpa using hi
        simp [hine]
    have h2 : (∑ i : Fin n, if α i = 0 then B₂ i i else 0) =
        ∑ k : Fin (Fintype.card {x : Fin n // α x = 0}), hD₀_psd.isHermitian.eigenvalues k := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i => α i = 0))]
      · refine Finset.sum_bij (fun i hi => eK.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val (eK.symm.injective h)
        · intro k _
          exact ⟨(eK k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eK k).2⟩, by simp⟩
        · intro i hi
          have hi0 : α i = 0 := (Finset.mem_filter.mp hi).2
          simp [hi0, hB₂_ker_block i i hi0 hi0]
      · intro i _ hi
        have hine : α i ≠ 0 := by simpa using hi
        simp [hine]
    rw [h1, h2]
    conv_lhs => rw [hD₀spec]
    rw [Matrix.trace_mul_cycle, hV₀tV₀, Matrix.one_mul, Matrix.trace_diagonal]
  -- Step 3: Restrict to active support S = {i | α i ≠ 0 ∨ B₂ i i ≠ 0}
  let pS : Fin n → Prop := fun i => α i ≠ 0 ∨ B₂ i i ≠ 0
  let m : ℕ := Fintype.card {i : Fin n // pS i}
  have hm_le : m ≤ n := by
    calc m = Fintype.card {i : Fin n // pS i} := rfl
      _ ≤ Fintype.card (Fin n) := Fintype.card_subtype_le pS
      _ = n := Fintype.card_fin n
  have hcompl_card : Fintype.card {i : Fin n // ¬ pS i} = n - m := by
    have hc := Fintype.card_subtype_compl pS
    rw [Fintype.card_fin] at hc
    omega
  let eL : Fin m ≃ {i : Fin n // pS i} := (Fintype.equivFin {i : Fin n // pS i}).symm
  let eR : Fin (n - m) ≃ {i : Fin n // ¬ pS i} :=
    (Equiv.cast (congrArg Fin hcompl_card.symm)).trans
      (Fintype.equivFin {i : Fin n // ¬ pS i}).symm
  let eFull : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    (Equiv.sumCongr eL eR).trans (Equiv.sumCompl pS)
  have heFull_inl : ∀ i : Fin m, pS (eFull (Sum.inl i)) := fun i => (eL i).2
  have heFull_inr : ∀ k : Fin (n - m), ¬ pS (eFull (Sum.inr k)) := fun k => (eR k).2
  -- Rows and columns outside S vanish for both B₁ and B₂
  have hB₁_zero_out : ∀ i j : Fin n,
      (∃ k : Fin (n - m), i = eFull (Sum.inr k)) ∨
      (∃ k : Fin (n - m), j = eFull (Sum.inr k)) → B₁ i j = 0 := by
    intro i j h
    rw [hB₁_diag, Matrix.diagonal_apply]
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hnp : ¬ pS (eFull (Sum.inr k)) := heFull_inr k
      have hα0 : α (eFull (Sum.inr k)) = 0 := by tauto
      simp [hα0]
    · by_cases hij : i = eFull (Sum.inr k)
      · subst hij
        have hnp : ¬ pS (eFull (Sum.inr k)) := heFull_inr k
        have hα0 : α (eFull (Sum.inr k)) = 0 := by tauto
        simp [hα0]
      · simp [hij]
  have hB₂_zero_out : ∀ i j : Fin n,
      (∃ k : Fin (n - m), i = eFull (Sum.inr k)) ∨
      (∃ k : Fin (n - m), j = eFull (Sum.inr k)) → B₂ i j = 0 := by
    intro i j h
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hnp : ¬ pS (eFull (Sum.inr k)) := heFull_inr k
      have hB0 : B₂ (eFull (Sum.inr k)) (eFull (Sum.inr k)) = 0 := by tauto
      exact (posSemidef_entry_eq_zero_of_diag_zero hB₂_psd hB0 j).2
    · have hnp : ¬ pS (eFull (Sum.inr k)) := heFull_inr k
      have hB0 : B₂ (eFull (Sum.inr k)) (eFull (Sum.inr k)) = 0 := by tauto
      exact (posSemidef_entry_eq_zero_of_diag_zero hB₂_psd hB0 i).1
  let B₁s : Matrix (Fin m) (Fin m) ℝ := B₁.submatrix (eFull ∘ Sum.inl) (eFull ∘ Sum.inl)
  let B₂s : Matrix (Fin m) (Fin m) ℝ := B₂.submatrix (eFull ∘ Sum.inl) (eFull ∘ Sum.inl)
  have hB₁s_psd : B₁s.PosSemidef := hB₁_psd.submatrix (eFull ∘ Sum.inl)
  have hB₂s_psd : B₂s.PosSemidef := hB₂_psd.submatrix (eFull ∘ Sum.inl)
  let αs : Fin m → ℝ := fun i => α (eFull (Sum.inl i))
  have hB₁s_diag : B₁s = diagonal αs := by
    ext i j
    simp only [B₁s, Matrix.submatrix_apply, Function.comp_apply, hB₁_diag, Matrix.diagonal_apply,
      αs]
    have hiff : eFull (Sum.inl i) = eFull (Sum.inl j) ↔ i = j := by
      constructor
      · intro h; exact Sum.inl.inj (eFull.injective h)
      · intro h; rw [h]
    simp [hiff]
  have hf_eq : ∀ lam : ℝ,
      f lam = OMA.S_mo_392789.spectralEntropy (B₁s + lam • (B₂s - B₁s)) := by
    intro lam
    have hH : (T₁ + lam • (T₂ - T₁)).IsHermitian :=
      hT₁.isHermitian.add (isHermitian_smul_real lam (hT₂.isHermitian.sub hT₁.isHermitian))
    have hconj : Qᵀ * (T₁ + lam • (T₂ - T₁)) * Q = B₁ + lam • (B₂ - B₁) := by
      simp only [B₁, B₂, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hHB : (B₁ + lam • (B₂ - B₁)).IsHermitian :=
      hB₁_psd.isHermitian.add
        (isHermitian_smul_real lam (hB₂_psd.isHermitian.sub hB₁_psd.isHermitian))
    have hzeroB : ∀ i j : Fin n,
        (∃ k : Fin (n - m), i = eFull (Sum.inr k)) ∨
        (∃ k : Fin (n - m), j = eFull (Sum.inr k)) →
        (B₁ + lam • (B₂ - B₁)) i j = 0 := by
      intro i j h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        hB₁_zero_out i j h, hB₂_zero_out i j h, sub_self, mul_zero, add_zero]
    have hsub_eq : (B₁ + lam • (B₂ - B₁)).submatrix (eFull ∘ Sum.inl) (eFull ∘ Sum.inl) =
        B₁s + lam • (B₂s - B₁s) := by
      ext i j; simp [B₁s, B₂s]
    calc f lam = OMA.S_mo_392789.spectralEntropy (Qᵀ * (T₁ + lam • (T₂ - T₁)) * Q) :=
          (spectralEntropy_conj_orthog hH hQQ hQtQ).symm
      _ = OMA.S_mo_392789.spectralEntropy (B₁ + lam • (B₂ - B₁)) := by rw [hconj]
      _ = OMA.S_mo_392789.spectralEntropy (B₁s + lam • (B₂s - B₁s)) := by
          rw [spectralEntropy_submatrix_of_zero_outside hHB eFull hzeroB, hsub_eq]
  have hBtr_eq : (B₂s - B₁s).trace = 0 := by
    have htr_sub : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        (∀ k : Fin (n - m), M (eFull (Sum.inr k)) (eFull (Sum.inr k)) = 0) →
        (M.submatrix (eFull ∘ Sum.inl) (eFull ∘ Sum.inl)).trace = M.trace := by
      intro M hM0
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Function.comp_apply]
      rw [← Fintype.sum_equiv eFull (fun x => M (eFull x) (eFull x)) (fun y => M y y)
        (fun _ => rfl), Fintype.sum_sum_type]
      have h0 : (∑ k : Fin (n - m), M (eFull (Sum.inr k)) (eFull (Sum.inr k))) = 0 :=
        Finset.sum_eq_zero fun k _ => hM0 k
      simp [h0]
    have h1 : B₁s.trace = 1 := by
      rw [htr_sub B₁ (fun k => hB₁_zero_out _ _ (Or.inl ⟨k, rfl⟩))]
      calc B₁.trace = (Qᵀ * T₁ * Q).trace := rfl
        _ = (Q * Qᵀ * T₁).trace := by rw [Matrix.trace_mul_cycle]
        _ = T₁.trace := by rw [hQQ, Matrix.one_mul]
        _ = 1 := htr₁
    have h2 : B₂s.trace = 1 := by
      rw [htr_sub B₂ (fun k => hB₂_zero_out _ _ (Or.inl ⟨k, rfl⟩))]
      calc B₂.trace = (Qᵀ * T₂ * Q).trace := rfl
        _ = (Q * Qᵀ * T₂).trace := by rw [Matrix.trace_mul_cycle]
        _ = T₂.trace := by rw [hQQ, Matrix.one_mul]
        _ = 1 := htr₂
    rw [Matrix.trace_sub, h2, h1, sub_self]
  have hker_eq_B₂s : OMA.S_mo_392789.kerProjTrace T₁ T₂ =
      ∑ i : Fin m, if αs i = 0 then B₂s i i else 0 := by
    rw [hker_eq_B₂]
    rw [← Fintype.sum_equiv eFull (fun x => if α (eFull x) = 0 then B₂ (eFull x) (eFull x) else 0)
      (fun y => if α y = 0 then B₂ y y else 0) (fun _ => rfl), Fintype.sum_sum_type]
    have h0 : (∑ k : Fin (n - m),
        if α (eFull (Sum.inr k)) = 0 then B₂ (eFull (Sum.inr k)) (eFull (Sum.inr k)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hB₂_zero_out _ _ (Or.inl ⟨k, rfl⟩)]; simp
    rw [h0, add_zero]
    rfl
  -- Check positivity of αs on I₊ and B₂s diagonal on J₊
  have hαs_pos : ∀ i : Fin m, αs i ≠ 0 → 0 < αs i := fun i hi =>
    lt_of_le_of_ne (hα_nn _) hi.symm
  have hB₂s_diag_pos : ∀ i : Fin m, αs i = 0 → 0 < B₂s i i := by
    intro i hi
    have hne : B₂s i i ≠ 0 := by
      have hp : pS (eFull (Sum.inl i)) := heFull_inl i
      rcases hp with h | h
      · exact absurd hi h
      · exact h
    have hnn : 0 ≤ B₂s i i := by
      have := hB₂s_psd.dotProduct_mulVec_nonneg (Pi.single i 1)
      simpa [Matrix.mulVec_single_one, single_dotProduct] using this
    exact lt_of_le_of_ne hnn hne.symm
  have hB₂s_ker_diag : ∀ i j : Fin m, αs i = 0 → αs j = 0 →
      B₂s i j = if i = j then B₂s i i else 0 := by
    intro i j hi hj
    simp only [B₂s, Matrix.submatrix_apply, Function.comp_apply]
    rw [hB₂_ker_block (eFull (Sum.inl i)) (eFull (Sum.inl j)) hi hj]
    rw [hB₂_ker_block (eFull (Sum.inl i)) (eFull (Sum.inl i)) hi hi, if_pos rfl]
    have hiff : eFull (Sum.inl i) = eFull (Sum.inl j) ↔ i = j := by
      constructor
      · intro h; exact Sum.inl.inj (eFull.injective h)
      · intro h; rw [h]
    simp [hiff]
  have hfeq : f = fun x => OMA.S_mo_392789.spectralEntropy (B₁s + x • (B₂s - B₁s)) :=
    funext hf_eq
  rw [hfeq, hker_eq_B₂s]
  exact reduced_main_bound hB₁s_psd hB₂s_psd (fun i => hα_nn _) hB₁s_diag hBtr_eq
    hαs_pos hB₂s_diag_pos hB₂s_ker_diag

end MO392789Proof

theorem OMA.solution : type_of% @OMA.S_mo_392789.main := MO392789Proof.main_proof
