import Mathlib

/-!
# The regularized Gaussian integral and its row quadratic form

Source: https://mathoverflow.net/questions/229725

For a fixed matrix, the regularized complex Gaussian integral is the inverse
determinant of the positive Hermitian Gram matrix. Scaling coordinate (i)
by its column scale yields the stated row quadratic form and a Jacobian.
The average of the logarithm is bounded above by the logarithm of the
average when the respective quantities are integrable.
-/

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder ENNReal

namespace OMA.S_mo_229725

noncomputable section

def colScale {n : ℕ} (σ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (σ i : ℂ))

def hessian {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let X := ω • (1 : Matrix (Fin n) (Fin n) ℂ) - J.map Complex.ofReal * colScale σ
  Xᴴ * X + (ε : ℂ) • 1

def A {n : ℕ} (y : Fin n → ℂ) (i j : Fin n) : ℝ :=
  (if i = j then 1 else 0) + 2 * (conj (y i) * y j).re / (n : ℝ)

def B {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (y : Fin n → ℂ) (k j : Fin n) : ℝ :=
  2 * (conj (ω * y k) * y j).re / (σ k * (n : ℝ))

def Q {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℂ) : ℝ :=
  (∑ i, (Complex.normSq ω / σ i ^ 2 + ε / σ i ^ 2) * Complex.normSq (y i)) / (n : ℝ) +
    (∑ k, ∑ i, ∑ j, J k i * A y i j * J k j) / 2 -
    ∑ k, ∑ j, B ω σ y k j * J k j

def complexIntegral {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (∫ z : EuclideanSpace ℂ (Fin n),
    Real.exp (-(star (WithLp.ofLp z) ⬝ᵥ (K *ᵥ WithLp.ofLp z)).re)) / Real.pi ^ n

def matrixWeight {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt ((n : ℝ) / (2 * Real.pi))) ^ (n * n) *
    Real.exp (-(n : ℝ) / 2 * ∑ i, ∑ j, (J i j) ^ 2))

def hatWeight {n : ℕ} (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ) (y : EuclideanSpace ℂ (Fin n)) :
    ℝ≥0∞ :=
  ∫⁻ J : Fin n → Fin n → ℝ, ENNReal.ofReal
    ((Real.sqrt ((n : ℝ) / (2 * Real.pi))) ^ (n * n) *
      Real.exp (-(n : ℝ) * Q ω σ ε J (WithLp.ofLp y)))

theorem main :
    (∀ (n : ℕ) (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ) (J : Matrix (Fin n) (Fin n) ℝ),
      0 < ε → (hessian ω σ ε J).PosDef) ∧
    (∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℂ),
      K.PosDef → complexIntegral K = (K.det.re)⁻¹) ∧
    (∀ (n : ℕ) (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
      (z : Fin n → ℂ), n ≠ 0 → (∀ i, σ i ≠ 0) →
      let y : Fin n → ℂ := fun i => (σ i : ℂ) * z i
      (n : ℝ) * Q ω σ ε J y =
        (star z ⬝ᵥ (hessian ω σ ε J *ᵥ z)).re + (n : ℝ) / 2 * ∑ i, ∑ j, (J i j) ^ 2) ∧
    (∀ (n : ℕ) (σ : Fin n → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℝ), (∀ i, σ i ≠ 0) →
      AEStronglyMeasurable f volume →
      (∫ z : EuclideanSpace ℂ (Fin n), f ((colScale σ).toEuclideanLin z)) =
        (∏ i, (σ i ^ 2)⁻¹) * ∫ y : EuclideanSpace ℂ (Fin n), f y) ∧
    (∀ (n : ℕ) (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ), n ≠ 0 → (∀ i, σ i ≠ 0) →
      (∫⁻ J : Fin n → Fin n → ℝ, matrixWeight J *
        ∫⁻ z : EuclideanSpace ℂ (Fin n), ENNReal.ofReal (Real.exp
          (-(star (WithLp.ofLp z) ⬝ᵥ (hessian ω σ ε J *ᵥ WithLp.ofLp z)).re))) =
        ENNReal.ofReal (∏ i, (σ i ^ 2)⁻¹) * ∫⁻ y, hatWeight ω σ ε y) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Ω → ℝ), (∀ᵐ x ∂μ, 0 < f x) → Integrable f μ →
      Integrable (fun x => Real.log (f x)) μ →
      (∫ x, Real.log (f x) ∂μ) ≤ Real.log (∫ x, f x ∂μ) ∧
      ((∫ x, Real.log (f x) ∂μ) = Real.log (∫ x, f x ∂μ) ↔
        f =ᵐ[μ] fun _ => ∫ x, f x ∂μ)) := by
  sorry

end
end OMA.S_mo_229725
