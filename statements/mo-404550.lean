import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# A finite calculation of the expected inverse compression for a real Gaussian matrix

Source: https://mathoverflow.net/questions/404550

The question requests a finite-dimensional calculation if possible. The
interval below can be computed by finite operations on polynomial coefficients.
Its error tends to zero for every strictly positive diagonal and every row
count from one through the number of columns.
-/
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology
namespace OMA.S_mo_404550
noncomputable section

abbrev Sample (m n : ℕ) := Fin m → Fin n → ℝ

def matrixGaussian (m n : ℕ) : Measure (Sample m n) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

def estimate {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :=
  Xᵀ * (X*A*Xᵀ)⁻¹ * X

def meanEntry {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∫ X : Sample m n, estimate (Matrix.diagonal a) X i j ∂matrixGaussian m n

abbrev Poly (m n : ℕ) := MvPolynomial (Fin m × Fin n) ℝ

def polynomialSample (m n : ℕ) : Matrix (Fin m) (Fin n) (Poly m n) :=
  fun i j => MvPolynomial.X (i,j)

def gram {n : ℕ} (m : ℕ) (a : Fin n → ℝ) : Matrix (Fin m) (Fin m) (Poly m n) :=
  let X := polynomialSample m n
  X * Matrix.diagonal (fun j => MvPolynomial.C (a j)) * Xᵀ

def cofactorEntry {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (i : Fin n) : Poly m n :=
  let X := polynomialSample m n
  (Xᵀ * (gram m a).adjugate * X) i i

def normalPower (k : ℕ) : ℝ :=
  if Even k then Nat.doubleFactorial (k-1) else 0

def normalMoment {m n : ℕ} (P : Poly m n) : ℝ :=
  ∑ f ∈ P.support, P.coeff f * ∏ ij : Fin m × Fin n, normalPower (f ij)

def tilted {m n : ℕ} (θ b : ℝ) (l : ℕ) (P : Poly m n) : ℝ :=
  normalMoment P / (((b/θ)^m)^l *
    (1+2*(l:ℝ)*θ)^(((m*n:ℕ):ℝ)/2+(m*l:ℕ)))

def errorFactor {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (θ b : ℝ) (K : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (K+2), (-1:ℝ)^l * (K+1).choose l *
    tilted θ b l ((gram m a).det^l)

def partialEntry {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (θ b : ℝ) (i : Fin n) (K : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (K+1), (-1:ℝ)^l * (K+1).choose (l+1) *
    tilted θ b (l+1) (cofactorEntry m a i * (gram m a).det^l)

theorem main : ∀ (m n : ℕ) (hm : 0<m) (hmn : m≤n) (a : Fin n → ℝ)
    (θ b : ℝ) (ht : 0<θ) (ha : ∀ i, 0<a i ∧ a i≤b),
    (∀ i j, i≠j → meanEntry m a i j = 0) ∧
    (∀ i K, partialEntry m a θ b i K ≤ meanEntry m a i i ∧
      meanEntry m a i i ≤ partialEntry m a θ b i K + errorFactor m a θ b K/a i) ∧
    Tendsto (errorFactor m a θ b) atTop (𝓝 0) := by
  sorry

end
end OMA.S_mo_404550
