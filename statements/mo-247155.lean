import Mathlib

/-!
# The Cauchy factor and Abel regularization of the ABJM matrix integral

Source: https://mathoverflow.net/questions/247155

The hyperbolic ratio in the ABJM localization integral is the square of a
Cauchy determinant. Exponentiating the two real eigenvalue coordinates
turns the hyperbolic kernel into the ordinary Cauchy kernel with row and
column factors. The rational variant comes from the same Cauchy identity
with a difference in the denominator. The bare oscillatory Gaussian
integral, damped in both sets of variables, has Abel limit `|k|^(-n)` at
nonzero level.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.S_mo_247155

noncomputable section

def pairProduct {K : Type*} [CommMonoid K] {n : ℕ} (a : Fin n → Fin n → K) : K :=
  ∏ i, ∏ j, if i < j then a i j else 1

def cauchyMatrix {K : Type*} [Field K] {n : ℕ} (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => (x i + y j)⁻¹)

def hyperbolicKernel (μ ν : ℝ) : ℝ := (2 * Real.cosh ((μ - ν) / 2))⁻¹

def hyperbolicRatio {n : ℕ} (μ ν : Fin n → ℝ) : ℝ :=
  (pairProduct (fun i j => 2 * Real.sinh ((μ j - μ i) / 2)) *
    pairProduct (fun i j => 2 * Real.sinh ((ν j - ν i) / 2)) /
    (∏ i, ∏ j, 2 * Real.cosh ((μ i - ν j) / 2))) ^ 2

def dampedOne (ε k : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-((ε : ℂ) - (k / (4 * Real.pi) : ℝ) * Complex.I) * (x : ℂ) ^ 2) /
    (2 * (Real.pi : ℂ))

def dampedGaussian (n : ℕ) (ε k : ℝ) : ℂ :=
  ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
    (∏ i, dampedOne ε k (p.1 i)) * ∏ j, dampedOne ε (-k) (p.2 j)

theorem main :
    (∀ (K : Type) [Field K] (n : ℕ) (x y : Fin n → K), (∀ i j, x i + y j ≠ 0) →
      (cauchyMatrix x y).det =
        pairProduct (fun i j => x j - x i) * pairProduct (fun i j => y j - y i) /
          (∏ i, ∏ j, (x i + y j))) ∧
    (∀ (n : ℕ) (μ ν : Fin n → ℝ),
      hyperbolicRatio μ ν = ((Matrix.of (fun i j => hyperbolicKernel (μ i) (ν j))).det) ^ 2) ∧
    (∀ μ ν : ℂ, Complex.sinh ((μ - (ν + (Real.pi : ℂ) * Complex.I)) / 2) =
      -Complex.I * Complex.cosh ((μ - ν) / 2)) ∧
    (∀ (n : ℕ) (ε k : ℝ), 0 < ε →
      dampedGaussian n ε k =
        ((((4 * Real.pi * Real.sqrt (ε ^ 2 + (k / (4 * Real.pi)) ^ 2))⁻¹) ^ n : ℝ) : ℂ)) ∧
    (∀ (n : ℕ) (k : ℝ), k ≠ 0 →
      Tendsto (fun ε => dampedGaussian n ε k) (𝓝[Set.Ioi 0] 0)
        (𝓝 (((|k|⁻¹) ^ n : ℝ) : ℂ))) := by
  sorry

end
end OMA.S_mo_247155
