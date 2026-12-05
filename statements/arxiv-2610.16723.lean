import Mathlib

/-!
# The matrix algebra of an orthogonal Cauchy-like transform

Source: https://arxiv.org/abs/2610.16723

Dario Fasino, Davide Furchì, Valerio Loi, and Stefano Serra-Capizzano,
*Matrix Algebras with Orthogonal Cauchy-Like Transforms and Toeplitz
Approximation: A Negative Result*, Corollary 2.3 (v1). The real matrices
are viewed over the complex numbers. The normalization in (6) is written
as `Cᵀ *ᵥ (fun i => v i ^ 2) = 1` with pointwise one on the right.
-/

namespace OMA.S_arxiv_2610_16723

open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def cauchy {n : ℕ} (x y : Fin n → ℂ) : Mat n :=
  fun i j => (x i - y j)⁻¹

noncomputable def transform {n : ℕ} (x y v w : Fin n → ℂ) : Mat n :=
  diagonal v * cauchy x y * diagonal w

theorem main : ∀ (n : ℕ) (x y v w : Fin n → ℂ) (A : Mat n),
    (∀ i j, x i ≠ y j) → (∀ j, w j ≠ 0) →
    let C := cauchy x y
    let K := transform x y v w
    Kᵀ * K = 1 → K * Kᵀ = 1 →
    Cᵀ *ᵥ (fun i => v i ^ 2) = (fun _ => 1) →
    let z := A *ᵥ v
    let lam := Cᵀ *ᵥ (fun i => v i * z i)
    ((∃ μ : Fin n → ℂ, A = K * diagonal μ * Kᵀ) ↔
      diagonal x * A - A * diagonal x = vecMulVec v z - vecMulVec z v) ∧
    (∀ μ : Fin n → ℂ, A = K * diagonal μ * Kᵀ → μ = lam) := by sorry

end OMA.S_arxiv_2610_16723
