import Mathlib

/-!
# Evaluation of Gaussian multivariable integral

Source: https://mathoverflow.net/questions/423852
Credit: @Alex

The question asks to evaluate the 2-dimensional Gaussian polynomial integral

  ∫_{x ∈ ℝ²} (xᵀ F x)^n exp(-xᵀ G x + xᵀ h) dx

where `x, h ∈ ℝ²` and `F, G` are `2 × 2` real matrices (with `G` positive definite
for convergence, and `F` symmetric without loss of generality since
`xᵀ F x = xᵀ ((F + Fᵀ) / 2) x`).

What is stated:
1. For any `2 × 2` positive-definite real matrix `G` (`G.PosDef`) and symmetric
   real matrix `F` (`F.IsSymm`), there exists a real `2 × 2` matrix `P` and a vector
   `λ : Fin 2 → ℝ` simultaneously diagonalizing `G` and `F`:
   `Pᵀ * G * P = 1` and `Pᵀ * F * P = Matrix.diagonal λ`.
2. For any such simultaneous diagonalization `(P, λ)`, any `h : Fin 2 → ℝ`, and any
   `n : ℕ`, the integral admits the exact closed-form evaluation
   `(1 / √(det G)) * ∑ k ∈ Finset.range (n + 1), (n.choose k) * (λ 0)^k * (λ 1)^(n - k) * M k (c 0) * M (n - k) (c 1)`
   where `c = Pᵀ *ᵥ h` and `M m t = gaussianMomentEven m t` is the closed-form
   1D shifted Gaussian even moment `∫ u, u^(2*m) * exp(-u^2 + t * u)`.
-/

namespace OMA.S_mo_423852

/-- Closed-form expression for the 1D shifted Gaussian even moment
`∫ u : ℝ, u ^ (2 * m) * Real.exp (-u ^ 2 + c * u)`. -/
noncomputable def gaussianMomentEven (m : ℕ) (c : ℝ) : ℝ :=
  Real.sqrt Real.pi * Real.exp (c ^ 2 / 4) *
    ∑ j ∈ Finset.range (m + 1),
      ((2 * m).choose (2 * j) : ℝ) *
        (∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ j *
        (c / 2) ^ (2 * (m - j))

/-- Simultaneous diagonalization of a `2 × 2` real positive-definite matrix `G` and
symmetric matrix `F`, together with the exact closed-form evaluation of the
2D Gaussian integral `∫ x, (xᵀ F x)^n exp(-xᵀ G x + xᵀ h)`. -/
theorem main :
    ∀ (G F : Matrix (Fin 2) (Fin 2) ℝ),
      G.PosDef →
      F.IsSymm →
      (∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
        P.transpose * G * P = 1 ∧ P.transpose * F * P = Matrix.diagonal lam) ∧
      (∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (lam h : Fin 2 → ℝ) (n : ℕ),
        P.transpose * G * P = 1 →
        P.transpose * F * P = Matrix.diagonal lam →
        ∫ x : Fin 2 → ℝ,
            (dotProduct x (F.mulVec x)) ^ n *
              Real.exp (-dotProduct x (G.mulVec x) + dotProduct x h) =
          (1 / Real.sqrt G.det) *
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (lam 0) ^ k * (lam 1) ^ (n - k) *
                gaussianMomentEven k ((P.transpose.mulVec h) 0) *
                gaussianMomentEven (n - k) ((P.transpose.mulVec h) 1)) := by
  sorry

end OMA.S_mo_423852
