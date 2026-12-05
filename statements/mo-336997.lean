import Mathlib

/-!
# Decay of eigenfunctions for Laplacian

Source: https://mathoverflow.net/questions/336997

The question considers the discrete second derivative operator with Dirichlet boundary conditions
on `ℂ^n`, mapping `v` to `(D₂ v)_i = v_{i - 1} - 2 v_i + v_{i + 1}` with `v_{-1} = v_n = 0`.
It asks for a proof directly from the matrix (without using explicit trigonometric
eigenfunctions) that any unit eigenvector `v` for the largest eigenvalue `λ₁` satisfies
`‖v_0‖ ≤ C * n ^ (-3/2)` for an absolute constant `C > 0`.
-/

namespace OMA.S_mo_336997

/-- The discrete second derivative operator with Dirichlet boundary conditions on `Fin n → ℂ`,
mapping `v` to `i ↦ v (i - 1) - 2 * v i + v (i + 1)` with `v (-1) = v n = 0`. -/
def dirichletSecondDeriv (n : ℕ) (v : Fin n → ℂ) (i : Fin n) : ℂ :=
  (if _ : 0 < (i : ℕ) then v ⟨(i : ℕ) - 1, by omega⟩ else 0) - 2 * v i +
    (if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else 0)

/-- Every unit eigenvector of the largest eigenvalue of the discrete Dirichlet second derivative
on `ℂ^n` satisfies `‖v_0‖ ≤ C * n ^ (-3/2)` for an absolute constant `C > 0`. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 0 < n) (lam : ℝ) (v : Fin n → ℂ),
        (∑ i : Fin n, ‖v i‖ ^ 2 = 1) →
        dirichletSecondDeriv n v = (lam : ℂ) • v →
        (∀ (μ : ℝ) (w : Fin n → ℂ), w ≠ 0 →
          dirichletSecondDeriv n w = (μ : ℂ) • w → μ ≤ lam) →
        ‖v ⟨0, hn⟩‖ ≤ C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  sorry

end OMA.S_mo_336997
