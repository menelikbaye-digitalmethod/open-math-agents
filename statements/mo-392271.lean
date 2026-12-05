import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Eigenvalue estimates for kernel integral operator for Laplace kernel on unit-sphere in high-dimensions

Source: https://mathoverflow.net/questions/392271 (2021).
Credit: @yhay81

The question lets `d` be a large positive integer, `S_{d-1}` the unit sphere of `ℝ^d`, and
`K_γ(x, x') = exp(-‖x - x'‖^γ)` for `γ > 0`, and notes as a fact that `K_γ` is positive
semidefinite: `∑_{i,j} a_i a_j K_γ(x_i, x_j) ≥ 0` for all `x_1, …, x_n ∈ S_{d-1}` and
`a_1, …, a_n ∈ ℝ`. It then asks for eigenvalue estimates of the associated integral operator,
in particular for `γ = 1` and `γ = 2`.

Stated here: that side claim, in the form "for all sufficiently large `d` and every `γ > 0`,
`K_γ` is positive semidefinite on `S_{d-1}`". (Points of `ℝ^d` are `EuclideanSpace ℝ (Fin d)`,
`‖x - x'‖` is `dist x x'`, and `t ^ γ` is the real power.)

Not stated here: the eigenvalue estimates, which are the actual question, and the restriction
to `γ ∈ {1, 2}` that the asker is most interested in.
-/

namespace OMA.S_mo_392271

/-- For all large `d` and all `γ > 0`, the kernel `exp(-‖x - x'‖^γ)` is positive semidefinite on
the unit sphere of `ℝ^d`. -/
theorem main :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ γ : ℝ, 0 < γ →
      ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)), (∀ i, ‖x i‖ = 1) →
        ∀ a : Fin n → ℝ,
          0 ≤ ∑ i, ∑ j, a i * a j * Real.exp (-(dist (x i) (x j) ^ γ)) := by
  sorry

end OMA.S_mo_392271
