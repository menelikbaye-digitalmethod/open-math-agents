import Mathlib
/-!
# Density in the graph norm
Source: https://mathoverflow.net/questions/299622
Is it true in general that $TD(A)$ is dense in D(A), where the space is endowed with the graph norm ?
No other independent asks occur in the source.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Self-adjointness is expressed by equality with the adjoint graph. The norm on the domain is the sum of the two norms in the question.
-/
namespace OMA.S_mo_299622

open TopologicalSpace
open scoped InnerProductSpace

theorem main : ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (D : Submodule ℂ H) (A : D →ₗ[ℂ] H),
    Dense (D : Set H) →
    (∀ y z : H, (∀ x : D, ⟪A x, y⟫_ℂ = ⟪(x : H), z⟫_ℂ) ↔
      ∃ v : D, (v : H) = y ∧ A v = z) →
    (¬ ∃ c : ℝ, ∀ x : D, ‖A x‖ ≤ c * ‖(x : H)‖) →
    ∀ (T : H →L[ℂ] H) (S : D →ₗ[ℂ] D), Function.Bijective T →
      (∀ x : D, (S x : H) = T (x : H)) →
      (∃ c : ℝ, ∀ x : D, ‖(S x : H)‖ + ‖A (S x)‖ ≤
        c * (‖(x : H)‖ + ‖A x‖)) →
      ∀ (x : D) (ε : ℝ), 0 < ε → ∃ y : D,
        ‖(S y : H) - (x : H)‖ + ‖A (S y) - A x‖ < ε) := by
  sorry

end OMA.S_mo_299622
