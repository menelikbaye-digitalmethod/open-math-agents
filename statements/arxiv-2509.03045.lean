import Mathlib

/-!
# Completion of squares for angular Boltzmann transport

Cyril Imbert, *Fisher information for solutions of the Boltzmann equation*,
the pointwise adjoint and square-completion identities in the proof of Proposition 14.
https://arxiv.org/abs/2509.03045

For tangent vectors at two points of the velocity sphere, the transport in one
direction is adjoint to the reverse transport. Completing the square rewrites
the integrand of the mixed carré du champ as a squared difference and a norm defect.
-/

namespace OMA.S_arxiv_2509_03045

open scoped RealInnerProductSpace

noncomputable def transport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (source target v : E) : E :=
  ⟪source, target⟫ • v - ⟪target, v⟫ • source

theorem main : ∀ (d : ℕ), 2 ≤ d →
    ∀ (p q x y : EuclideanSpace ℝ (Fin d)),
    ‖p‖ = 1 → ‖q‖ = 1 → ⟪p, x⟫ = 0 → ⟪q, y⟫ = 0 →
      ⟪x, transport q p y⟫ = ⟪transport p q x, y⟫ ∧
      ‖y‖ ^ 2 + ‖x‖ ^ 2 - 2 * ⟪x, transport q p y⟫ =
        ‖y - transport p q x‖ ^ 2 + ‖x‖ ^ 2 - ‖transport p q x‖ ^ 2 := by
  sorry

end OMA.S_arxiv_2509_03045
