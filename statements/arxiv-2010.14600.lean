import Mathlib

/-!
# The continuous reduced optimality condition

Harbir Antil, Andrei Drăgănescu, and Kiefer Green,
*A Note on Multigrid Preconditioning for Fractional PDE-Constrained Optimization Problems*,
Section 2.1, equations (4) and (5).
https://arxiv.org/abs/2010.14600

For the bounded control-to-state operator K on the real state Hilbert space,
the reduced tracking objective with positive quadratic regularization has a
unique minimizer. A control minimizes the objective exactly when it satisfies
the reduced Hessian equation. This holds for any bounded K, in particular the
operator on L² used in Section 2.1.
-/

namespace OMA.S_arxiv_2010_14600

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def cost (K : E →L[ℝ] E) (u : E) (β : ℝ) (z : E) : ℝ :=
  ‖K z - u‖ ^ 2 / 2 + β * ‖z‖ ^ 2 / 2

noncomputable def hessian (K : E →L[ℝ] E) (β : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint K).comp K + β • ContinuousLinearMap.id ℝ E

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : E →L[ℝ] E) (u : E) (β : ℝ), 0 < β →
    (∃! z, ∀ w, cost K u β z ≤ cost K u β w) ∧
    (∀ z, (∀ w, cost K u β z ≤ cost K u β w) ↔
      hessian K β z = ContinuousLinearMap.adjoint K u) := by
  sorry

end OMA.S_arxiv_2010_14600
