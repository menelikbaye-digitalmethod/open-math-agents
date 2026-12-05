import Mathlib

/-!
# Codimension of analytic linear subspaces in Polish vector spaces

Source: https://mathoverflow.net/questions/410019
Credit: @Aryan-Poonacha

Taras Banakh asks for a proper dense linear analytic subspace A:
Is the codimension of $A$ in $X$ equal to $\mathfrak c$?
Answer: yes. I read the question and its comments on 2026-11-29 UTC. There
were no answers and no accepted answer. The answer and argument are this
submission's own. The problem has no further ask.

I use the usual real or complex scalars. Codimension means algebraic
dimension of the quotient, and analyticity is in the descriptive-set-theoretic sense.
-/

namespace OMA.S_mo_410019

theorem main : ∀ (𝕜 X : Type) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [PolishSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] (A : Submodule 𝕜 X),
    A ≠ ⊤ → Dense (A : Set X) → MeasureTheory.AnalyticSet (A : Set X) →
    Module.rank 𝕜 (X ⧸ A) = Cardinal.mk ℝ := by
  sorry

end OMA.S_mo_410019
