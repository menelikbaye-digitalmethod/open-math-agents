import Mathlib

/-!
# Maximizing a Gaussian quadratic form

Source: https://mathoverflow.net/questions/481920
Credit: @Aryan-Poonacha

Ask: Is it possible to determine $F^\star_n$ as a function of the dimension $n$?
Answer: in every positive dimension the supremum is the scalar Gaussian
expectation displayed in the question for dimension one. The objective below
uses the Sherman–Morrison formula displayed by the questioner. The exact value
also answers the conditional request for bounds.
I read the question on 2026-11-29 UTC. It displayed no answers or comments.
The dimension-independent answer and its argument are this submission’s own.
-/

namespace OMA.S_mo_481920

open MeasureTheory ProbabilityTheory

noncomputable def objective {n : ℕ} (u : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (X.mulVec u) ⬝ᵥ u -
    ∫ g : Fin n → ℝ, ((X.mulVec u) ⬝ᵥ g)^2 / (1 + (X.mulVec g) ⬝ᵥ g)
      ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))

theorem main :
    ∀ (n : ℕ) (u : Fin n → ℝ), u ⬝ᵥ u = 1 →
      sSup {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        X.PosDef ∧ X.trace = 1 ∧ v = objective u X} =
        ∫ z : ℝ, 1 / (1 + z^2) ∂(gaussianReal 0 1) := by
  sorry

end OMA.S_mo_481920
