import Mathlib

/-!
# Two-column conditioning

Rishad Shahmurov, *Endpoint Structure in Three-Dimensional Navier--Stokes*,
the Gram lower bound and strict threshold of Theorem 8.1.
https://arxiv.org/abs/2606.07875

The lower bound for the smallest Gram eigenvalue is written in its equivalent
quadratic form on the two-dimensional Euclidean domain. The strict threshold
also gives injectivity of the column map, or independence of its two columns.
-/

namespace OMA.S_arxiv_2606_07875

theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (S S₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] H) (ρ η : ℝ),
    0 < ρ → (∀ v, ρ * ‖v‖ ^ 2 ≤ ‖S₀ v‖ ^ 2) → ‖S - S₀‖ ≤ η →
    (∀ v, (max (Real.sqrt ρ - η) 0) ^ 2 * ‖v‖ ^ 2 ≤ ‖S v‖ ^ 2) ∧
    (η < Real.sqrt ρ → Function.Injective S) := by
  sorry

end OMA.S_arxiv_2606_07875
