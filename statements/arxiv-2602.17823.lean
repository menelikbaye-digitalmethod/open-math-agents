import Mathlib

/-!
# The gradient constraint bounds the cost-adjusted gain from a jump

Peter Bank and Filippo de Feo, *Duality methods in stochastic optimal control*,
Section 3, jump estimate in the proof of Theorem 3.1.
https://arxiv.org/abs/2602.17823

At a fixed intervention time, the singular Hamiltonian constraint bounds the
directional derivative by the cost rate in every admissible unit direction.
Integrating along a jump yields the exact cost-adjusted gain and proves that
this gain is nonpositive for every admissible jump size.
-/

namespace OMA.S_arxiv_2602_17823

abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ (n : ℕ) (K : Set (State n)) (c h : State n → ℝ)
    (D : State n → State n →L[ℝ] ℝ),
    IsCompact K → (∀ κ ∈ K, ‖κ‖ = 1) → ContinuousOn c K →
    (∀ κ ∈ K, 0 ≤ c κ) →
    Continuous D → (∀ y, HasFDerivAt h (D y) y) →
    (∀ y κ, κ ∈ K → D y κ ≤ c κ) →
    ∀ (x κ : State n) (r : ℝ), κ ∈ K → 0 ≤ r →
    h (x + r • κ) - h x - r * c κ =
      (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ)) ∧
    (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ)) ≤ 0 := by
  sorry

end OMA.S_arxiv_2602_17823
