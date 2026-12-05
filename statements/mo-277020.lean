import Mathlib

/-!
# Expectation involving maximum of Gaussian variables

Source: https://mathoverflow.net/questions/277020

Let `X ~ N(0, I_d)` be a `d`-dimensional standard Gaussian random vector and let
`W_0, ..., W_{k-1} ∈ ℝ^d` (`k ≥ 1`) be fixed pairwise distinct vectors. Setting
`Y = max_i ⟪W_i, X⟫`, Stein's identity gives

`E[Y • X] = ∑_{j=0}^{k-1} P(∀ i ≠ j, ⟪W_i, X⟫ < ⟪W_j, X⟫) • W_j`.
-/

namespace OMA.S_mo_277020

/-- **MathOverflow #277020**: If `X ~ stdGaussian (EuclideanSpace ℝ (Fin d))` and
`W : Fin k → EuclideanSpace ℝ (Fin d)` (`1 ≤ k`) are pairwise distinct, then
`E[(max_i ⟪W_i, X⟫) • X] = ∑ j, P(∀ i ≠ j, ⟪W_i, X⟫ < ⟪W_j, X⟫) • W_j`. -/
theorem main :
    ∀ (d k : ℕ) (hk : 1 ≤ k) (W : Fin k → EuclideanSpace ℝ (Fin d)),
      Pairwise (fun i j => W i ≠ W j) →
      ∫ x, (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i => inner ℝ (W i) x)) • x
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∑ j : Fin k,
          ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).real
            {x | ∀ i : Fin k, i ≠ j → inner ℝ (W i) x < inner ℝ (W j) x}) • W j := by
  sorry

end OMA.S_mo_277020
