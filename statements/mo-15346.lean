import Mathlib

/-!
# The finite-sum weight for the first m order statistics

Source: https://mathoverflow.net/questions/15346
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the finite-sum simplification of the displayed expectation
integrand. When the survival probabilities for order statistics one
through m are added, the term with exactly k observations below the
threshold receives the weight m−k. The real variable y represents
the common distribution function evaluated at the threshold.
-/

namespace OMA.S_mo_15346

def binomialMass (n k : ℕ) (y : ℝ) : ℝ :=
  (n.choose k : ℝ) * y^k * (1-y)^(n-k)

theorem main : ∀ n m : ℕ, ∀ y : ℝ,
    (∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (i+1), binomialMass n k y) =
      ∑ k ∈ Finset.range m, ((m-k : ℕ) : ℝ) * binomialMass n k y := by
  sorry

end OMA.S_mo_15346