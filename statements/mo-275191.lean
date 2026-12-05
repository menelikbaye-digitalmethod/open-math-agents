import Mathlib

/-!
# Number of prime factors in a very short interval

Source: https://mathoverflow.net/questions/275191/number-of-prime-factors-in-a-very-short-interval
Credit: @nikcron

The question asks for a little-o bound on the minimum number of distinct prime factors
in every sufficiently far-out interval. It suffices to find a single fixed exponent `k ≥ 3`
because for large `x` the intervals only grow when `k` increases.
-/

namespace OMA.S_mo_275191

theorem main :
    ∃ k : ℕ, 3 ≤ k ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
        ∃ n : ℕ, (n : ℝ) ∈ Set.Icc x (x + Real.log x ^ k) ∧
          (n.primeFactors.card : ℝ) ≤ ε * (Real.log x / Real.log (Real.log x)) := by
  sorry

end OMA.S_mo_275191
