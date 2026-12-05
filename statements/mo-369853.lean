import Mathlib

/-!
# Are there differently normalized forms of the dual of the Turan-Kubilius innequality?

Source: https://mathoverflow.net/questions/369853

For bounded coefficients the normalized mean absolute discrepancy is at
most twice the coefficient bound times the proportion of primes, uniformly
in the summation length. An explicit logarithmic bound follows.
-/

namespace OMA.S_mo_369853

open scoped BigOperators

theorem main :
    ∀ (a : ℕ → ℂ) (M : ℝ), 0 ≤ M → (∀ n, ‖a n‖ ≤ M) →
      ∀ x Q : ℕ, 0 < x → 1 < Q →
        let err := (∑ p ∈ Q.primesLE,
          ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k) -
            (1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖) / (Q : ℝ)
        err ≤ 2 * M * ((Nat.primeCounting Q : ℝ) / Q) ∧
          err ≤ 2 * M * (Real.log 4 / Real.log (Real.sqrt Q) + Real.sqrt Q / Q) := by
  sorry

end OMA.S_mo_369853
