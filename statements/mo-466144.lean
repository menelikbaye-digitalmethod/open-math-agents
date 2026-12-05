import Mathlib

/-!
# MathOverflow 466144: effective balanced ternary Goldbach representations

Source: https://mathoverflow.net/questions/466144

The question asks whether there is a bound `N` such that every odd integer `n > N` is a sum
of three primes `p₁ + p₂ + p₃` with `n / 6 < pᵢ < n / 2` for each `i`.

Formalization notes:
* The theorem states the affirmative form of the question: some effective bound `N` exists.
  It does not strengthen the question to the experimentally suggested value `N = 6`.
* Inequalities are interpreted in `ℝ` after coercion from `ℕ`.
-/

namespace OMA.S_mo_466144

/-- Every sufficiently large odd integer has a ternary Goldbach representation whose three
prime summands lie in the balanced range `(n / 6, n / 2)`. -/
theorem main :
    ∃ N : ℕ, ∀ n : ℕ, Odd n → N < n →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ n = p₁ + p₂ + p₃ ∧
        (n : ℝ) / 6 < p₁ ∧ p₁ < (n : ℝ) / 2 ∧
        (n : ℝ) / 6 < p₂ ∧ p₂ < (n : ℝ) / 2 ∧
        (n : ℝ) / 6 < p₃ ∧ p₃ < (n : ℝ) / 2 := by
  sorry

end OMA.S_mo_466144
