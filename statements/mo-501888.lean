import Mathlib

/-!
# How to solve Diophantine equations with deleted digits

Source: https://mathoverflow.net/questions/501888
Credit: @JeremyDevs

Question (MathOverflow 501888, 2025). Let `n, N` be two positive integers. How can we find some
`a_i ∈ {0, 4}`, `1 ≤ i ≤ N`, such that `5^N - 1 = n^2 (∑_{i=1}^{N} a_i 5^{N-i})`? The asker
guesses that the only possible solution is `n = 1` and `a_i = 4` for all `1 ≤ i ≤ N`; in other
words, if `n ≠ 1` then the equation has no solution with `a_i ∈ {0, 4}`.

`main` states the guess: every solution has `n = 1` and `a_i = 4` for all `1 ≤ i ≤ N`.

Conventions:
* The digits are a function `a : ℕ → ℕ` of which only the values at `1, …, N` matter; the
  equation is stated in `ℕ` (there `5^N - 1` is an ordinary subtraction as `5^N ≥ 1`).
-/

namespace OMA.S_mo_501888

/-- If `5^N - 1 = n^2 ∑_{i=1}^N a_i 5^{N-i}` with `a_i ∈ {0,4}` then `n = 1` and all `a_i = 4`. -/
theorem main : ∀ (N n : ℕ) (a : ℕ → ℕ), 0 < N → 0 < n →
    (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) →
    n = 1 ∧ ∀ i ∈ Finset.Icc 1 N, a i = 4 := by
  sorry

end OMA.S_mo_501888
