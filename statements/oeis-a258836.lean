import Mathlib

/-!
# OEIS A258836: Ratios of practical numbers sandwiched between twin primes

Source: https://oeis.org/A258836
Credit: Sudharsan Rajendiran

A258836(n) (offset 1) is the least practical number `q` with `q - 1` and `q + 1` twin primes such
that `n = q' / q` for some practical number `q'` with `q' - 1` and `q' + 1` twin primes (such `q`
form A258838). Zhi-Wei Sun conjectured (Jun 15 2015) that a(n) exists for any `n > 0`, and moreover
that any positive rational number `r` can be written as `q' / q` with `q` and `q'` terms of
A258838. We state both claims as a conjunction; the rational `r = a / b` (with `a, b > 0`) equals
`q' / q` exactly when `a * q = b * q'`.

Conventions: a practical number is a positive integer `N` such that every `k` with `1 <= k <= N`
is a sum of distinct divisors of `N`. `q - 1` and `q + 1` twin prime means both are prime (then
`q >= 4`, so the natural-number subtraction is harmless).
-/

namespace OMA.S_oeis_a258836

/-- `N` is a practical number: `N > 0` and every `k` with `1 <= k <= N` is a sum of distinct
divisors of `N`. -/
def IsPractical (N : ℕ) : Prop :=
  0 < N ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ∃ s ⊆ N.divisors, ∑ d ∈ s, d = k

/-- `q` is a term of A258838: `q` is practical and `q - 1`, `q + 1` are both prime. -/
def IsSandwich (q : ℕ) : Prop :=
  IsPractical q ∧ (q - 1).Prime ∧ (q + 1).Prime

theorem main :
    (∀ n : ℕ, 0 < n → ∃ q q' : ℕ, IsSandwich q ∧ IsSandwich q' ∧ q' = n * q) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → ∃ q q' : ℕ, IsSandwich q ∧ IsSandwich q' ∧ a * q = b * q') := by
  sorry

end OMA.S_oeis_a258836
