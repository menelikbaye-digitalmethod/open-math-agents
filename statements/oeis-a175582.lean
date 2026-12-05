import Mathlib

/-!
# A175582: a(n) = sigma(n-th Zumkeller number)/2

Source: https://oeis.org/A175582
Credit: @marcusbuffett

Entry (offset 1): a(n) = sigma(n-th Zumkeller number)/2, i.e. a(n) = A000203(A083207(n))/2.
Data: 6, 14, 21, 30, 28, 36, 45, 48, 62, 60, ...

Conjecture (Ivan N. Ianakiev, Oct 17 2019): Any 4 consecutive terms include at least one
Zumkeller number (verified for the first 10^5 terms).

The same conjecture is Conjecture 2 of the companion entry https://oeis.org/A083207; the
definitions below follow the formalization of that entry.

Reading of the source:
* A positive integer `n` is Zumkeller (a term of A083207) if its set of divisors splits into two
  disjoint parts with equal sums, i.e. some subset `S` of the divisors has the same sum as its
  complement in the divisors. The terms are 6, 12, 20, 24, 28, ...
* The n-th Zumkeller number is `Nat.nth IsZumkeller (n - 1)` (offset 1). For a Zumkeller number
  `k`, `sigma(k)` is even, so `sigma(k)/2` is exact.
* "Any 4 consecutive terms" are `a n, a (n + 1), a (n + 2), a (n + 3)` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a175582

/-- `n` is a Zumkeller number: `n > 0` and the divisors of `n` can be partitioned into two
disjoint sets with equal sum. -/
def IsZumkeller (n : ℕ) : Prop :=
  0 < n ∧ ∃ S ⊆ n.divisors, ∑ d ∈ S, d = ∑ d ∈ n.divisors \ S, d

/-- A175582(n) = sigma(A083207(n))/2, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 (Nat.nth IsZumkeller (n - 1)) / 2

/-- Ianakiev's conjecture: any 4 consecutive terms include at least one Zumkeller number. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ j, n ≤ j ∧ j < n + 4 ∧ IsZumkeller (a j) := by
  sorry

end OMA.S_oeis_a175582
