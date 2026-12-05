import Mathlib

/-!
# OEIS A269043: sums prime(n+k) + prime(n-k) taken twice

Source: https://oeis.org/A269043 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the number of distinct values that can be expressed as
prime(n+k) + prime(n-k) in at least 2 different ways (offset 1).

Conjecture (in the entry): a(n) > 0 for n > 3.

Formalization notes:
* prime(i) is the i-th prime with prime(1) = 2, i.e. `Nat.nth Nat.Prime (i - 1)`.
* As in the entry's example for n = 13 and its data, k runs over 1 ≤ k ≤ n - 1
  (so that n - k ≥ 1). Two different ways are two different values of k.
* a(n) > 0 means two distinct such k give the same value.
-/

namespace OMA.S_oeis_a269043

/-- prime(i), the i-th prime, with prime(1) = 2. -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- For every n > 3, prime(n+k) + prime(n-k) takes some value for two
different k with 1 ≤ k ≤ n - 1. -/
theorem main :
    ∀ n : ℕ, 3 < n →
      ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧
        prime (n + k) + prime (n - k) = prime (n + l) + prime (n - l) := by
  sorry

end OMA.S_oeis_a269043
