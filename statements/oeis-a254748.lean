import Mathlib

/-!
# A254748: numbers without superdivisors

Source: https://oeis.org/A254748
Credit: @trnorga

A divisor `k` of `n` is a superdivisor of `n` when `n/k + n` divides all three of
`(n/k)^(n/k) + n`, `(n/k)^n + n/k` and `n^(n/k) + n/k` (see A247477); the numbers of A254748 are
those with no superdivisor at all, i.e. `A247477(n) = 0`. The three divisibility conditions below
are the ones in the entry's EXAMPLE and PARI code (equivalently `d^(n/d) ≡ -n`, `d^n ≡ -d` and
`n^d ≡ -d` modulo `d + n` for `d = n/k`).

The entry records two conjectures. `main` is the first, sharper one:

  Conjecture: Perfect numbers (A000396) are zerosuperdivisor numbers.

(the second, that the averages of twin prime pairs, A014574, are zerosuperdivisor numbers, is not
stated here). A number is perfect when `n > 1` and `n` is the sum of its proper divisors, the OEIS
definition; no parity is assumed, so an odd perfect number would be covered too.

Checked against the b-file: this definition reproduces the first 728 terms (every entry at most
2000, the next entry being 2004), and `6, 28, 496, 8128` — the perfect numbers in that range — are
zerodivisor numbers.
-/

namespace OMA.S_oeis_a254748

/-- `k` is a superdivisor of `n`: `n/k + n` divides `(n/k)^(n/k) + n`, `(n/k)^n + n/k` and
`n^(n/k) + n/k`. -/
def IsSuperdivisor (n k : ℕ) : Prop :=
  (n / k + n) ∣ (n / k) ^ (n / k) + n ∧ (n / k + n) ∣ (n / k) ^ n + n / k ∧
    (n / k + n) ∣ n ^ (n / k) + n / k

/-- A254748: `n` has no superdivisor, i.e. `A247477(n) = 0`. -/
def IsZeroSuperdivisor (n : ℕ) : Prop := ∀ k ∈ n.divisors, ¬ IsSuperdivisor n k

/-- `n` is perfect (A000396): `n > 1` and the sum of its proper divisors is `n`. -/
def IsPerfect (n : ℕ) : Prop := 1 < n ∧ n.properDivisors.sum (fun d => d) = n

/-- Conjecture of A254748: every perfect number is a zerosuperdivisor number. -/
theorem main : ∀ n : ℕ, IsPerfect n → IsZeroSuperdivisor n := by
  sorry

end OMA.S_oeis_a254748
