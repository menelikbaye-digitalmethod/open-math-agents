import Mathlib

/-!
# A282059: Numbers k where there are 8 primes between 10*k and 10*k + 30.

Status: known result (claims of the entry's comment, Wolfram Hüttermann, Feb 05 2017).

Source: https://oeis.org/A282059

The comment of the entry (offset 1, data 1, 8879, 28472, 85571, ...) says: 8 primes are the maximum in such an
interval; Dickson's conjecture would indicate that there are infinitely many k; and it is easy to prove that
k = 21*m + r with r in {1, 17}. The first and the last claims are formalized in `main` (the second is only a
heuristic remark). The interval is open: the primes p with 10*k < p < 10*k + 30 (its endpoints are multiples of
10, so the closed interval has the same primes for k ≥ 1). The terms of the sequence are positive, so k ≥ 1 is
assumed throughout; for k = 0 the interval contains the 10 primes below 30.
-/

namespace OMA.S_oeis_a282059

/-- The number of primes p with 10*k < p < 10*k + 30. -/
def primesBetween (k : ℕ) : ℕ :=
  ((Finset.Ioo (10 * k) (10 * k + 30)).filter Nat.Prime).card

/-- At most 8 primes lie in each such interval, and when there are 8 of them, k ≡ 1 or 17 (mod 21). -/
theorem main :
    (∀ k : ℕ, 1 ≤ k → primesBetween k ≤ 8) ∧
    (∀ k : ℕ, 1 ≤ k → primesBetween k = 8 → k % 21 = 1 ∨ k % 21 = 17) := by
  sorry

end OMA.S_oeis_a282059
