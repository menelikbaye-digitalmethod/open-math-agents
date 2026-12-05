import Mathlib

/-!
# OEIS A172125: every n starts a block of consecutive integers whose product minus 1 is prime

Source: https://oeis.org/A172125 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = smallest prime of the form n*(n+1)*(n+2)*...*(n+k-1) - 1, or zero if no such
prime exists (offset 1, data 5, 5, 2, 3, 29, 5, 503, 7, ...). For example a(1) = 5 because
1 - 1 = 0 and 1*2 - 1 = 1 are not prime, but 1*2*3 - 1 = 5 is.

Conjecture (Cheng Zhang, 2010): no term is zero.

Formalization notes:
* The block has k ≥ 1 factors n, n+1, ..., n+k-1, written as a product over `Finset.range k`.
* No term is zero means that for every n ≥ 1 some such product minus 1 is prime. The
  product is at least 1, so the natural-number subtraction is exact.
-/

namespace OMA.S_oeis_a172125

/-- The product n * (n+1) * ... * (n+k-1) of k consecutive integers starting at n. -/
def block (n k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

/-- No term of A172125 is zero: for every n ≥ 1 there is k ≥ 1 with block n k - 1 prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (block n k - 1).Prime := by
  sorry

end OMA.S_oeis_a172125
