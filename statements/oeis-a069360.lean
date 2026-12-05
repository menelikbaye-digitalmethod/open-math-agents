import Mathlib

/-!
# A069360: Number of prime pairs (p,q), p <= q, such that (p+q)/2 = 2*n.

Source: https://oeis.org/A069360
Credit: @trnorga

The OEIS name defines `a n` as the number of prime pairs `p <= q` with
`(p + q) / 2 = 2 * n`, i.e. with `p + q = 4 * n`; the entry's formula section
gives the equivalent count `#{k | 2*n-k and 2*n+k are prime, 1 <= k <= 2*n}`,
which counts the same pairs. The offset is 1.

The conjecture stated is the comment of the entry: the Goldbach conjecture,
if true, would imply `a n > 0` for every `n >= 1`.
-/

namespace OMA.S_oeis_a069360

/-- The number of pairs of primes `p <= q` whose average is `2 * n`,
that is, with `p + q = 4 * n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (4 * n + 1)).product (Finset.range (4 * n + 1))).filter
    (fun pq : ℕ × ℕ => pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 = 4 * n) |>.card

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a069360
