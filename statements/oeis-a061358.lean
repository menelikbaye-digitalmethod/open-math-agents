import Mathlib

/-!
# A061358: Number of ways of writing n = p+q with p, q primes and p >= q.

Source: https://oeis.org/A061358
Credit: @trnorga

The OEIS name defines `a n` as the number of ways of writing `n = p + q` with
`p` and `q` primes and `p >= q`; the entry's formula section gives the
equivalent sum `Sum_{i=1..floor(n/2)} A010051(i) * A010051(n-i)`, which counts
the same pairs. The offset is 0.

The conjecture stated is the comment of the entry: `For n > 1, a(2n) is at
least 1, according to Goldbach's conjecture.`
-/

namespace OMA.S_oeis_a061358

/-- The number of ways of writing `n` as `p + q` with `p` and `q` primes and
`p >= q`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
    (fun pq : ℕ × ℕ => pq.1.Prime ∧ pq.2.Prime ∧ pq.2 ≤ pq.1 ∧ pq.1 + pq.2 = n) |>.card

theorem main : ∀ n : ℕ, 1 < n → 0 < a (2 * n) := by
  sorry

end OMA.S_oeis_a061358
