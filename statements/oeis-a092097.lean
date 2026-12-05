import Mathlib

/-!
# A092097: Limit number of (m-n)-almost-primes in range [2^m..2^{m+1}-1].
Source: https://oeis.org/A092097
Credit: @H-o-n-z-o

Comment of Franklin T. Adams-Watters (Jun 20 2006) on that page: the value of m at which the
number of (m-n)-almost-primes in [2^m, 2^(m+1) - 1] reaches its limit is
floor(n/(log_2(3)-1)) + n - 1, namely 1, 4, 7, 9, 12, 15, 17, 20, 23, 26, 28, ...

Indexing. The listed values 1, 4, 7, 9, ... are the stabilization points for the terms
a(0), a(1), a(2), ... of A092097 (a(0) = 2 counts the m-almost-primes, a(1) = 5 the
(m-1)-almost-primes, ...): the count of m-almost-primes is 1 at m = 0 and 2 from m = 1 on,
the count of (m-1)-almost-primes is 0, 0, 2, 4, 5, 5, ... and is constant from m = 4 on, etc.
So the formula is read with its n equal to (our n) + 1, i.e. the n-th listed value
(1-based) belongs to the (m-(n-1))-almost-primes. Written for our n (the A092097 index,
offset 0) the conjectured stabilization point is floor((n+1)/(log_2(3)-1)) + n.

We state: from that point on the count is constant, and it is not yet constant one step
earlier (so this is exactly the value of m at which the limit is reached).
Here an r-almost-prime is a positive integer with exactly r prime factors counted with
multiplicity (bigomega = r, A001222), i.e. `ArithmeticFunction.cardFactors k = r`.
-/

namespace OMA.S_oeis_a092097

/-- The number of `k` with `2 ^ m ≤ k < 2 ^ (m + 1)` that are `(m - n)`-almost-primes,
i.e. with `Ω(k) = m - n` (written `Ω(k) + n = m`, so the count is `0` when `m < n`). -/
def c (m n : ℕ) : ℕ :=
  ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
    (fun k => ArithmeticFunction.cardFactors k + n = m)).card

theorem main :
    ∀ n M : ℕ, M = ⌊((n : ℝ) + 1) / (Real.logb 2 3 - 1)⌋₊ + n →
      (∀ m : ℕ, M ≤ m → c m n = c M n) ∧ c (M - 1) n ≠ c M n := by
  sorry

end OMA.S_oeis_a092097
