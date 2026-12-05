import Mathlib

/-!
# A340492: a(n) = A000041(n) * A000070(n-1), n >= 1.

Source: https://oeis.org/A340492

Conjecture: a(n) is the size of a table of correspondence between the divisors of certain numbers and the partitions of n.

Conventions: offset 1. Partition counts come from a fuel-bounded recurrence on part size.
-/

namespace OMA.S_oeis_a340492

/-- Partitions of m into parts of size at most k, with fuel f. -/
def pFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => if m = 0 then 1 else 0
  | f + 1, 0, m => if m = 0 then 1 else 0
  | f + 1, k + 1, m =>
    pFuel f k m + (if k + 1 ≤ m then pFuel f (k + 1) (m - (k + 1)) else 0)

/-- A000041(n): the number of partitions of n. -/
def A000041 (n : ℕ) : ℕ := pFuel (2 * n) n n

/-- a(n) = A000041(n) * A000070(n-1). -/
def a (n : ℕ) : ℕ := A000041 n * ∑ k ∈ Finset.range n, A000041 k

/-- For n >= 1, a(n) = p(n) * sum_{k<n} p(k). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = A000041 n * ∑ k ∈ Finset.range n, A000041 k := by
  sorry

end OMA.S_oeis_a340492
