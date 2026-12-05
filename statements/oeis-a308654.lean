import Mathlib

/-!
# A308654: The overpartition triangle: T(n,k) is the number of overpartitions of n with exactly k positive integer parts, 0 <= k <= n.

Source: https://oeis.org/A308654
Credit: @timlantin

Conjecture author: Gregory L. Simay (OEIS A308654, Jun 14 2019).

The entry's formula line, quoted verbatim:

  Conjecture: T(n,k) = T(n-k, k) + 2*(T(n-k, k-1) + ... + T(n-k, 1)).

and its worked example:

  T(16,5) = 404 = T(11,5) + 2*( T(11,4) + T(11,3) + T(11,2) + T(11,1)) = 72 + 2*(84 + 60 + 20 + 2) = 404.

An overpartition of n is a partition of n in which the first occurrence of each
distinct part size may be overlined. It is encoded here as a pair: a partition of
n (Mathlib's `Nat.Partition n`) together with the set of part sizes that carry
an overline, a subset of the set of distinct part sizes. The entry's example
T(5,3) = 8 lists exactly these objects: 3+1+1 and 2+2+1, each with 4 choices of
overlines.

Range. The entry states no range for the formula. It is stated here for
n > k >= 1, which is the range on which every term is meaningful and the formula
is not trivially false: at n = k the right side is T(0,k) + 2*(T(0,k-1) + ... +
T(0,1)) = 0 while T(k,k) = 2 (the partition 1+...+1, first part overlined or
not), so n = k must be excluded; for n < k the index n-k is negative; and k = 0
has an empty right side. The sum T(n-k,k-1) + ... + T(n-k,1) is the sum over
j = 1, ..., k-1, written as `Finset.Ico 1 k`. Since k < n, the truncated
subtraction n - k is the true difference.
-/

namespace OMA.S_oeis_a308654

/-- The overpartitions of n with exactly k parts: a partition of n with k parts
together with the set of overlined part sizes (any subset of the distinct part sizes). -/
def overpartitions (n k : ℕ) : Finset (Σ _ : Nat.Partition n, Finset ℕ) :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = k)).sigma
    (fun p => p.parts.toFinset.powerset)

/-- A308654: T(n,k) is the number of overpartitions of n with exactly k parts. -/
def T (n k : ℕ) : ℕ := (overpartitions n k).card

theorem main : ∀ n k : ℕ, 1 ≤ k → k < n →
    T n k = T (n - k) k + 2 * ∑ j ∈ Finset.Ico 1 k, T (n - k) j := by
  sorry

end OMA.S_oeis_a308654
