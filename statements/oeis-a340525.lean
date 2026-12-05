import Mathlib

/-!
# A340525: the sum of row n is the total number of parts in all partitions of n

Source: https://oeis.org/A340525
Credit: @ivillar

Status: open conjecture (Omar E. Pol, Jan 10 2021), as listed in the entry.

A340525 (offset 1, Omar E. Pol, Jan 10 2021): triangle read by rows:
T(n,k) = A006218(n-k+1)*A002865(k-1), 1 <= k <= n; rows 1; 3, 0; 5, 0, 1; 8, 0, 3, 1; ...

Comment of the entry: Conjecture: the sum of row n equals A006128(n), the total number of parts in
all partitions of n.

Definitions used (from the names of the entries):
* A006218(m) = Sum_{k=1..m} d(k), where d(k) is the number of divisors of k (A000005);
* A002865(j) is the number of partitions of j that do not contain 1 as a part (A002865(0) = 1,
  the empty partition);
* A006128(n) is the total number of parts in all partitions of n.

Formalization notes:
* Partitions of j are `Nat.Partition j` (multisets of positive parts summing to j).
* Row n is T(n, 1), ..., T(n, n), so its sum is Sum_{k=1..n} T(n, k); `main` states that it equals
  A006128(n) for every n >= 1 (the offset is 1).
-/

namespace OMA.S_oeis_a340525

/-- A006218(m) = Sum_{k=1..m} d(k). -/
def A006218 (m : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 m, (Nat.divisors k).card

/-- A002865(j): the number of partitions of j that do not contain 1 as a part. -/
def A002865 (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition j)).filter (fun p => 1 ∉ p.parts)).card

/-- A006128(n): the total number of parts in all partitions of n. -/
def A006128 (n : ℕ) : ℕ := ∑ p : Nat.Partition n, Multiset.card p.parts

/-- T(n, k) = A006218(n - k + 1) * A002865(k - 1). -/
def T (n k : ℕ) : ℕ := A006218 (n - k + 1) * A002865 (k - 1)

/-- Pol's conjecture: for n >= 1, Sum_{k=1..n} T(n, k) = A006128(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, T n k = A006128 n := by
  sorry

end OMA.S_oeis_a340525
