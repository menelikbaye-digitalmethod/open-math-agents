import Mathlib

/-!
# A340530: row n has length A000070(n-1) and every column k is A006218

Source: https://oeis.org/A340530

Name (from the entry): Irregular triangle read by rows T(n,k) in which row n has length
A000070(n-1) and every column k is A006218, (n >= 1, k >= 1).

Formula (from the entry): T(n,k) = A006218(A176206(n,k)), assuming A176206 has offset 1.

Conjecture (from the comments of the entry, Omar E. Pol, Jan 10 2021):
The sum of row n equals A284870(n), the total number of parts in all partitions of all
positive integers <= n. It is conjectured that this property is due to the correspondence
between divisors and partitions. For more information see A336811.

Formalization notes.
* Offset 1: rows n >= 1. A176206 (Alford Arnold, Apr 11 2010) is the irregular triangle whose
  row n is the nonincreasing list in which the value n - k is repeated A000041(k) times, for
  k = 0, 1, ..., n - 1 (its comment: Row n contains a decreasing sequence where n-k is repeated
  A000041(k) times, k = 0..n-1). Its row length is A000070(n-1) = A000041(0) + ... + A000041(n-1).
  This is `rowA176206 n`, a list whose (k-1)-th list entry is A176206(n,k).
* A000041(k), the number of partitions of k, is `p k`, the cardinality of `Nat.Partition k`.
* A006218(m) = Sum_{i=1..m} d(i), where d(i) is the number of divisors of i. This is `A006218`.
* Row n of A340530 is `row n`, the list A006218(A176206(n,k)) for k = 1, ..., A000070(n-1);
  `T n k` is its k-th term (k >= 1). The data 1; 3, 1; 5, 3, 1, 1; 8, 5, 3, 3, 1, 1, 1; ... are
  reproduced by these definitions.
* A284870(n) is taken exactly as the conjecture describes it: the total number of parts in all
  partitions of all positive integers N <= n. This is `A284870`.
* First sentence: for every n >= 1, the sum of row n equals A284870(n).
* Second sentence: the correspondence between divisors and partitions is made precise as
  follows (cf. the comments of A176206, A336811 and A284870, which state it in these terms).
  The entry T(n,k) = A006218(r), r = A176206(n,k), counts the divisors of the numbers
  1, 2, ..., r. The correspondence asserts that, as multisets, the divisors of the numbers
  1, ..., r, collected over all entries r of row n of A176206, are exactly the parts of all
  partitions of all positive integers N <= n (each part counted with its multiplicity in every
  partition). Taking cardinalities of both multisets gives the first sentence, which is how
  the row sum property is due to this correspondence. Both statements are asserted, for every
  n >= 1.
-/

namespace OMA.S_oeis_a340530

/-- A000041: the number of partitions of k. -/
def p (k : ℕ) : ℕ := Fintype.card (Nat.Partition k)

/-- A006218(m) = Sum_{i=1..m} d(i). -/
def A006218 (m : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 m, (Nat.divisors i).card

/-- Row n of A176206: the value n - k repeated A000041(k) times, for k = 0, 1, ..., n - 1. -/
def rowA176206 (n : ℕ) : List ℕ :=
  (List.range n).flatMap (fun k => List.replicate (p k) (n - k))

/-- Row n of A340530: T(n,k) = A006218(A176206(n,k)). -/
def row (n : ℕ) : List ℕ := (rowA176206 n).map A006218

/-- T(n,k), for n >= 1 and 1 <= k <= A000070(n-1). -/
def T (n k : ℕ) : ℕ := (row n).getD (k - 1) 0

/-- A284870(n): the total number of parts in all partitions of all positive integers <= n. -/
def A284870 (n : ℕ) : ℕ :=
  ∑ N ∈ Finset.Icc 1 n, ∑ q : Nat.Partition N, q.parts.card

/-- The multiset of the divisors of the numbers 1, ..., r. -/
def divisorsUpTo (r : ℕ) : Multiset ℕ := ∑ i ∈ Finset.Icc 1 r, (Nat.divisors i).val

/-- The multiset of all parts of all partitions of all positive integers <= n. -/
def allParts (n : ℕ) : Multiset ℕ :=
  ∑ N ∈ Finset.Icc 1 n, ∑ q : Nat.Partition N, q.parts

theorem main : ∀ n : ℕ, 1 ≤ n →
    (row n).sum = A284870 n ∧
    ((rowA176206 n).map divisorsUpTo).sum = allParts n := by
  sorry

end OMA.S_oeis_a340530
