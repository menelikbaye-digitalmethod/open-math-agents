import Mathlib

/-!
# A388724: Triangle read by rows where T(n,k) is the number of strictly superdiagonal reversed integer partitions of n with maximum k.

Source: https://oeis.org/A388724
Credit: @xor2k

Gus Wiseman (Sep 24 2025; the unsigned line of the author in the formula section of A388724):
  Conjecture: Column sums are A000245.

Conventions:
* Comment of the entry: a sequence (y_1, ..., y_k) is strictly superdiagonal iff y_i > i for all
  i = 1..k. With the 0-based indexing of Lean lists this reads i + 1 < l[i].
* A reversed integer partition of n is a weakly increasing list of positive integers with sum n.
  Maximum k means that k occurs in the list and no entry exceeds k; the empty partition has no
  maximum, so T(0,0) = 0 as in the DATA (the Mathematica program of the entry does the same).
* T(n,k) is defined by this, the name of the entry (offset 0, 0 ≤ k ≤ n; T(n,k) = 0 for k > n).
* The column sum of column k is the sum of T(n,k) over all n ≥ 0. It is a finite sum (a list
  counted in column k has fewer than k entries, each at most k, so T(n,k) = 0 for n ≥ k^2); it is
  written as the infinite sum over ℕ of the natural numbers T(n,k).
* A000245 is defined by its own name, a(n) = 3*(2*n)!/((n+2)!*(n-1)!), offset 0, with a(0) = 0
  as in its DATA and its PARI program (1/(-1)! is read as 0).
* REVIEW FLAG (index shift): the columns are numbered from k = 0 and the column sums are
  0, 0, 1, 3, 9, 28, 90, ..., while A000245 (offset 0) is 0, 1, 3, 9, 28, 90, ... So the
  sentence holds with a shift by one: column k sums to A000245(k-1) for every k ≥ 1 (column 0
  is empty and sums to 0). This is the reading stated here; with equal indices the sentence
  is false already for k = 1.

Numerical check: a Python copy of the definition of T gives the rows n = 0..11,
0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, ...;
compared with DATA: identical for the first 78 terms (all terms of the entry). The definition of
A000245 gives 0, 1, 3, 9, 28, 90, 297, 1001, 3432, 11934, ...; compared with DATA: identical for
the first 28 terms (all terms of the entry). Column sums for k = 1..9 computed by brute force:
0, 1, 3, 9, 28, 90, 297, 1001, 3432.
-/

namespace OMA.S_oeis_a388724

/-- A sequence (y_1, ..., y_m) is strictly superdiagonal iff y_i > i for all i (1-based);
for a list with 0-based indices: i + 1 < l[i]. -/
def StrictlySuperdiagonal (l : List ℕ) : Prop :=
  ∀ (i : ℕ) (h : i < l.length), i + 1 < l[i]

/-- Reversed integer partitions of n: weakly increasing lists of positive integers with sum n. -/
def IsReversedPartition (n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n

/-- A388724: T(n,k) is the number of strictly superdiagonal reversed integer partitions of n
with maximum k. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | IsReversedPartition n l ∧ StrictlySuperdiagonal l ∧
    k ∈ l ∧ ∀ x ∈ l, x ≤ k}

/-- A000245 (offset 0): a(n) = 3*(2*n)!/((n+2)!*(n-1)!), a(0) = 0. -/
def A000245 (n : ℕ) : ℕ :=
  if n = 0 then 0 else 3 * (2 * n).factorial / ((n + 2).factorial * (n - 1).factorial)

/-- Wiseman's conjecture: the column sums are A000245 (column k ≥ 1 sums to A000245(k-1)). -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∑' n : ℕ, T n k = A000245 (k - 1) := by
  sorry

end OMA.S_oeis_a388724
