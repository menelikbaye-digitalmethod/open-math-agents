import Mathlib

/-!
# A353154: Sum of the even-indexed terms in the n-th row of the triangle A196020.

Source: https://oeis.org/A353154
Credit: @xor2k

Comment in A353154 (the entry is by Omar E. Pol, Apr 27 2022; the comment is unsigned):
  Conjecture: indices of zeros give A082662.
This is the whole conjecture of the row; nothing is left out.

Conventions.
* A196020 is the irregular triangle T(n,k), n >= 1, k >= 1, in which column k lists the odd numbers
  interleaved with k-1 zeros, the first element of column k being in row k(k+1)/2. Row n has the
  entries T(n,k) for 1 <= k with k(k+1)/2 <= n (row length A003056(n)), and
  T(n,k) = 2t+1 when n = k(k+1)/2 + k*t, and 0 otherwise. The definition of `T` is the one of the
  statement file for A196020, verbatim.
* A353154 (offset 1): a(n) is the sum of T(n,k) over the even k of row n, i.e. over the even k
  with 1 <= k and k(k+1)/2 <= n (all such k are <= n). Example of the entry: row 15 is
  [29, 13, 7, 0, 1] and a(15) = 13 + 0 = 13.
* A082662 (offset 1) is defined by its own name: numbers k such that the odd part of k is less
  than sqrt(2k). The odd part of k >= 1 (A000265) is k divided by the largest power of 2 dividing
  k, here `oddPart k = k / 2 ^ padicValNat 2 k`. For natural numbers, oddPart k < sqrt(2k) is the
  same as oddPart k ^ 2 < 2 * k. The terms of A082662 are positive (k >= 1).
* The conjecture says that the list of the indices n >= 1 with a(n) = 0, in increasing order, is
  the sequence A082662. Both are increasing enumerations of sets of positive integers, so this is
  stated as equality of the two sets.

Numerical check: a Python copy of the definitions gives
a(1..40) = 0, 0, 1, 0, 3, 0, 5, 0, 7, 1, 9, 0, 11, 3, 13, 0, 15, 5, 17, 0, 20, 7, 21, 0, 23, 9, 28,
0, 27, 11, 29, 0, 36, 13, 33, 1, 35, 15, 44, 0; compared with DATA of A353154: identical for all
80 terms of the entry. The k >= 1 with oddPart k ^ 2 < 2 * k are 1, 2, 4, 6, 8, 12, 16, 20, 24, 28,
32, 40, 48, 56, 64, 72, 80, 88, 96, 104, ...; compared with DATA of A082662: identical for all 56
terms of the entry. The equality of the two sets was checked for all n < 20000.
-/

namespace OMA.S_oeis_a353154

/-- The triangle A196020. -/
def T (n k : ℕ) : ℕ :=
  if k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2 then 2 * ((n - k * (k + 1) / 2) / k) + 1 else 0

/-- A353154 (offset 1): the sum of the even-indexed terms in the n-th row of A196020. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Even k ∧ k * (k + 1) / 2 ≤ n), T n k

/-- A000265: the odd part of k (for k >= 1). -/
def oddPart (k : ℕ) : ℕ := k / 2 ^ padicValNat 2 k

/-- Indices of zeros of A353154 give A082662 (numbers k such that the odd part of k is less than
sqrt(2k)). -/
theorem main : {n : ℕ | 1 ≤ n ∧ a n = 0} = {k : ℕ | 1 ≤ k ∧ oddPart k ^ 2 < 2 * k} := by
  sorry

end OMA.S_oeis_a353154
