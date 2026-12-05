import Mathlib

/-!
# A240542: the first differences are the numbers of middle divisors (Conjecture 2)

Source: https://oeis.org/A240542
Credit: @ivillar

Status: known result (it follows from Theorem 1 (iii) of N. J. A. Sloane, Jan 03 2021, in A067742, since the
rows of A237048 are the first differences of the rows of A235791); conjectured by Hartmut F. W. Hoft,
Jul 17 2014 (Conjecture 2 of the entry)

A240542 (offset 1): the midpoint of the (rotated) Dyck path from (0, n) to (n, 0) defined by A237593 has
coordinates (a(n), a(n)); also a(n) is the alternating sum of the n-th row of A235791;
data 1, 2, 2, 3, 3, 5, 5, 6, 7, 7, 7, 9, 9, 9, 11, ...

A235791: irregular triangle, T(n,k), n >= 1, k >= 1, in which column k lists k copies of every positive
integer in nondecreasing order, and the first element of column k is in row k(k+1)/2.
A067742: number of middle divisors of n, i.e., divisors in the half-open interval [sqrt(n/2), sqrt(n*2)).

Conjecture 2 (Hartmut F. W. Hoft, Jul 17 2014): The sequence of differences a(n) - a(n-1), for n>=1,
appears to be equal to A067742(n), the sequence of middle divisors of n; as an empty sum, a(0) = 0.

Formalization: `T n k` = 1 + floor((n - k(k+1)/2)/k) is the entry of A235791 in row n and column k for
k(k+1)/2 ≤ n (column k starts in row k(k+1)/2 and lists each positive integer k times). Row n consists of
the columns 1 ≤ k ≤ A003056(n), i.e. of the k ≥ 1 with k(k+1)/2 ≤ n, and `a n` is its alternating sum
Sum (-1)^(k+1) T(n,k) (formula of the entry), so a(0) = 0. `md n` counts the divisors d of n with
sqrt(n/2) ≤ d < sqrt(2n) (real square roots). `main` is Conjecture 2 for every n ≥ 1, in ℤ. (The entry
lists further conjectures, on parity runs and on partitions into consecutive parts; `main` is Conjecture 2.)
-/

namespace OMA.S_oeis_a240542

/-- A235791(n, k) for k(k+1)/2 ≤ n. -/
def T (n k : ℕ) : ℕ := (n - k * (k + 1) / 2) / k + 1

/-- A240542(n): the alternating sum of row n of A235791 (a(0) = 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n), (-1 : ℤ) ^ (k + 1) * (T n k : ℤ)

/-- A067742(n): the number of divisors d of n with sqrt(n/2) ≤ d < sqrt(2n). -/
noncomputable def md (n : ℕ) : ℕ :=
  ((Nat.divisors n).filter
    (fun d : ℕ => Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt (2 * (n : ℝ)))).card

/-- Conjecture 2: a(n) - a(n-1) = A067742(n) for n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n - a (n - 1) = (md n : ℤ) := by
  sorry

end OMA.S_oeis_a240542
