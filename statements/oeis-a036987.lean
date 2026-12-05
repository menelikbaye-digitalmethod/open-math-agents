import Mathlib

/-!
# A036987: Granvik's cosine formula for the Fredholm-Rueppel sequence, corrected by one index

Source: https://oeis.org/A036987
Credit: @ivillar

Status: corrected formula (a(n-1), for n ≥ 1): fails as stated at n = 2, where the right side is 1
while a(2) = 0. (The entry notes that the formula was proved by Sela Fried, Nov 25 2025.)

A036987 (offset 0): Fredholm-Rueppel sequence, a(n) = 1 if n = 2^m - 1 for some m ≥ 0, otherwise 0;
data 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, ...

A191898: symmetric square array with T(n,1) = 1, T(1,k) = 1, T(n,k) = -Sum_{i=1..k-1} T(n-i,k) for
n ≥ k and T(n,k) = -Sum_{i=1..n-1} T(k-i,n) for n < k (n, k ≥ 1).

Conjecture (Mats Granvik, Mar 04 2013): a(n) = Sum_{k=1..n} A191898(n,k)*cos(Pi*(n-1)*(k-1))/n.

Formalization: with the offset 0 of the entry, the right side at n equals a(n-1): for n = 1, 2, 3, 4
it is 1, 1, 0, 1, while a(1), a(2), a(3), a(4) = 1, 0, 1, 0. So the formula as stated fails at n = 2,
and `main` is the corrected formula a(n-1) = Sum_{k=1..n} A191898(n,k)*cos(Pi*(n-1)*(k-1))/n for
every n ≥ 1 (the formula read with offset 1). `T n k` is the recursion of A191898 for n, k ≥ 1,
with i = j + 1 in the sums (the value 0 is used when n = 0 or k = 0).
-/

namespace OMA.S_oeis_a036987

/-- A036987(n): 1 if n + 1 is a power of 2, else 0. -/
noncomputable def a (n : ℕ) : ℝ := by
  classical
  exact if ∃ m : ℕ, n + 1 = 2 ^ m then 1 else 0

/-- A191898(n, k) for n, k ≥ 1. -/
def T (n k : ℕ) : ℤ :=
  if _h : n = 0 ∨ k = 0 then 0
  else if k = 1 ∨ n = 1 then 1
  else if k ≤ n then -∑ j ∈ Finset.range (k - 1), T (n - (j + 1)) k
  else -∑ j ∈ Finset.range (n - 1), T (k - (j + 1)) n
termination_by n + k
decreasing_by all_goals omega

/-- Granvik's formula, corrected to a(n-1). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a (n - 1) =
      (∑ k ∈ Finset.Icc 1 n, (T n k : ℝ) * Real.cos (Real.pi * ((n : ℝ) - 1) * ((k : ℝ) - 1))) / n := by
  sorry

end OMA.S_oeis_a036987
