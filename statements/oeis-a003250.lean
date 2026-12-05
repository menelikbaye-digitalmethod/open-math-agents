import Mathlib

/-!
# A003250: The number m such that A001950(m) = A003231(A003234(n)).

Source: https://oeis.org/A003250
Credit: @xor2k

Eric M. Schmidt (Aug 14 2014), in the formula section of A003250 (phi is the golden ratio):
  Conjecture: a(n) = floor((3-phi)*A003234(n)).

The row also quotes two formulas of the same author that are not marked as conjectures
(a(n) = ceiling((1/phi^2) * A003231(A003234(n))) and a(n) = 5*k - 1 - A003231(k) with
k = A003234(n), referred to Carlitz, Scoville and Vaughan); they are not part of this statement.
The statement is the complete conjecture of the row.

Conventions (each sequence is defined by the name of its own OEIS entry, all of offset 1):
* `B j` is A001950(j) = floor(j*phi^2), the upper Wythoff sequence, phi = (1+sqrt(5))/2
  (`Real.goldenRatio`), with the natural number floor of a nonnegative real.
* `C j` is A003231(j) = floor(j*(sqrt(5)+5)/2).
* A003234 is the increasing list of the numbers k ≥ 1 such that
  A003231(A001950(k)) = A001950(A003231(k)) - 1; the equation is written without subtraction as
  `C (B k) + 1 = B (C k)`. `s n` is A003234(n), the (n-1)-th element of that set counted from 0
  (`Nat.nth`).
* `a n` is A003250(n): the number m such that A001950(m) = A003231(A003234(n)). It is taken as
  the least natural number m with `B m = C (s n)`; `main` also asserts that there is exactly one
  such m, so that the definite description of the name is justified, and then gives the
  conjectured value in ℤ with `Int.floor`, for every n ≥ 1.

Numerical check: a Python copy of these definitions (exact arithmetic,
floor(k*phi) = floor((k + isqrt(5*k^2))/2)) gives
  B: 2, 5, 7, 10, 13, 15, 18, 20, 23, 26, 28, 31, 34, 36, 39, 41, 44, 47, 49, 52, ...
  C: 3, 7, 10, 14, 18, 21, 25, 28, 32, 36, 39, 43, 47, 50, 54, 57, 61, 65, 68, 72, ...
  s: 3, 8, 11, 16, 19, 21, 24, 29, 32, 37, 42, 45, 50, 53, 55, 58, 63, 66, 71, 74, ...
  a: 4, 11, 15, 22, 26, 29, 33, 40, 44, 51, 58, 62, 69, 73, 76, 80, 87, 91, 98, 102, ...
compared with DATA of A001950, A003231, A003234, A003250: identical for the first 40 terms of
each; m was found unique for each of the first 828 terms of s, and the conjectured formula holds
for them.
-/

namespace OMA.S_oeis_a003250

/-- A001950 (upper Wythoff sequence): `floor(j * phi^2)`. -/
noncomputable def B (j : ℕ) : ℕ := ⌊(j : ℝ) * Real.goldenRatio ^ 2⌋₊

/-- A003231: `floor(j * (sqrt 5 + 5) / 2)`. -/
noncomputable def C (j : ℕ) : ℕ := ⌊(j : ℝ) * (Real.sqrt 5 + 5) / 2⌋₊

/-- The defining property of A003234: `k ≥ 1` and A003231(A001950(k)) = A001950(A003231(k)) - 1. -/
def P (k : ℕ) : Prop := 0 < k ∧ C (B k) + 1 = B (C k)

/-- A003234 (offset 1): the n-th number with property `P`, in increasing order. -/
noncomputable def s (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- A003250 (offset 1): the number m such that A001950(m) = A003231(A003234(n)). -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | B m = C (s n)}

/-- For every `n ≥ 1` the number m of the name exists and is unique, and Schmidt's conjecture
`a(n) = floor((3 - phi) * A003234(n))` holds. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃! m : ℕ, B m = C (s n)) ∧ (a n : ℤ) = ⌊(3 - Real.goldenRatio) * (s n : ℝ)⌋ := by
  sorry

end OMA.S_oeis_a003250
