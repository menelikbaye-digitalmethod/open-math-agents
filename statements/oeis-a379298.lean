import Mathlib

/-!
# A379298: largest k whose n-digit square has maximal digit sum

Source: https://oeis.org/A379298
-- Credit: @julianibarz

Statement:
A379298(n) is the largest number k for which k^2 is n digits long and has the
maximum sum of digits possible for such a square (A371728(n)).
Conjecture (FORMULA line of A379298): a(2*n) = A348303(n).
A348303(n) is the largest n-digit number whose square has a digital sum equal
to A348300(n), the maximum digit sum of the square of an n-digit number.

Conventions:
- Both sequences have offset 1; the conjecture is stated for all n at least 1.
- Digits are base 10 via Nat.digits; the digit count of m is the length of
  Nat.digits 10 m (so 0 has no digits and never counts as an n-digit square).
- A379298(n): among k with k^2 having exactly n digits (all such k are below
  10^n), take the maximum M of the digit sums of k^2; a(n) is the largest
  such k whose square has digit sum M. This matches the Mathematica program.
- A348303(n): among the n-digit numbers k, i.e. 10^(n-1) to 10^n - 1, take the
  maximum digit sum of k^2; A348303(n) is the largest k attaining it.
- The sets are nonempty for n at least 1, so Finset.sup is the true maximum.
-/

namespace OMA.S_oeis_a379298

/-- Sum of the base-10 digits. -/
def digitSum (m : ℕ) : ℕ := (Nat.digits 10 m).sum

/-- The numbers k whose square has exactly n decimal digits. -/
def nDigitSquareRoots (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (fun k => (Nat.digits 10 (k ^ 2)).length = n)

/-- A371728(n): maximum digit sum of an n-digit square. -/
def maxSqDigitSum (n : ℕ) : ℕ := (nDigitSquareRoots n).sup (fun k => digitSum (k ^ 2))

/-- A379298(n). -/
def a (n : ℕ) : ℕ :=
  ((nDigitSquareRoots n).filter (fun k => digitSum (k ^ 2) = maxSqDigitSum n)).sup id

/-- The n-digit numbers. -/
def nDigitNumbers (n : ℕ) : Finset ℕ := Finset.Ico (10 ^ (n - 1)) (10 ^ n)

/-- A348300(n): maximum digit sum of the square of an n-digit number. -/
def maxDigitSumOfSq (n : ℕ) : ℕ := (nDigitNumbers n).sup (fun k => digitSum (k ^ 2))

/-- A348303(n). -/
def b (n : ℕ) : ℕ :=
  ((nDigitNumbers n).filter (fun k => digitSum (k ^ 2) = maxDigitSumOfSq n)).sup id

theorem main : ∀ n : ℕ, 1 ≤ n → a (2 * n) = b n := by
  sorry

end OMA.S_oeis_a379298
