import Mathlib

/-!
# A328040: bases in which prime(n) is a nonrepunit circular prime

Source: https://oeis.org/A328040
Credit: @PieLord757

Name: a(n) is the number of integers b with 1 < b < p such that p = prime(n) is a base-b
nonrepunit circular prime with at least two base-b digits. Offset 1.

Conjecture (in the comments): a(n) > 0 for n > 2.

Conventions:
* prime(n) is `Nat.nth Nat.Prime (n - 1)` (prime(1) = 2).
* p is a base-b circular prime when every cyclic rotation of its base-b digit string, read as a
  base-b number, is prime. `Nat.digits b p` lists the digits least significant first; the
  rotations of that list give exactly the numbers whose most-significant-first digit strings are
  the rotations of p's digit string, so `Nat.ofDigits b (L.rotate i)` ranges over the rotations.
* "nonrepunit": the base-b digits are not all equal to 1. "At least two digits": the digit list
  has length at least 2.
* The entry's PARI program also skips bases in which p has a zero digit, and tests "not all digits
  equal" instead of "not all digits 1". Both agree with this definition for every n: a zero digit
  rotated into the units place gives a multiple of b greater than b, and a prime whose base-b digits
  all equal some d > 1 would be divisible by d.
-/

namespace OMA.S_oeis_a328040

/-- `p` is a base-`b` nonrepunit circular prime with at least two base-`b` digits. -/
def IsGood (b p : ℕ) : Prop :=
  2 ≤ (Nat.digits b p).length ∧ ¬ (∀ d ∈ Nat.digits b p, d = 1) ∧
    ∀ i < (Nat.digits b p).length, (Nat.ofDigits b ((Nat.digits b p).rotate i)).Prime

open Classical in
/-- A328040(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo 1 (Nat.nth Nat.Prime (n - 1))).filter fun b => IsGood b (Nat.nth Nat.Prime (n - 1))).card

/-- The conjecture: a(n) > 0 for n > 2. -/
theorem main : ∀ n : ℕ, 2 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a328040
