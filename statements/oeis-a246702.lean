import Mathlib

/-!
# A246702: The number of positive k < (2n-1)^2 such that (2^k - 1)/(2n - 1)^2 is an integer.

Source: https://oeis.org/A246702
Credit: @sobrien032

> Conjecture: the positions of 1's, a(k)=1, are exactly given by the 2k-1 which are elements of
> A167791. · From Charlie Neder, Oct 18 2018: It would appear that, if 2k-1 is in A167791, then
> so is (2k-1)^2, and so a(k) = 1 would follow by definition. Conjecture: Let B be the first value
> such that (2k-1)^2 divides 2^B - 1. Then either 2k-1 divides B, or 2k-1 is a Wieferich prime (A001220).

A246702 has offset 1 (`%O 1,4`). For `n ≥ 1`, `oddValue n = 2*n-1` and `a n` counts the
exponents `e` with `0 < e < (2*n-1)^2` for which the quotient is an integer. This is expressed
by divisibility. Both subtractions agree with integer subtraction on the stated ranges.

A167791 lists moduli with primitive root 2 (offset 1, first term 3). For `m > 1`, this means
that 2 in `ZMod m` has multiplicative order `Nat.totient m`. Modulus 1 is excluded as in the
entry. A001220 lists primes `p` with `p^2 ∣ 2^(p-1)-1` (offset 1, first term 1093). Both
references are used as membership predicates.

The two sentences marked Conjecture give the two conjuncts. Neder’s intervening sentence is
read as motivation for the first claim. His separate conjecture is read for every `k ≥ 1`.
The first value `B` is the least positive exponent satisfying the stated divisibility, in the
positive-exponent convention of the entry, with no imposed upper bound. Euler's theorem
ensures such an exponent exists because the modulus is odd. At `k = 1` the count is 0 and
the least positive exponent is 1, since the modulus is 1.
-/

namespace OMA.S_oeis_a246702

/-- The odd number corresponding to index `n ≥ 1`. -/
def oddValue (n : ℕ) : ℕ := 2 * n - 1

/-- A246702 at index `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  let m := (oddValue n) ^ 2
  ((Finset.Ioo 0 m).filter fun e => m ∣ (2 : ℕ) ^ e - 1).card

/-- Membership in A167791. -/
def inA167791 (m : ℕ) : Prop :=
  1 < m ∧ IsPrimitiveRoot (2 : ZMod m) (Nat.totient m)

/-- Membership in A001220. -/
def IsWieferichPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ p ^ 2 ∣ (2 : ℕ) ^ (p - 1) - 1

/-- Positive exponents giving a multiple of `m`. -/
def positiveExponents (m : ℕ) : Set ℕ :=
  {b | 0 < b ∧ m ∣ (2 : ℕ) ^ b - 1}

theorem main :
    (∀ k : ℕ, 1 ≤ k → (a k = 1 ↔ inA167791 (oddValue k))) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, IsLeast (positiveExponents ((oddValue k) ^ 2)) B →
      oddValue k ∣ B ∨ IsWieferichPrime (oddValue k)) := by
  sorry

end OMA.S_oeis_a246702
