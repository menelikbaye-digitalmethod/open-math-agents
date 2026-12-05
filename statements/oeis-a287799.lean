import Mathlib

/-!
# A287799: If x^2 + 2*y^2 is prime for all positive integers x and y with m = x*y then m is in the sequence

Source: https://oeis.org/A287799

Conjecture (from the entry, comment section): "It seems that a(n) = 3*p where p is a prime,
for n >= 3."

Formalization notes.
* Offset 1; the data begin 1, 3, 21, 33, 123, 219, 321, ... so a(1) = 1 and a(2) = 3.
* `InSeq m` says m is a positive integer such that x^2 + 2*y^2 is prime for every
  factorization m = x*y into positive integers x, y (the %N line).
* The sequence lists the members of this set in increasing order, so "a(n) = 3*p with p
  prime for every n >= 3" says exactly: every member other than 1 and 3 (the first two
  terms) is 3 times a prime. That is the form stated in `main`.
-/

namespace OMA.S_oeis_a287799

/-- m is in A287799: m > 0 and x^2 + 2*y^2 is prime whenever x, y > 0 and x*y = m. -/
def InSeq (m : ℕ) : Prop :=
  0 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x * y = m → Nat.Prime (x ^ 2 + 2 * y ^ 2)

theorem main : ∀ m : ℕ, InSeq m → m ≠ 1 → m ≠ 3 → ∃ p : ℕ, Nat.Prime p ∧ m = 3 * p := by
  sorry

end OMA.S_oeis_a287799
