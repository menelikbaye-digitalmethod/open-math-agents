import Mathlib

/-!
# A120561: Numbers n such that Lucas(prime(n)) is prime, where Lucas = A000032.

Source: https://oeis.org/A120561
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A120561 (Alexander Adamchuk, Aug 07 2006, Oct 05 2006),
first comment: It is a conjecture that all indices of prime Lucas numbers are prime, except n = 0,
4, 8, 16.

Conventions:
* The sequence has offset 1 (data 1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, ...).
* The Lucas numbers (A000032) are L(0) = 2, L(1) = 1, L(n+2) = L(n+1) + L(n) (helper `lucas`). The
  conjecture says that every n with L(n) prime is a prime or one of 0, 4, 8, 16.
-/

namespace OMA.S_oeis_a120561

/-- The Lucas numbers A000032. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas (n + 1) + lucas n

/-- The conjecture recorded in A120561. -/
theorem main : ∀ n : ℕ, (lucas n).Prime → n.Prime ∨ n ∈ ({0, 4, 8, 16} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a120561
