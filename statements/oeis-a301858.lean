import Mathlib

/-!
# A301858: Positive integers which can be written as the sum of two squares but cannot be written as x^2 + y^2 + 2*z^2 with x and y integers and z a nonzero integer.

Source: https://oeis.org/A301858
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A301858 (Zhi-Wei Sun, Mar 27 2018), Conjecture 1:
Conjecture 1: The sequence only has the four terms 1, 5, 29 and 65.

Conventions:
* The sequence has offset 1 (data 1, 5, 29, 65, ...).
* The terms are the positive n with n = u^2 + v^2 for some integers u, v but not n = x^2 + y^2 +
  2*z^2 with integers x, y and z nonzero; the equations are stated in `ℤ`. `Only has the four
  terms` says that the set of terms equals {1, 5, 29, 65}.
-/

namespace OMA.S_oeis_a301858

/-- n is a term of A301858. -/
def T (n : ℕ) : Prop :=
  0 < n ∧ (∃ u v : ℤ, (n : ℤ) = u ^ 2 + v ^ 2) ∧
    ¬ ∃ x y z : ℤ, z ≠ 0 ∧ (n : ℤ) = x ^ 2 + y ^ 2 + 2 * z ^ 2

/-- The conjecture recorded in A301858. -/
theorem main : {n : ℕ | T n} = {1, 5, 29, 65} := by
  sorry

end OMA.S_oeis_a301858
