import Mathlib

/-!
# A292581: Number of solutions to 4/n = 1/x + 1/y + 1/z in positive integers.

Source: https://oeis.org/A292581
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A292581 (Hugo Pfoertner, Sep 20 2017): The Erdos-Straus
conjecture is that a(n) > 0 for n > 1.

Conventions:
* The sequence has offset 1 (data 0, 3, 12, 10, 12, 39, 36, 46, 30, 63, 48, 106, ...).
* a(n) > 0 says that 4/n = 1/x + 1/y + 1/z for some positive integers x, y, z; the equation is
  stated in `ℚ`.
-/

namespace OMA.S_oeis_a292581

/-- The conjecture recorded in A292581. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  sorry

end OMA.S_oeis_a292581
