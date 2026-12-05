import Mathlib

/-!
# OEIS A306614: Sun's Big 1-3-5 Conjecture

Source: https://oeis.org/A306614 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of ways to write n as w^2 + (x*(x+1)/2)^2 + (y*(3y+1)/2)^2 +
(z*(5z+1)/2)^2, where w,x,y,z are integers with w > 0 and x >= 0.

Conjecture 1 (Big 1-3-5 Conjecture, Zhi-Wei Sun): a(n) > 0 for any positive
integer n not divisible by 8.

Formalization notes:
* Only Conjecture 1 is stated (Conjecture 2 of the entry is separate).
* w, x, y, z are integers with w > 0 and x ≥ 0; y and z may be negative.
* x(x+1), y(3y+1) and z(5z+1) are always even, so the integer divisions by 2
  are exact.
-/

namespace OMA.S_oeis_a306614

/-- Every positive integer n not divisible by 8 is
w^2 + (x(x+1)/2)^2 + (y(3y+1)/2)^2 + (z(5z+1)/2)^2 with w > 0 and x ≥ 0. -/
theorem main :
    ∀ n : ℕ, 0 < n → ¬ 8 ∣ n →
      ∃ w x y z : ℤ, 0 < w ∧ 0 ≤ x ∧
        (n : ℤ) = w ^ 2 + (x * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 +
          (z * (5 * z + 1) / 2) ^ 2 := by
  sorry

end OMA.S_oeis_a306614
