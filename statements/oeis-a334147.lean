import Mathlib

/-!
# A334147: Numbers which can be written uniquely as x^4 + y*(2y+1) + z*(3z+1), where x,y,z are integers with x>=0.

Source: https://oeis.org/A334147
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A334147 (Zhi-Wei Sun, Apr 16 2020): Conjecture: The
sequence has no terms greater than a(37) = 1277405.

Conventions:
* The sequence has offset 1 (data 0, 9, 42, 57, 127, 218, 243, 272, 412, 467, 554, 555, ...).
* n can be written uniquely when there is exactly one triple (x, y, z) with x a natural number and
  y, z integers such that n = x^4 + y*(2y+1) + z*(3z+1) (`∃!` over `ℕ × ℤ × ℤ`).
-/

namespace OMA.S_oeis_a334147

/-- The conjecture recorded in A334147. -/
theorem main : ∀ n : ℕ, (∃! t : ℕ × ℤ × ℤ, (n : ℤ) = (t.1 : ℤ) ^ 4 + t.2.1 * (2 * t.2.1 + 1) +
    t.2.2 * (3 * t.2.2 + 1)) → n ≤ 1277405 := by
  sorry

end OMA.S_oeis_a334147
