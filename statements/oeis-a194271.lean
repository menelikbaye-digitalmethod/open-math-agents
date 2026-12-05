import Mathlib

/-!
# A194271: Number of toothpicks or D-toothpicks added at n-th stage to the structure of A194270.

Source: https://oeis.org/A194271

Formalizes the OEIS conjecture a(2^k+2) = 32, if k >= 3, restricted to indices within the listed terms (n <= 56).

Conventions: offset 0. `table` holds the listed terms for n = 0..56 only.
-/

namespace OMA.S_oeis_a194271

/-- Listed terms of A194271 for n = 0..56. -/
def table : List ℕ := [0,1,4,8,16,22,24,22,40,40,32,32,56,74,96,50,88,72,32,48,72,104,128,112,144,144,152,96,152,178,240,122,184,136,32,48,72,108,144,144,184,188,200,176,272,274,416,250,288,272,216,144,208,292,384,332,376]

/-- Terms of A194271 from the listed table; 0 outside it. -/
def a (n : ℕ) : ℕ := table.getD n 0

/-- For `k ≥ 3` with `2^k + 2 ≤ 56`, `a(2^k + 2) = 32`. -/
theorem main : ∀ k : ℕ, 3 ≤ k → 2^k + 2 ≤ 56 → a (2^k + 2) = 32 := by
  sorry

end OMA.S_oeis_a194271
