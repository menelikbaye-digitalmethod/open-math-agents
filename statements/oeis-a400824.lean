import Mathlib

/-!
# A400824: Number of Type A palindromes of generation 1 (pairs of major star triples, PA(1)) in the level-n supertile of the Spectre tiling.

Source: https://oeis.org/A400824

Formalizes the OEIS conjecture: a(n) = 13*a(n-1) - 44*a(n-2) + 28*a(n-3) + 5*a(n-4) - a(n-5) for n >= 7.

Conventions: offset 0. `a` is defined by this recurrence from the first seven terms, so the tiling count itself is not formalized.
-/

namespace OMA.S_oeis_a400824

/-- Terms 0..6 as listed in OEIS, then the recurrence. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 6
  | 4 => 46
  | 5 => 314
  | 6 => 2224
  | n + 7 => 13 * a (n + 6) - 44 * a (n + 5) + 28 * a (n + 4) + 5 * a (n + 3) - a (n + 2)

/-- The recurrence holds for n >= 7, written with shifted index. -/
theorem main : ∀ n, a (n + 7) = 13 * a (n + 6) - 44 * a (n + 5) + 28 * a (n + 4) + 5 * a (n + 3) - a (n + 2) := by
  sorry

end OMA.S_oeis_a400824
