import Mathlib

/-!
# A400823: Number of Type C megastars of generation 1 (single minor star triples, MC(1)) in the level-n supertile of the Spectre tiling.

Source: https://oeis.org/A400823

Formalizes the OEIS conjecture: a(n) = 13*a(n-1) - 44*a(n-2) + 28*a(n-3) + 5*a(n-4) - a(n-5) for n >= 6.

Conventions: offset 0.
-/

namespace OMA.S_oeis_a400823

def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 10
  | 4 => 72
  | 5 => 484
  | n + 6 => 13 * a (n + 5) - 44 * a (n + 4) + 28 * a (n + 3) + 5 * a (n + 2) - a (n + 1)

theorem main : ∀ n : ℕ, 6 ≤ n → a n = 13 * a (n - 1) - 44 * a (n - 2) + 28 * a (n - 3) + 5 * a (n - 4) - a (n - 5) := by
  sorry

end OMA.S_oeis_a400823
