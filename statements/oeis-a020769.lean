import Mathlib

/-!
# OEIS A020769

Decimal expansion of `1/sqrt(12) = 1/(2*sqrt 3)`.

Conjecture: the first 99 terms (offset 0) are as listed.
-/

namespace OMA.S_oeis_a020769

/-- Newton iteration for the integer square root, with fuel. -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | fuel + 1, N, x =>
    if (x + N / x) / 2 < x then isqrtAux fuel N ((x + N / x) / 2) else x

/-- Digit `n` (offset 0) of `1/sqrt 12`. -/
def a (n : ℕ) : ℕ := isqrtAux 1000 (10 ^ (2 * n + 2) / 12) (10 ^ (2 * n + 2) / 12) % 10

theorem main : (List.range 99).map a =
    [2, 8, 8, 6, 7, 5, 1, 3, 4, 5, 9, 4, 8, 1, 2, 8, 8, 2, 2, 5, 4, 5, 7, 4,
     3, 9, 0, 2, 5, 0, 9, 7, 8, 7, 2, 7, 8, 2, 3, 8, 0, 0, 8, 7, 5, 6, 3, 5,
     0, 6, 3, 4, 3, 8, 0, 0, 9, 3, 0, 1, 1, 6, 3, 2, 4, 1, 9, 8, 8, 8, 3, 6,
     1, 5, 1, 4, 6, 6, 6, 7, 2, 8, 4, 6, 8, 5, 7, 6, 9, 7, 7, 9, 2, 8, 7, 4,
     7, 6, 2] := by
  sorry

end OMA.S_oeis_a020769
