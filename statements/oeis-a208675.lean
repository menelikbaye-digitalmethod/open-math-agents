import Mathlib

/-!
# A208675: Number of words, either empty or beginning with the first letter of the ternary alphabet, where each letter of the alphabet occurs n times and letters of neighboring word positions are equal or neighbors in the alphabet.

Source: https://oeis.org/A208675

Conventions: offset 0. Letters 0, 1, 2. Neighboring letters differ by at most 1.
`ways L l r0 r1 r2` counts words of length L that follow a last letter l and use
r0, r1, r2 remaining copies of letters 0, 1, 2.
-/

namespace OMA.S_oeis_a208675

/-- Words of length `L` after last letter `l`, with `r0`, `r1`, `r2` copies left. -/
def ways : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 1
  | L + 1, l, r0, r1, r2 =>
    (if 0 < r0 ∧ l ≤ 1 then ways L 0 (r0 - 1) r1 r2 else 0) +
    (if 0 < r1 ∧ l ≤ 2 then ways L 1 r0 (r1 - 1) r2 else 0) +
    (if 0 < r2 ∧ 1 ≤ l then ways L 2 r0 r1 (r2 - 1) else 0)

/-- `a 0 = 1`. For `n ≥ 0`, `a (n+1)` counts words starting with letter 0 with each letter
occurring `n+1` times and neighboring letters equal or adjacent. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => ways (3 * n + 2) 0 n (n + 1) (n + 1)

/-- a(2) = 5 and a(3) = 37. -/
theorem main : a 2 = 5 ∧ a 3 = 37 := by
  sorry

end OMA.S_oeis_a208675
