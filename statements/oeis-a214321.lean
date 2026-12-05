import Mathlib

/-!
# OEIS A214321: A214551 sorted and duplicates removed (conjectured)

Source: https://oeis.org/A214321
Credit: Sudharsan Rajendiran

A214551 (Reed Kelly's sequence, offset 0): `a(n) = (a(n-1) + a(n-3)) / gcd(a(n-1), a(n-3))` with
`a(0) = a(1) = a(2) = 1`. A214321 lists its values sorted with duplicates removed; the listed data
`1, 2, 3, ..., 727, 933` (57 numbers) is based on the 10000-term b-file of A214551, and the entry
states that the values beyond 7 are conjectural; for instance, it is only a conjecture that 8 and 10
do not appear in A214551 (N. J. A. Sloane calls this a strong conjecture in A214551). We state the
conjecture that the listed data is correct: the values of A214551 that are at most 933 are exactly
the 57 listed numbers (in particular 8 and 10 never occur).

Conventions: `Nat.gcd` and floor division `/` in `ℕ` (the division is exact).
-/

namespace OMA.S_oeis_a214321

/-- Reed Kelly's sequence A214551. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => (a (n + 2) + a n) / Nat.gcd (a (n + 2)) (a n)

/-- The 57 listed terms of A214321. -/
def known : Set ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 17, 22, 25, 28, 36, 37, 38, 43, 44, 47, 49, 54, 57, 60, 65,
    70, 73, 75, 78, 80, 87, 105, 109, 112, 115, 137, 143, 147, 174, 179, 180, 184, 187, 206, 216,
    244, 253, 259, 295, 301, 334, 376, 393, 442, 727, 933}

theorem main : {v : ℕ | v ≤ 933 ∧ ∃ n : ℕ, a n = v} = known := by
  sorry

end OMA.S_oeis_a214321
