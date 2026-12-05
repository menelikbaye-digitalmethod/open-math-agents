import Mathlib

/-!
# OEIS A200975: numbers on the diagonals in Ulam's spiral

Source: https://oeis.org/A200975
Credit: Sudharsan Rajendiran

A200975 (offset 1) lists the numbers on the diagonals in Ulam's spiral: 1, 3, 5, 7, 9, 13, 17, ...
Bob Selcoe (Oct 22 2014) stated two conjectures:
1. there is at least one prime in `[a(n), a(n+1)]` inclusive, for every `n ≥ 1`;
2. generally, when `j` is in `[(2m-1)^2 + 1, (2m+1)^2]` inclusive, there is at least one prime in
   `[j - 2m - 1, j]` inclusive (for `m ≥ 1`).
We state both, as a conjunction.

Conventions: the diagonals of the Ulam spiral (starting at 1 in the center) consist of 1 and the
numbers `4k^2 + (2j - 4)k + 1 = 4k(k-1) + 2jk + 1` for `k ≥ 1` and `j = 0, 1, 2, 3` (as in the
Mathematica program of the entry). `a n = Nat.nth OnDiag (n - 1)` (offset 1; `Nat.nth` is
0-indexed). In 2, `j ≥ (2m-1)^2 + 1 ≥ 2m + 1`, so `j - 2m - 1` has no truncation.
-/

namespace OMA.S_oeis_a200975

/-- `m` lies on a diagonal of Ulam's spiral. -/
def OnDiag (m : ℕ) : Prop :=
  m = 1 ∨ ∃ k j : ℕ, 1 ≤ k ∧ j < 4 ∧ m = 4 * k * (k - 1) + 2 * j * k + 1

/-- A200975(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth OnDiag (n - 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ a n ≤ p ∧ p ≤ a (n + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, (2 * m - 1) ^ 2 + 1 ≤ j → j ≤ (2 * m + 1) ^ 2 →
      ∃ p : ℕ, p.Prime ∧ j - 2 * m - 1 ≤ p ∧ p ≤ j) := by
  sorry

end OMA.S_oeis_a200975
