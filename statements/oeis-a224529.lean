import Mathlib

/-!
# OEIS A224529: the sequence `f_n` of Osburn and Sahu satisfies `a(n p) = a(n) (mod p)`

Source: https://oeis.org/A224529

A224529 is the sequence `1, 2, 6, 26, 142, 876, 5790, …` of Robert Osburn and Brundaban Sahu, given by
`a(0) = 1`, `a(1) = 2`, `a(2) = 6`, `a(3) = 26`, `a(4) = 142`, `a(5) = 876` and, for `n ≥ 6`,
`n^2 a(n) = (14 n^2 - 21 n + 9) a(n - 1) + (-57 n^2 + 171 n - 136) a(n - 2) + (106 n^2 - 477 n + 551) a(n - 3)`
`+ (-90 n^2 + 540 n - 816) a(n - 4) + (16 n^2 - 120 n + 224) a(n - 5) + (19 n^2 - 171 n + 380) a(n - 6)`
(Michael Somos, Sep 21 2013).
Conjecture 1.1 of Osburn and Sahu: if `p` is a prime with Jacobi symbol `(p / 23) = 1` and `n > 0`, then
`a(n p) = a(n) (mod p)`.

Conventions. The recurrence is read over the rationals (its values are integers), and the congruence is read as
`(a(n p) - a(n)) / p` being an integer.
-/

namespace OMA.S_oeis_a224529

/-- A224529. -/
noncomputable def a : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | 2 => 6
  | 3 => 26
  | 4 => 142
  | 5 => 876
  | n + 6 =>
      (((14 * (n + 6) ^ 2 - 21 * (n + 6) + 9 : ℤ) : ℚ) * a (n + 5)
        + ((-57 * (n + 6) ^ 2 + 171 * (n + 6) - 136 : ℤ) : ℚ) * a (n + 4)
        + ((106 * (n + 6) ^ 2 - 477 * (n + 6) + 551 : ℤ) : ℚ) * a (n + 3)
        + ((-90 * (n + 6) ^ 2 + 540 * (n + 6) - 816 : ℤ) : ℚ) * a (n + 2)
        + ((16 * (n + 6) ^ 2 - 120 * (n + 6) + 224 : ℤ) : ℚ) * a (n + 1)
        + ((19 * (n + 6) ^ 2 - 171 * (n + 6) + 380 : ℤ) : ℚ) * a n) / (((n + 6) ^ 2 : ℕ) : ℚ)
  termination_by n => n
  decreasing_by
    all_goals simp_wf
    all_goals omega

theorem main : ∀ p n : ℕ, p.Prime → jacobiSym p 23 = 1 → 0 < n →
    ∃ z : ℤ, (z : ℚ) = (a (n * p) - a n) / (p : ℚ) := by
  sorry

end OMA.S_oeis_a224529
