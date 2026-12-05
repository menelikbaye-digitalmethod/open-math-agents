import Mathlib

/-!
# OEIS A322944: Negative simple roots of a recursively defined polynomial family

Source: https://oeis.org/A322944

This uses the signed recurrence and its four initial polynomials as given
in the entry's Maple program. Every complex root is conjectured to be real,
negative, and simple.
-/

namespace OMA.S_oeis_a322944

open Polynomial

noncomputable def poly : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X + 1
  | 2 => X ^ 2 + 6 * X + 2
  | 3 => X ^ 3 + 15 * X ^ 2 + 38 * X + 6
  | n + 4 =>
    (X + C (4 * (n : ℂ) + 13)) * poly (n + 3) -
      C (3 * (n + 3 : ℂ) * (2 * (n : ℂ) + 5)) * poly (n + 2) +
      C ((n + 3 : ℂ) * (n + 2 : ℂ) * (4 * (n : ℂ) + 7)) * poly (n + 1) -
      C ((n + 2 : ℂ) * (n + 3 : ℂ) * (n + 1 : ℂ) ^ 2) * poly n

theorem main : ∀ (n : ℕ) (z : ℂ), (poly n).eval z = 0 →
    z.im = 0 ∧ z.re < 0 ∧ (poly n).derivative.eval z ≠ 0 := by
  sorry

end OMA.S_oeis_a322944
