import Mathlib

/-!
# Trees with two or three children: functional equation and the OEIS recurrence, small cases

The question defines `F(t) = ∑_{n ≥ 1} a_n t^n / n!` as the exponential generating function of
non-planar rooted trees with `n` labelled leaves whose internal vertices have two or three
children. It states the functional equation `F = t + F^2/2 + F^3/6`, the initial terms
`1, 1, 4, 25, 220, 2485` of `a_n`, and the recurrence
`11 a_n = (24 n - 36) a_{n-1} + (3 n - 5)(3 n - 7) a_{n-2}` (`n > 2`) from OEIS A268163.
This file formalizes the following consequences of the functional equation, for a formal power
series `F` over `ℚ` with `F(0) = 0` and `F = X + F^2/2 + F^3/6`, writing `a_n = n! [t^n] F`:
`a_1, ..., a_6` equal `1, 1, 4, 25, 220, 2485`, and the recurrence holds for `3 ≤ n ≤ 6`.
The combinatorial interpretation of `a_n` and the recurrence for all `n` (the actual question,
a direct proof of D-finiteness) are not formalized.

Source: https://mathoverflow.net/questions/229607

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_229607

theorem main : ∀ F : PowerSeries ℚ, PowerSeries.constantCoeff F = 0 →
    F = PowerSeries.X + PowerSeries.C (1 / 2 : ℚ) * F ^ 2 + PowerSeries.C (1 / 6 : ℚ) * F ^ 3 →
    (PowerSeries.coeff 1 F * (Nat.factorial 1 : ℚ) = 1 ∧
      PowerSeries.coeff 2 F * (Nat.factorial 2 : ℚ) = 1 ∧
      PowerSeries.coeff 3 F * (Nat.factorial 3 : ℚ) = 4 ∧
      PowerSeries.coeff 4 F * (Nat.factorial 4 : ℚ) = 25 ∧
      PowerSeries.coeff 5 F * (Nat.factorial 5 : ℚ) = 220 ∧
      PowerSeries.coeff 6 F * (Nat.factorial 6 : ℚ) = 2485) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 6 →
      11 * (PowerSeries.coeff n F * (Nat.factorial n : ℚ)) =
        (24 * (n : ℚ) - 36) * (PowerSeries.coeff (n - 1) F * (Nat.factorial (n - 1) : ℚ)) +
        (3 * (n : ℚ) - 5) * (3 * (n : ℚ) - 7) *
          (PowerSeries.coeff (n - 2) F * (Nat.factorial (n - 2) : ℚ))) := by
  sorry

end OMA.S_mo_229607
