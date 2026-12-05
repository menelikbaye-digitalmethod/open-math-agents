import Mathlib.Algebra.Polynomial.Derivative

/-!
# The `n`th prime in terms of Lambert-W

Source: https://mathoverflow.net/questions/279520
Credit: @yhay81

The question recalls Cipolla's asymptotic expansion of the `n`th prime, with integer
polynomials (without the `1/j!` normalisation used in the cited paper)
`P₂ = X² - 6X + 11`, `P₃ = 2X³ - 21X² + 84X - 131`,
`P₄ = 6X⁴ - 92X³ + 588X² - 1908X + 2666`, and `P₁ = X - 2` (the first polynomial of Cipolla's
expansion, which the question does not display). The paper gives the recurrence
`P_k' = k(k-1) P_{k-1} + k P_{k-1}'`, and the asker states that the sign should be a minus:
`P_k' = k(k-1) P_{k-1} - k P_{k-1}'`.

That correction is formalized here for the listed polynomials: the recurrence with `-` holds
for `k = 2, 3, 4`, and the version with `+` already fails for `k = 2`.

Not stated here: Cipolla's expansion of the `n`th prime itself, and the question about
approximations of the `n`th prime by the Lambert `W` function.
-/

namespace OMA.S_mo_279520

open Polynomial

/-- `P₁ = X - 2`. -/
noncomputable def P₁ : ℤ[X] := X - 2

/-- `P₂ = X² - 6X + 11`. -/
noncomputable def P₂ : ℤ[X] := X ^ 2 - 6 * X + 11

/-- `P₃ = 2X³ - 21X² + 84X - 131`. -/
noncomputable def P₃ : ℤ[X] := 2 * X ^ 3 - 21 * X ^ 2 + 84 * X - 131

/-- `P₄ = 6X⁴ - 92X³ + 588X² - 1908X + 2666`. -/
noncomputable def P₄ : ℤ[X] := 6 * X ^ 4 - 92 * X ^ 3 + 588 * X ^ 2 - 1908 * X + 2666

/-- The recurrence `P_k' = k(k-1) P_{k-1} - k P_{k-1}'` holds for `k = 2, 3, 4`, and the
recurrence with `+` fails for `k = 2`. -/
theorem main :
    derivative P₂ = 2 * 1 * P₁ - 2 * derivative P₁ ∧
      derivative P₃ = 3 * 2 * P₂ - 3 * derivative P₂ ∧
      derivative P₄ = 4 * 3 * P₃ - 4 * derivative P₃ ∧
      derivative P₂ ≠ 2 * 1 * P₁ + 2 * derivative P₁ := by
  sorry

end OMA.S_mo_279520
