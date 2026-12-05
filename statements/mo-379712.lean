import Mathlib

/-!
# Discriminant of alpha P(u) + (z - u) P'(u)

Source: https://mathoverflow.net/questions/379712
Credit: @zarnab222-dev

The question seeks a closed form for the discriminant in u of f(u) = alpha P(u) + (z - u) P'(u) and
states, as its example (1): if P(u) = u^3 + b u^2 + c u + kappa, then Discriminant_u(f(u)) equals an
explicit polynomial in z, alpha, b, c, kappa. This states that identity, for all complex b, c, kappa,
alpha, z with alpha different from 3, so that f has degree exactly 3 (its leading coefficient is
alpha - 3). The discriminant is Mathlib Polynomial.discr, which for a cubic A u^3 + B u^2 + C u + D is
B^2 C^2 - 4 A C^3 - 4 B^3 D - 27 A^2 D^2 + 18 A B C D. In the formula, R denotes the source's
Resultant_u(P, P') = -b^2 c^2 + 4 c^3 + 4 b^3 kappa - 18 b c kappa + 27 kappa^2.
-/

namespace OMA.S_mo_379712

open Polynomial

/-- The monic cubic P(u) = u^3 + b u^2 + c u + k. -/
noncomputable def P (b c k : ℂ) : ℂ[X] := X ^ 3 + C b * X ^ 2 + C c * X + C k

/-- f(u) = alpha P(u) + (z - u) P'(u). -/
noncomputable def f (b c k α z : ℂ) : ℂ[X] := C α * P b c k + (C z - X) * derivative (P b c k)

/-- The source's Resultant_u(P(u), P'(u)). -/
def R (b c k : ℂ) : ℂ := -b ^ 2 * c ^ 2 + 4 * c ^ 3 + 4 * b ^ 3 * k - 18 * b * c * k + 27 * k ^ 2

theorem main : ∀ b c k α z : ℂ, α ≠ 3 →
    (f b c k α z).discr =
      36 * (b ^ 2 - 3 * c) * z ^ 4
      + (48 * b * (b ^ 2 - 3 * c) - 4 * (2 * b ^ 3 - 9 * b * c + 27 * k) * α) * z ^ 3
      + (8 * (b ^ 2 - 3 * c) * (2 * b ^ 2 + 3 * c)
          - 4 * (4 * b ^ 4 - 21 * b ^ 2 * c + 18 * c ^ 2 + 27 * b * k) * α
          + 4 * (b ^ 2 - 3 * c) ^ 2 * α ^ 2) * z ^ 2
      + (16 * b * c * (b ^ 2 - 3 * c)
          + 4 * (-4 * b ^ 3 * c + 15 * b * c ^ 2 + 18 * b ^ 2 * k - 81 * c * k) * α
          + 4 * (b ^ 2 - 3 * c) * (b * c - 9 * k) * α ^ 2) * z
      + 4 * c ^ 2 * (b ^ 2 - 3 * c)
      + 4 * (-3 * b ^ 2 * c ^ 2 + 10 * c ^ 3 + 8 * b ^ 3 * k - 27 * b * c * k) * α
      + (13 * b ^ 2 * c ^ 2 - 48 * c ^ 3 - 48 * b ^ 3 * k + 198 * b * c * k - 243 * k ^ 2) * α ^ 2
      + 6 * R b c k * α ^ 3 - R b c k * α ^ 4 := by
  sorry

end OMA.S_mo_379712
