import Mathlib

/-!
# The binary quartic and its resolvent cubic have the same discriminant

Source: https://mathoverflow.net/questions/312208
Credit: @zarnab222-dev

The question opens with the assertion: The binary quartic form V = (a, b, c, d, e) has the same
discriminant D as the binary cubic form C = (1, -c, b d - 4 a e, 4 a c e - a d^2 - b^2 e).
This states that assertion over the complex numbers. Every complex quartic
a x^4 + b x^3 + c x^2 + d x + e with a nonzero factors as a (x - r1)(x - r2)(x - r3)(x - r4), and its
discriminant is a^6 times the product of (ri - rj)^2 over i < j; so the quartic is given here by a and
its roots, with b, c, d, e the elementary symmetric expressions (Vieta). The cubic form
(1, -c, b d - 4 a e, k) is the monic cubic X^3 - c X^2 + (b d - 4 a e) X + k, and its discriminant is
Mathlib Polynomial.discr. The identity is stated for every a (for a = 0 both sides vanish).
-/

namespace OMA.S_mo_312208

open Polynomial

/-- The resolvent binary cubic (1, -c, b d - 4 a e, 4 a c e - a d^2 - b^2 e) as a polynomial. -/
noncomputable def res (a b c d e : ℂ) : ℂ[X] :=
  X ^ 3 - C c * X ^ 2 + C (b * d - 4 * a * e) * X + C (4 * a * c * e - a * d ^ 2 - b ^ 2 * e)

theorem main : ∀ a r₁ r₂ r₃ r₄ : ℂ,
    (res a (-a * (r₁ + r₂ + r₃ + r₄))
      (a * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄))
      (-a * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄))
      (a * (r₁ * r₂ * r₃ * r₄))).discr =
    a ^ 6 * ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2 := by
  sorry

end OMA.S_mo_312208
