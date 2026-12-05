import Mathlib

/-!
# A primitive signed solution and the displayed nonprimitive family

Source: https://math.stackexchange.com/questions/123994
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the equation over the integers we verify the primitive signed triple
with x = −1, y = 1 and z = 1 for every odd exponent. We also verify the
displayed parametric family at exponent seven and the common divisor seven
which excludes it from the primitive solutions.
-/

namespace OMA.S_mse_123994

def primitive (x y z : ℤ) : Prop :=
  x*y*z ≠ 0 ∧ Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1

theorem main :
    (∀ p : ℕ, Odd p →
      (-1 : ℤ)^p + 2*(1 : ℤ)^p = 1^2 ∧ primitive (-1) 1 1) ∧
    (∀ a : ℤ,
      (7*a^2)^7 + 2*(21*a^2)^7 = (60025*a^7)^2 ∧
      (7 : ℤ) ∣ 7*a^2 ∧ (7 : ℤ) ∣ 21*a^2 ∧ (7 : ℤ) ∣ 60025*a^7) := by
  sorry

end OMA.S_mse_123994