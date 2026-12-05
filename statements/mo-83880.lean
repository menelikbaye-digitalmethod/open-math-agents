import Mathlib

/-!
# Rational integer solutions of a Gaussian or Eisenstein linear equation

Source: https://mathoverflow.net/questions/83880
Credit: @marcusbuffett

In the integral basis (1, i) or (1, ω), multiplying by a rational integer
scales both integer coordinates. The same test therefore applies to both rings.
-/

namespace OMA.S_mo_83880

def det (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- The determinant handles independent generators. For dependent generators,
test collinearity and divisibility in a coordinate in which a generator is nonzero. -/
def latticeTest (a b c : ℤ × ℤ) : Prop :=
  if det a b ≠ 0 then det a b ∣ det c b ∧ det a b ∣ det a c
  else if a.1 ≠ 0 ∨ b.1 ≠ 0 then
    det a c = 0 ∧ det b c = 0 ∧ (Int.gcd a.1 b.1 : ℤ) ∣ c.1
  else if a.2 ≠ 0 ∨ b.2 ≠ 0 then
    c.1 = 0 ∧ (Int.gcd a.2 b.2 : ℤ) ∣ c.2
  else c = (0, 0)

theorem main :
    ∀ a b c : ℤ × ℤ, (∃ x y : ℤ, x • a + y • b = c) ↔ latticeTest a b c := by sorry

end OMA.S_mo_83880
