import Mathlib

/-!
# MathOverflow 224953: good pairs for a Frobenius-type condition; the pair (22, 21) is bad

Source: https://mathoverflow.net/questions/224953
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The linear form a*x + b*y represents n if a*x + b*y = n for some positive integers x, y. A pair
(a, b) of naturals with gcd(a, b) = 1 is called good if for all r, s, u, v > 1 with each of
rs, uv, ru, sv, rv, su smaller than (a-1)(b-1), at most one of the three sets {rs, uv}, {ru, sv},
{rv, su} has both of its components representable by a*x + b*y. The question asks whether good
pairs exist, and gives the pair a = 22, b = 21 as a bad example, with s = 16, t = 17, r = 19,
u = 15 (t plays the role of v).

Formalization notes:
* The existence questions are not formalized. We formalize the explicit example: the definition
  of `Good` as above, and the claim that (22, 21) is not good.
* "At most one of the three sets" is: no two of the three sets both have both components
  representable.
-/

namespace OMA.S_mo_224953

/-- The form `a*x + b*y` represents `n` (positive `x` and `y`). -/
def Represents (a b n : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a * x + b * y = n

/-- A pair `(a, b)` is good (as in the question). -/
def Good (a b : ℕ) : Prop :=
  Nat.gcd a b = 1 ∧
    ∀ r s u v : ℕ, 1 < r → 1 < s → 1 < u → 1 < v →
      r * s < (a - 1) * (b - 1) → u * v < (a - 1) * (b - 1) → r * u < (a - 1) * (b - 1) →
      s * v < (a - 1) * (b - 1) → r * v < (a - 1) * (b - 1) → s * u < (a - 1) * (b - 1) →
      ¬ ((Represents a b (r * s) ∧ Represents a b (u * v)) ∧
          (Represents a b (r * u) ∧ Represents a b (s * v))) ∧
      ¬ ((Represents a b (r * s) ∧ Represents a b (u * v)) ∧
          (Represents a b (r * v) ∧ Represents a b (s * u))) ∧
      ¬ ((Represents a b (r * u) ∧ Represents a b (s * v)) ∧
          (Represents a b (r * v) ∧ Represents a b (s * u)))

theorem main : ¬ Good 22 21 := by sorry

end OMA.S_mo_224953
