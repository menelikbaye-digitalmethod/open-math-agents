import Mathlib

/-!
# The equation x^p + y^q = (x + y)^r: parametrization and listed solutions

The question asks whether x^p + y^q = (x + y)^r in integers with p, q, r >= 2
is completely solved, and records some explicit solutions. This statement
formalizes only the explicit facts given in the question, not the
classification: (1) the two listed integer solutions (104, -91) and
(19005, -18824) of the case (p, q, r) = (3, 3, 5); (2) the parametrization for
(p, q, r) = (n, n, n + 1): for rational s and t = 1 - s the pair
x = t (s^n + t^n), y = s (s^n + t^n) satisfies x^n + y^n = (x + y)^(n + 1).

Source: https://mathoverflow.net/questions/77022

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_77022

theorem main :
    ((104 : ℤ) ^ 3 + (-91) ^ 3 = (104 + (-91)) ^ 5 ∧
      (19005 : ℤ) ^ 3 + (-18824) ^ 3 = (19005 + (-18824)) ^ 5) ∧
    (∀ (n : ℕ) (s : ℚ),
      let t : ℚ := 1 - s
      let x : ℚ := t * (s ^ n + t ^ n)
      let y : ℚ := s * (s ^ n + t ^ n)
      x ^ n + y ^ n = (x + y) ^ (n + 1)) := by sorry

end OMA.S_mo_77022
