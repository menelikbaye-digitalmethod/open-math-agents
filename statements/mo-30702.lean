import Mathlib.Data.Real.Basic

/-!
# Unprovability of the Steiner-Lehmus theorem

Source: https://mathoverflow.net/questions/30702
Credit: @yhay81

The question asks whether Conway's claim that the Steiner-Lehmus theorem (a triangle with two
equal internal angle bisectors is isosceles) has no direct proof can itself be proven. A
comment says that Conway's article has a typo, and that the second form of the main equation
should be `(c - a) (a c^2 + (a^2 + 3ab + b^2) c + b^2 (a + b)) = 0`.

That correction is stated here. For a triangle with side lengths `a, b, c` (opposite the
vertices `A, B, C`), the internal bisectors from `A` and `C` have squared lengths
`t_A^2 = b c (1 - (a / (b + c))^2)` and `t_C^2 = a b (1 - (c / (a + b))^2)`, by the standard
bisector length formula. The main equation `t_A^2 = t_C^2` is used here in this algebraic form;
the formula itself is not derived from Euclidean geometry. Stated: for positive reals `a, b, c`
the main equation is equivalent to the comment's corrected second form, and hence forces
`a = c` (the algebraic form of the Steiner-Lehmus theorem).

Not stated here: the question itself (whether there is no direct proof), which is not a
precise mathematical claim, and Conway's original (misprinted) form.
-/

namespace OMA.S_mo_30702

/-- For positive `a, b, c`: the bisectors from `A` and `C` have equal length iff
`(c - a) (a c^2 + (a^2 + 3ab + b^2) c + b^2 (a + b)) = 0`, and then `a = c`. -/
theorem main :
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      ((b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
          (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0) ∧
        (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2) → a = c) := by
  sorry

end OMA.S_mo_30702
