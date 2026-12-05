import Mathlib

/-!
# MO 79463: class number of `ℚ(√(3·2^n + 1))`

Source: https://mathoverflow.net/questions/79463
Credit: @antonumias24-tech

The question. Numerical evidence (pari/gp, `6 ≤ n ≤ 110`) suggests that the class number of the
quadratic field `ℚ(√(3·2^n + 1))` is `O(n)`, while its discriminant is of order `2^n`. Is it?

Translation choices.
* `ℚ(√d)` is the splitting field over `ℚ` of `X² - d`. When `3·2^n + 1` is a square (`n = 3, 4`) this
  is `ℚ` itself, of class number `1`, which does not affect an `O(n)` bound.
* `O(n)` is read as: there is a real constant `C` with `h(ℚ(√(3·2^n + 1))) ≤ C·n` for every `n ≥ 1`.
* `main` states the expected answer (yes); it transcribes the question and is not a claim that it holds.
-/

namespace OMA.S_mo_79463

open Polynomial

/-- The field `ℚ(√d)`, as the splitting field of `X² - d` over `ℚ`. -/
abbrev QF (d : ℕ) : Type := (X ^ 2 - C (d : ℚ) : ℚ[X]).SplittingField

/-- `ℚ(√d)` is a number field. -/
noncomputable instance (d : ℕ) : NumberField (QF d) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (QF d)).injective
  to_finiteDimensional := inferInstance

/-- The class number of `ℚ(√(3·2^n + 1))` is `O(n)`. -/
theorem main : ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n →
    (NumberField.classNumber (QF (3 * 2 ^ n + 1)) : ℝ) ≤ c * n := by
  sorry

end OMA.S_mo_79463
