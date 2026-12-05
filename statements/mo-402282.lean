import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Algebraic curve with an elementary argument for finiteness of ℚ-points

Source: https://mathoverflow.net/questions/402282
Credit: @yhay81

The question asks for a smooth affine curve over `ℚ` of high genus, with a rational point, and
an elementary argument that it has only finitely many rational points. One comment suggests the
Fermat curves `x^n + y^n = 1`, and the next one (Wojowu) observes: "The `n = 4` case implies
all the cases with `4 ∣ n`, so it already gives an example where the degrees grow without
bound."

That observation is stated here in its concrete form: for every `n > 0` with `4 ∣ n`, the
rational points of `x^n + y^n = 1` are exactly the four points `(0, ±1)` and `(±1, 0)`.

Not stated here: the genus of these curves, Noam Elkies' example `y^2020 = x^3 - x`, and the
other suggestions in the comments.
-/

namespace OMA.S_mo_402282

/-- For `4 ∣ n`, `n > 0`, the only rational points of `x^n + y^n = 1` are `(0, ±1)`, `(±1, 0)`. -/
theorem main :
    ∀ n : ℕ, 0 < n → 4 ∣ n → ∀ x y : ℚ,
      x ^ n + y ^ n = 1 ↔ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)) := by
  sorry

end OMA.S_mo_402282
