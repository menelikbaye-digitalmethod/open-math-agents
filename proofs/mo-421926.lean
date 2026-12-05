import OMAStatements.S_mo_421926
import Mathlib

/-!
# MO 421926: the eight representations `5 = x² + y²`

The count of representations in the box `[-2, 2]²` is checked by `decide`. Every representation
lies in that box, since `x² ≤ 5` and `y² ≤ 5`.
-/

namespace OMA.P421926

open OMA.S_mo_421926

theorem main' : reps.card = 8 ∧ ∀ x y : ℤ, x^2+y^2=5 →
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by
  refine ⟨by decide, ?_⟩
  intro x y h
  have hx : x ^ 2 ≤ 5 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ 5 := by nlinarith [sq_nonneg x]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end OMA.P421926

theorem OMA.solution : type_of% @OMA.S_mo_421926.main := OMA.P421926.main'
