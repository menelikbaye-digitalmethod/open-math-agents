import OMAStatements.S_mo_510869
import Mathlib

/-!
The point `(x, y, z) = (-2, 2, -1)`: `(-2)³ + 2³ = 0 = (-1)³ + 1`, `xyz = 4 = 2²`, the negative
numbers `-2` and `-1` are not squares, and `2` is not a square in `ℚ` (`Rat.isSquare_iff`:
its numerator `2` is not a square in `ℤ`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-2, 2, -1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]
  · rw [Rat.isSquare_iff]
    rintro ⟨h, -⟩
    have : (2 : ℚ).num = 2 := rfl
    rw [this] at h
    obtain ⟨r, hr⟩ := h
    have h1 : r ≤ 1 := by nlinarith
    have h2 : -1 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr
  · rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]
