import OMAStatements.S_mo_320282
import Mathlib

open OMA.S_mo_320282

theorem OMA.solution : type_of% @OMA.S_mo_320282.main := by
  intro n
  refine ⟨fun x => 2 * x, fun x y => x + y, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only at h
    have e : ((n : ZMod (2 * n + 1)) + 1) * 2 = 1 := by
      have h0 : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self _
      push_cast at h0
      linear_combination h0
    calc x = ((n : ZMod (2 * n + 1)) + 1) * (2 * x) := by linear_combination (-x) * e
      _ = ((n : ZMod (2 * n + 1)) + 1) * (2 * y) := by rw [h]
      _ = y := by linear_combination y * e
  · intro x y
    exact add_comm x y
  · intro x y z hyz h
    exact hyz (add_left_cancel h)
  · intro x y hxy
    constructor
    · intro h
      apply hxy
      linear_combination -h
    · intro h
      apply hxy
      linear_combination h
