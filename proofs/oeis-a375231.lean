import OMAStatements.S_oeis_a375231
import Mathlib

open OMA.S_oeis_a375231

/-! The statement fails at `n = 1`: `a 1 = balanced 1 = 1 + 1 = 2`, while the `1 × 1` checkerboard
matrix is `[1]`, with permanent `1`. (The two sides agree after shifting the index by one.) -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375231.main) := by
  intro h
  have h1 := h 1
  have ha : a 1 = 2 := by decide
  have hp : (checker 1).permanent = 1 := by
    rw [Matrix.permanent_unique]
    rfl
  rw [ha, hp] at h1
  omega
