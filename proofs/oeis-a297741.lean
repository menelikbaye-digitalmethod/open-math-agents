import OMAStatements.S_oeis_a297741
import Mathlib

open OMA.S_oeis_a297741 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a297741.main) := by
  rintro ⟨h1, h2, -⟩
  have c (k : ℕ) : coefficient k = a k := by simp [coefficient]
  have g := h2 13
  have := h1 10 (by norm_num)
  have := h1 11 (by norm_num)
  have := h1 12 (by norm_num)
  have := h1 13 (by norm_num)
  rw [show ((13 : ℕ) : ℤ) - 1 = (12 : ℕ) by norm_num, show ((13 : ℕ) : ℤ) - 2 = (11 : ℕ) by norm_num,
    show ((13 : ℕ) : ℤ) - 3 = (10 : ℕ) by norm_num, c, c, c, c, show numerator 13 = 4 from rfl] at g
  generalize a 10 = x at *
  generalize a 11 = y at *
  generalize a 12 = z at *
  generalize a 13 = w at *
  push_cast at *
  linarith
