import OMAReductions.R_oeis_a187808_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a187808_R1_H2_R1.H1 := by
  intro n _ _ _
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have : 3 ≤ m := by omega
  have : m ≤ 200 := by omega
  interval_cases m <;> [use 4; use 5; use 4; use 7; use 4; use 8; use 7; use 10; use 5; use 13; use 8; use 10; use 13; use 13; use 4; use 4; use 10; use 4; use 5; use 4; use 38; use 5; use 10; use 7; use 13; use 8; use 7; use 8; use 5; use 22; use 22; use 8; use 17; use 10; use 17; use 4; use 5; use 4; use 13; use 38; use 13; use 8; use 17; use 8; use 17; use 7; use 35; use 8; use 7; use 22; use 13; use 8; use 22; use 13; use 4; use 17; use 8; use 38; use 7; use 13; use 8; use 25; use 8; use 10; use 52; use 17; use 8; use 22; use 53; use 28; use 8; use 5; use 25; use 38; use 7; use 8; use 20; use 5; use 13; use 13; use 4; use 8; use 8; use 35; use 38; use 17; use 8; use 13; use 5; use 4; use 4; use 20; use 5; use 13; use 7; use 8; use 8; use 17; use 25; use 38; use 38; use 10; use 10; use 13; use 17; use 8; use 25; use 8; use 8; use 4; use 38; use 28; use 5; use 38; use 4; use 13; use 22; use 25; use 35; use 113; use 22; use 17; use 25; use 8; use 43; use 13; use 52; use 17; use 35; use 52; use 38; use 22; use 22; use 8; use 8; use 28; use 7; use 13; use 17; use 13; use 4; use 38; use 4; use 52; use 7; use 8; use 53; use 4; use 17; use 8; use 13; use 8; use 20; use 8; use 13; use 13; use 7; use 8; use 25; use 22; use 7; use 13; use 20; use 38; use 22; use 98; use 28; use 17; use 17; use 52; use 32; use 13; use 5; use 10; use 13; use 4; use 32; use 17; use 20; use 17; use 17; use 13; use 20; use 38; use 8; use 43; use 38; use 118; use 17; use 52; use 17; use 7; use 20; use 20; use 38; use 38; use 52; use 5] <;> norm_num
