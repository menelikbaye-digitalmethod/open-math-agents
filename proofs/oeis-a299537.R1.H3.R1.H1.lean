import OMAReductions.R_oeis_a299537_R1_H3_R1
import Mathlib

open OMA.S_oeis_a299537
/-! Each `n ≤ 1000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a299537_R1_H3_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exact ⟨2, 0, 0, 0, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 1, 2, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 1, 4, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 4, 4, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 3, 6, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 1, 4, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 0, 6, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 6, 9, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 4, 5, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 2, 8, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 5, 14, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 0, 15, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 8, 16, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 8, 17, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 4, 19, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 10, 16, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 11, 20, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 16, 19, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 6, 24, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 7, 26, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 7, 28, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 14, 24, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 13, 28, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 1, 32, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 24, 24, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 16, 31, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 3, 36, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 12, 36, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 19, 34, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 9, 24, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 10, 40, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 9, 42, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 5, 44, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 2, 8, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 21, 42, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 32, 37, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 24, 30, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 14, 49, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 12, 51, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 22, 48, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 31, 44, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 7, 56, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 6, 48, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 20, 49, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 4, 55, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 40, 46, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 11, 62, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 11, 64, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 16, 64, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 16, 65, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 28, 63, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 36, 60, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨26, 2, 35, 56, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 9, 72, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 8, 58, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 24, 71, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 12, 69, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 40, 66, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 28, 73, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 16, 79, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 24, 78, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 18, 81, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 24, 75, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 40, 16, 74, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 13, 86, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 36, 81, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 56, 70, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 23, 88, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 11, 92, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 8, 82, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨26, 2, 8, 91, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 16, 95, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 18, 96, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 31, 94, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 28, 97, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 20, 100, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 20, 101, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 31, 100, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 58, 88, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 25, 104, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 51, 96, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 34, 104, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 46, 101, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 9, 108, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 46, 104, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 15, 114, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 13, 116, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 80, 86, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 66, 99, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 83, 88, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 40, 106, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 22, 121, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 28, 119, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 30, 64, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 25, 124, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 44, 121, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 0, 126, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 32, 127, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 65, 116, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 38, 128, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 69, 116, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 40, 131, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 22, 136, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 53, 128, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 19, 136, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 56, 130, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 29, 140, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 15, 144, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 24, 144, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 17, 146, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 17, 148, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 96, 106, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 54, 141, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 44, 143, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 54, 144, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 39, 150, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 71, 140, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 40, 146, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨26, 2, 24, 155, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 24, 159, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 56, 152, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 31, 160, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 56, 155, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 112, 122, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 91, 140, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 91, 140, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 90, 144, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 26, 169, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 55, 164, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 72, 158, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 61, 164, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 17, 176, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 0, 30, 120, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 10, 31, 176, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 52, 173, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 64, 170, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 19, 182, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 19, 184, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 26, 184, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 80, 169, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 116, 149, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 46, 184, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 83, 172, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 35, 188, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 126, 144, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 86, 175, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 17, 196, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 28, 196, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 28, 197, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 31, 196, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 24, 198, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 40, 199, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 116, 169, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 40, 56, 194, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 35, 204, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 17, 208, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 64, 200, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 10, 136, 161, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 19, 212, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 112, 182, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 116, 181, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 115, 184, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 40, 214, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 25, 216, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 44, 215, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 50, 216, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 21, 222, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 21, 224, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 66, 216, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 30, 225, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 52, 223, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 26, 224, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 94, 211, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 60, 225, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 154, 176, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 71, 224, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 77, 224, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 50, 208, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 52, 233, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 152, 187, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 30, 240, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 49, 238, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 44, 241, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 144, 170, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 76, 235, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 49, 244, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 38, 224, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 37, 248, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 21, 252, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 88, 238, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 29, 252, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 104, 235, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 32, 256, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 81, 246, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 127, 228, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 64, 250, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 51, 258, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 56, 259, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 6, 264, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 23, 266, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 51, 264, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 34, 264, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 148, 227, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 32, 271, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 66, 264, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 136, 239, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 140, 239, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 80, 266, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 74, 269, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 139, 244, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 74, 272, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 41, 280, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 125, 256, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 142, 248, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 100, 269, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 32, 287, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 120, 264, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 34, 289, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 12, 291, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 76, 284, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨8, 8, 79, 284, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 23, 296, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 48, 294, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 167, 248, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 73, 292, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 200, 226, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 125, 276, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 211, 220, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 34, 304, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 136, 275, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 32, 147, 268, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 214, 224, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 43, 308, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 160, 269, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 10, 296, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 25, 314, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 25, 316, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 40, 46, 312, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 83, 308, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 16, 319, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 144, 288, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 161, 280, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 156, 285, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 36, 324, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 36, 325, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 88, 317, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 40, 326, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 95, 316, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 105, 316, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 62, 328, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 114, 315, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 87, 324, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 18, 336, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 152, 303, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 36, 339, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 144, 310, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 37, 340, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 25, 344, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 128, 182, 232, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨5, by norm_num⟩⟩
  · exact ⟨2, 2, 224, 265, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 107, 332, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 104, 334, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 59, 346, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 149, 320, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 194, 296, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 64, 349, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 59, 352, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 84, 348, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 92, 347, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 84, 351, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 0, 42, 336, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 38, 361, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 51, 360, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 162, 328, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 27, 366, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 76, 361, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 46, 352, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 111, 354, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 164, 335, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 118, 352, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 61, 370, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 25, 376, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 38, 376, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 152, 347, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 61, 376, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 112, 350, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 116, 365, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 61, 380, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 158, 352, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 92, 375, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 68, 383, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 140, 364, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨8, 8, 47, 388, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 95, 380, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 38, 392, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 56, 391, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 27, 396, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 130, 376, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 101, 386, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 24, 399, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 40, 400, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 162, 369, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨128, 0, 100, 371, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 202, 352, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 126, 387, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 84, 399, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 56, 406, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 183, 368, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 117, 396, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 270, 296, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 269, 316, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 40, 415, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 48, 414, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 227, 352, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 287, 308, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 70, 416, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 29, 422, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 29, 424, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 26, 424, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 32, 425, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 172, 393, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 184, 386, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 292, 317, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 105, 420, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 272, 338, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨122, 2, 84, 409, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨122, 2, 55, 416, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 40, 102, 424, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨26, 2, 179, 400, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 121, 424, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 200, 394, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 42, 441, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 89, 436, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 302, 328, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 94, 437, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 84, 441, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 94, 440, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 223, 392, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 29, 452, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 200, 394, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 236, 389, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 104, 445, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 42, 456, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 134, 439, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 308, 343, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 104, 450, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 245, 392, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 91, 456, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 96, 456, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 241, 400, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 96, 459, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 74, 464, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 53, 468, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 168, 441, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 136, 454, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 101, 464, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 61, 472, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 200, 434, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 69, 474, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 236, 419, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 30, 480, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 31, 482, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 69, 480, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 44, 484, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 44, 485, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 151, 464, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 120, 474, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 53, 488, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 65, 488, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 32, 62, 488, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 204, 451, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 325, 376, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 94, 488, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 248, 433, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 44, 499, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 176, 470, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 284, 415, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 199, 464, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 182, 472, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 71, 502, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 148, 487, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 72, 494, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨26, 2, 221, 460, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 31, 512, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 2, 512, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 64, 511, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 3, 516, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 230, 464, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 10, 349, 384, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 19, 520, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 64, 518, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 136, 505, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 5, 524, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 40, 514, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 55, 524, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 112, 517, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 144, 510, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 46, 529, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 269, 460, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 112, 522, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 40, 119, 520, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 92, 529, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 0, 24, 522, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨26, 2, 100, 529, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 204, 501, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 104, 530, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 146, 523, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 31, 544, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 104, 536, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 33, 546, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 104, 539, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 40, 70, 544, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 347, 428, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 320, 451, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 144, 534, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 249, 496, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 168, 531, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨488, 8, 16, 270, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨5, by norm_num⟩⟩
  · exact ⟨8, 8, 233, 508, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 184, 529, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 46, 560, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 145, 544, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 97, 556, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 376, 410, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 106, 557, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 176, 541, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 106, 560, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨26, 2, 40, 569, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 11, 572, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 82, 568, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 164, 551, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 33, 576, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 48, 576, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 48, 577, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 68, 577, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 172, 556, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 59, 580, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 169, 560, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 232, 538, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 275, 508, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 388, 443, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 136, 574, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 10, 339, 484, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 48, 591, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 256, 536, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 241, 544, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 13, 596, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 182, 560, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 292, 523, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 103, 592, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 376, 470, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 154, 583, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 23, 604, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 392, 462, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 115, 596, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 289, 536, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 416, 446, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 272, 547, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 380, 481, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 400, 454, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 35, 614, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 35, 616, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 202, 584, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 208, 583, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 211, 584, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨416, 32, 110, 448, by norm_num, Or.inr (⟨3, by norm_num⟩), ⟨5, by norm_num⟩⟩
  · exact ⟨2, 2, 61, 620, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 15, 624, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 32, 142, 608, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 50, 625, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 292, 557, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 86, 624, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 172, 607, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 79, 628, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 22, 632, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 256, 581, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 367, 520, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 320, 542, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 266, 581, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 107, 632, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 50, 640, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 61, 640, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 35, 644, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 218, 608, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 124, 635, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 129, 636, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 0, 96, 630, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 72, 647, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 260, 599, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 162, 632, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 114, 645, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 17, 656, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 72, 654, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 81, 654, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 292, 593, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 464, 470, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 321, 580, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 81, 660, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 256, 614, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 160, 647, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 131, 656, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 176, 638, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 332, 583, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨128, 0, 129, 648, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 322, 592, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 289, 610, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 35, 676, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 52, 676, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 52, 677, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 116, 671, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 0, 72, 666, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 295, 616, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 164, 665, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 482, 488, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 37, 686, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 37, 688, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 0, 104, 670, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨26, 2, 340, 601, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 52, 691, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 128, 682, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 316, 619, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 245, 652, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 42, 696, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 166, 679, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 437, 548, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 174, 680, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 10, 52, 701, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 496, 501, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 114, 696, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 65, 704, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 92, 703, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 454, 544, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 453, 548, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 133, 700, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 304, 646, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 224, 679, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 37, 716, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 226, 680, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 92, 713, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 248, 677, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 192, 696, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨8, 8, 365, 624, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 76, 721, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 80, 714, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 189, 702, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 79, 724, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 456, 570, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 54, 729, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 391, 620, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 152, 718, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 269, 684, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 108, 729, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 194, 712, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 127, 728, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 44, 739, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 278, 680, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨104, 8, 185, 712, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 419, 616, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 54, 744, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 199, 720, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 37, 748, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 94, 744, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 67, 748, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 196, 727, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 368, 658, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 224, 721, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 287, 700, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 406, 640, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 314, 691, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 512, 563, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 152, 746, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 39, 762, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 244, 725, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 238, 728, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 174, 747, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 472, 607, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 450, 624, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 161, 754, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 511, 580, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 124, 764, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 379, 676, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 124, 767, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 72, 774, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 487, 608, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 136, 769, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 136, 770, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 10, 228, 749, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 376, 689, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 56, 784, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 56, 785, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 388, 687, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 326, 712, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 257, 748, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 39, 792, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 0, 246, 744, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 89, 790, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 108, 789, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 526, 600, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 126, 789, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 56, 799, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 126, 792, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 80, 799, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 136, 793, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 40, 214, 776, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 420, 689, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 76, 805, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 0, 80, 806, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 10, 56, 809, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 165, 796, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 98, 808, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 173, 796, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 56, 815, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 80, 814, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 65, 816, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 31, 820, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 32, 394, 720, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 140, 811, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 25, 824, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 328, 758, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 10, 140, 815, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 167, 812, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 344, 754, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 91, 826, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 341, 760, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 446, 704, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 449, 704, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 91, 832, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨488, 8, 410, 544, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨5, by norm_num⟩⟩
  · exact ⟨122, 2, 232, 797, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 201, 816, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 280, 794, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 41, 842, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 41, 844, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 472, 702, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 52, 845, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 116, 841, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 126, 840, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 140, 839, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 116, 845, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 352, 778, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 430, 739, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨128, 0, 324, 783, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 0, 58, 856, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 137, 848, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 495, 704, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 208, 830, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 269, 820, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 240, 831, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨104, 8, 224, 830, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨8, 8, 445, 744, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 332, 803, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 40, 150, 856, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 548, 677, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 41, 872, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 504, 714, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 186, 855, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 265, 836, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 190, 856, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 314, 821, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 344, 811, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 50, 880, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 256, 845, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 84, 881, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 272, 842, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨26, 2, 80, 883, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 173, 872, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 294, 840, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 2, 73, 888, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 580, 679, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 168, 878, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 409, 796, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 89, 892, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 40, 184, 878, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 10, 559, 704, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 127, 892, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 60, 900, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 134, 893, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 104, 899, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 134, 896, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 153, 894, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 116, 901, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 386, 824, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 413, 812, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 280, 869, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 32, 338, 848, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨26, 2, 263, 876, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 60, 915, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 240, 886, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 148, 907, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨128, 0, 44, 911, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨32, 0, 168, 906, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 200, 901, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 160, 911, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨104, 8, 14, 920, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 0, 43, 926, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 43, 928, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 136, 920, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨26, 2, 460, 809, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 136, 923, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 324, 876, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 2, 539, 764, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 197, 916, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 250, 904, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 311, 886, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 247, 908, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 40, 98, 936, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨104, 8, 20, 937, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 220, 919, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 352, 878, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 148, 935, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 428, 847, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 106, 944, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 179, 934, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 35, 952, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨32, 0, 134, 944, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 56, 953, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 43, 956, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 430, 856, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 388, 877, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 592, 757, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 0, 222, 936, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨2, 0, 62, 961, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 8, 131, 956, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 484, 836, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨8, 8, 145, 956, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 124, 961, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨128, 0, 54, 960, by norm_num, Or.inl (⟨4, by norm_num⟩), ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 88, 967, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 219, 948, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨8, 8, 152, 962, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 636, 739, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 10, 43, 976, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 224, 952, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exact ⟨2, 0, 159, 966, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 136, 971, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 650, 736, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 0, 99, 978, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨2, 2, 496, 851, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨32, 0, 54, 984, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 360, 919, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨8, 0, 99, 984, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exact ⟨488, 8, 434, 744, by norm_num, Or.inr (⟨2, by norm_num⟩), ⟨5, by norm_num⟩⟩
  · exact ⟨2, 2, 77, 988, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨2, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨32, 0, 31, 992, by norm_num, Or.inl (⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 62, 992, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨2, 10, 400, 911, by norm_num, Or.inl (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
  · exact ⟨26, 2, 152, 985, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨8, 8, 560, 826, by norm_num, Or.inl (⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exact ⟨26, 2, 340, 939, by norm_num, Or.inr (⟨1, by norm_num⟩), ⟨3, by norm_num⟩⟩
  · exfalso; exact h1 (by norm_num)
