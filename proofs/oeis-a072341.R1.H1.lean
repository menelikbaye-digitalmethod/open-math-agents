import OMAReductions.R_oeis_a072341_R1

-- Step oeis-a072341.R1.H1: the finite range n ≤ 60, checked case by case.
-- Credit: @TKainZero

open OMA.S_oeis_a072341

theorem OMA.solution : OMA.R_oeis_a072341_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨1, by norm_num, by rw [show sigma 1 = 1 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 2 = 3 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 3 = 4 from by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 4 = 7 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 5 = 6 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 6 = 12 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 7 = 8 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 8 = 15 from by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 9 = 13 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 10 = 18 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 11 = 12 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 12 = 28 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 13 = 14 from by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 14 = 24 from by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 15 = 24 from by decide]; norm_num⟩
  · exact ⟨10, by norm_num, by rw [show sigma 16 = 31 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 17 = 18 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 18 = 39 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 19 = 20 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 20 = 42 from by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 21 = 32 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 22 = 36 from by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 23 = 24 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 24 = 60 from by decide]; norm_num⟩
  · exact ⟨10, by norm_num, by rw [show sigma 25 = 31 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 26 = 42 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 27 = 40 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 28 = 56 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 29 = 30 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 30 = 72 from by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 31 = 32 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 32 = 63 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 33 = 48 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 34 = 54 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 35 = 48 from by decide]; norm_num⟩
  · exact ⟨6, by norm_num, by rw [show sigma 36 = 91 from by decide]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [show sigma 37 = 38 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 38 = 60 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 39 = 56 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 40 = 90 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 41 = 42 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 42 = 96 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 43 = 44 from by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 44 = 84 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 45 = 78 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 46 = 72 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 47 = 48 from by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 48 = 124 from by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 49 = 57 from by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 50 = 93 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 51 = 72 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 52 = 98 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 53 = 54 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 54 = 120 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 55 = 72 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 56 = 120 from by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 57 = 80 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 58 = 90 from by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 59 = 60 from by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 60 = 168 from by decide]; norm_num⟩
