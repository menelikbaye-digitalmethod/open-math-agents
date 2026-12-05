import OMAReductions.R_opg_strange_series_R1

open OMA.S_opg_strange_series in
theorem OMA.solution : OMA.R_opg_strange_series_R1.H1 := by
  intro n _ _ _ _ _
  have a : ∀ x, x % 2 = 0 → x ≠ 1 → f x = x / 2 := by simp_all [f]
  have b : ∀ x, x % 2 = 1 → x ≠ 1 → f x = 3 * x + 1 := by simp_all [f]
  (obtain h | h | h | h | h : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 3 ∨ n % 32 = 11 ∨ n % 32 = 23 := by omega) <;>
    [use 1; use 3; use 6; use 8; use 8] <;> simp (disch := omega) [a, b] <;> omega
