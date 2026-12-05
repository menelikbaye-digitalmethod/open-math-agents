import OMAStatements.S_mo_380253
import Mathlib

open OMA.S_mo_380253

def mo380253_t (m : ℕ) : ℕ := [1, 1, 3, 12, 55, 273, 1428, 7752, 43263].getD m 0

theorem mo380253_choose : ∀ m, m ≤ 8 → Nat.choose (3 * m) m = mo380253_t m * (2 * m + 1) := by
  intro m hm
  interval_cases m <;> rw [Nat.choose_eq_factorial_div_factorial (by norm_num)] <;> decide

theorem mo380253_T : ∀ m, m ≤ 8 → T m = (mo380253_t m : ℚ) := by
  intro m hm
  unfold T
  rw [mo380253_choose m hm]
  push_cast
  have : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem mo380253_mat (n : ℕ) (hn : n ≤ 5) :
    (Matrix.of fun i j : Fin n => T (i.val + j.val)) =
      Matrix.of fun i j : Fin n => ((mo380253_t (i.val + j.val) : ℕ) : ℚ) := by
  ext i j
  simp only [Matrix.of_apply]
  exact mo380253_T _ (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_380253.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  rw [mo380253_mat n hn.2]
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;>
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.prod_range_succ, Nat.factorial,
      mo380253_t, Fin.succAbove] <;> norm_num
