import OMAStatements.S_mo_201980
import Mathlib.Tactic

-- Completing two squares bounds each coordinate independently of the exponent.
private theorem bound (x y z : ℕ) (h : x ^ 4 + y ^ 4 + z ^ 4 ≤ 8 * x * y * z) : z ≤ 2 := by
  have hz : z ^ 4 ≤ 8 * z ^ 2 := by
    nlinarith [two_mul_le_add_sq (x ^ 2) (y ^ 2), two_mul_le_add_sq (x * y) (2 * z)]
  by_contra! large
  have hz9 := Nat.pow_le_pow_left large 2
  nlinarith [Nat.mul_le_mul_right (z ^ 2) hz9]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201980.main) := by
  rintro ⟨k, hk, n, hn, x, y, z, hx, hy, hz, eq⟩
  simp at hk
  have h : x ^ 4 + y ^ 4 + z ^ 4 ≤ 8 * x * y * z := calc
    _ ≤ x ^ n + y ^ n + z ^ n := by gcongr
    _ ≤ _ := by rw [eq]; gcongr; omega
  have := bound x y z h
  have := bound z x y (by linarith only [h])
  have := bound y z x (by linarith only [h])
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := Nat.one_le_pow d 2 (by decide)
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    norm_num [pow_add] at eq <;> omega
