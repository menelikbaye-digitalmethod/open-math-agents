import OMAStatements.S_mo_223661
import Mathlib


open OMA.S_mo_223661

theorem OMA.solution : type_of% @OMA.S_mo_223661.main := by
  intro n l _ hEven ρ hρ
  unfold zernike4 zernike2
  dsimp only
  have hEven' : Even ((n + 1) - (l + 1)) := by
    simpa [Nat.succ_sub_succ] using hEven
  have hα : ((n + 1) - (l + 1)) / 2 = (n - l) / 2 := by
    simp [Nat.succ_sub_succ]
  have hβ : ((n + 1) + (l + 1)) / 2 = (n + l) / 2 + 1 := by
    have h : (n + 1) + (l + 1) = (n + l) + 1 * 2 := by ring
    rw [h, Nat.add_mul_div_right]
    norm_num
  have hN : 2 * (n + 1) + 2 = 2 * n + 4 := by ring
  simp only [hEven, hEven', if_true, hα, hβ, hN]
  have hβ2 : ((↑((n + l) / 2 + 1) : ℝ) + 1) = (↑((n + l) / 2) : ℝ) + 2 := by
    push_cast
    ring
  have hl2 : ((↑(l + 1) : ℝ) + 1) = (↑l : ℝ) + 2 := by
    push_cast
    ring
  rw [hβ2, hl2]
  rw [pow_succ]
  field_simp [hρ]
  ring
