import OMAStatements.S_mo_263443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263443.main := by
  intro a A ha hA ⟨c, hc⟩
  let r : ℝ := 2 * a^2 + 2
  have hr : 1 < r := by dsimp [r]; nlinarith [sq_nonneg a]
  have hr0 : r ≠ 0 := ne_of_gt (by linarith)
  have h2r0 : 2*r ≠ 0 := mul_ne_zero (by norm_num) hr0
  have hsq1 : (Real.sqrt (a^2+2))^2 = a^2+2 := Real.sq_sqrt (by positivity)
  have hsq2 : (Real.sqrt (3*a^2+4))^2 = 3*a^2+4 := Real.sq_sqrt (by positivity)
  have h1 := hc (Real.sqrt (a^2+2))
  have h2 := hc (Real.sqrt (3*a^2+4))
  rw [hsq1] at h1
  rw [hsq2] at h2
  have he1 : a^2+(a^2+2) = r := by dsimp [r]; ring
  have he2 : a^2+(3*a^2+4) = 2*r := by dsimp [r]; ring
  rw [he1] at h1
  rw [he2] at h2
  have hl : 0 < Real.log r := Real.log_pos hr
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_mul (by norm_num) hr0] at h2
  field_simp at h1 h2
  have hd : 0 < r * (Real.log r + 2 * Real.log 2) := mul_pos (by linarith) (by linarith)
  have hz : (1+c) * (r * (Real.log r + 2 * Real.log 2)) = 0 := by nlinarith [h1, h2]
  have hc1 : c = -1 := by
    have := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hd)
    linarith
  rw [hc1] at h1
  have hprod : A * a = 0 := by nlinarith [h1]
  exact (mul_ne_zero hA (ne_of_gt ha)) hprod
