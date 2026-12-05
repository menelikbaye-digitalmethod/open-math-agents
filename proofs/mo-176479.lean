import OMAStatements.S_mo_176479
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_176479

/- At the zero factors the change in the predicted value along any direction
   is quadratic in the interpolation parameter. The required loss decrease
   toward an exact factorization is linear. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176479.main) := by
  intro h
  let X : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
  let y : Fin 1 → ℝ := fun _ => 1
  let u : Factors 1 1 := (0, 0)
  let v : Factors 1 1 := (fun _ _ => 1, fun _ => 1)
  obtain ⟨η, hη⟩ := h 1 1 1 1 (by decide) X y
  let k := (η u v).1 0 0 * (η u v).2 0
  have loss_one (z : Factors 1 1) : loss X y z = (1 - z.1 0 0 * z.2 0) ^ 2 := by
    simp only [loss, y, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton]
    change (1 - (X * z.1) 0 0 * z.2 0) ^ 2 = _
    rw [Matrix.mul_apply]
    simp [X]
  have loss_u : loss X y u = 1 := by simp [loss_one, u]
  have loss_v : loss X y v = 0 := by simp [loss_one, v]
  have loss_move (t : ℝ) : loss X y (u + t • η u v) = (1 - t ^ 2 * k) ^ 2 := by
    rw [loss_one]
    change (1 - (0 + t * (η u v).1 0 0) * (0 + t * (η u v).2 0)) ^ 2 = _
    dsimp only [k]
    ring
  let t : ℝ := 1 / (1 + 4 * |k|)
  have denom : 0 < 1 + 4 * |k| := by positivity
  have tpos : 0 < t := by exact one_div_pos.mpr denom
  have tle : t ≤ 1 := by
    exact (div_le_one denom).2 (by linarith [abs_nonneg k])
  have ht_mul : t * (1 + 4 * |k|) = 1 := by
    dsimp [t]
    field_simp
  have hbound : 2 * t * k ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (le_abs_self k) tpos.le
    nlinarith
  have hineq := hη u v t tpos.le tle
  rw [loss_move, loss_u, loss_v, mul_zero, zero_add, mul_one] at hineq
  have hscaled := mul_le_mul_of_nonneg_left hbound tpos.le
  nlinarith [sq_nonneg (t ^ 2 * k)]
