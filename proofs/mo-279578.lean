import OMAStatements.S_mo_279578
import Mathlib

open MeasureTheory OMA.S_mo_279578
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_279578.main := by
  let w (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
  let ν : Measure (ℝ × ℝ) := Measure.sum fun k : ℕ => ENNReal.ofReal (w k) • Measure.dirac (0, (k : ℝ))
  have hw (k : ℕ) : 0 < w k := by dsimp [w]; positivity
  have hws : Summable w := by
    simpa only [w, pow_succ] using (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2)
  have hmass : (∑' k, ENNReal.ofReal (w k)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hw k).le) hws]
    simp only [w, pow_succ, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  have hcost (f : ℝ → ℝ) : cost ν f = ∑' k : ℕ, ENNReal.ofReal (w k) * ⨆ y : ℝ, ENNReal.ofReal (k * y - y * f y) := by
    simp [cost, ν, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  let v (k : ℕ) : ℝ := w k * ((k : ℝ) ^ 2 / 4)
  let C : ℝ := ∑' k, v k
  have hvs : Summable v := ((summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 8)).congr
    fun k => by simp only [v, w, pow_succ]; ring
  refine ⟨ν, ⟨by simpa [ν, Measure.sum_apply _ MeasurableSet.univ] using hmass⟩,
    by rw [Measure.sum_apply _ (measurableSet_eq_fun measurable_fst measurable_const)]; simpa [Measure.dirac_apply] using hmass,
    fun ⟨f, _, hmin⟩ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (f 1)
  let d := w k * (k - f 1)
  have hd : 0 < d := mul_pos (hw k) (sub_pos.mpr hk)
  have hlo : ENNReal.ofReal d ≤ cost ν f := by
    rw [hcost, show ENNReal.ofReal d = ENNReal.ofReal (w k) * ENNReal.ofReal (k - f 1) from ENNReal.ofReal_mul (hw k).le]
    refine le_trans (by gcongr; simpa using le_iSup (fun y : ℝ => ENNReal.ofReal (k * y - y * f y)) 1) (ENNReal.le_tsum k)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / d)
  let a : ℝ := n + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hup : cost ν (a * ·) ≤ ENNReal.ofReal (C / a) := by
    rw [hcost, show C / a = ∑' m, v m / a by simp [C, div_eq_mul_inv, tsum_mul_right],
      ENNReal.ofReal_tsum_of_nonneg (fun m => by dsimp [v]; positivity) (by simpa [div_eq_mul_inv] using hvs.mul_right a⁻¹)]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [show v m / a = w m * ((m : ℝ) ^ 2 / (4 * a)) by dsimp [v]; ring, ENNReal.ofReal_mul (hw m).le]
    gcongr; exact iSup_le fun y => ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg (2 * a * y - m)]))
  have hda : C / a < d := (div_lt_iff₀ ha).2 (by have h := (div_lt_iff₀ hd).1 hn; dsimp [a]; linarith only [h, hd])
  exact ((ENNReal.ofReal_lt_ofReal_iff hd).2 hda).not_ge (hlo.trans ((hmin (a * ·) (by fun_prop)).trans hup))
