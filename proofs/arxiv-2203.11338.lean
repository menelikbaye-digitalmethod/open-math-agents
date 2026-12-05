import OMAStatements.S_arxiv_2203_11338
import Mathlib

open Real Set MeasureTheory OMA.S_arxiv_2203_11338

namespace ToeplitzGap

noncomputable def w (x : ℝ) := |x| - π / 2 + (if |x| ≤ π / 2 then -1 else 1)

private theorem on_left : EqOn w (fun x => x - π / 2 - 1) (uIoo 0 (π/2)) := by
  rw [uIoo_of_le (by positivity)]
  intro x hx
  simp only [mem_Ioo] at hx
  simp [w,abs_of_pos hx.1, hx.2.le,sub_eq_add_neg]

private theorem on_right : EqOn w (fun x => x - π / 2 + 1) (uIoo (π/2) π) := by
  rw [uIoo_of_le (by linarith [pi_pos])]
  intro x hx
  simp only [mem_Ioo] at hx
  simp [w,abs_of_pos (lt_trans (by positivity) hx.1),not_le.mpr hx.1]

private theorem left_int : IntervalIntegrable w volume 0 (π/2) := by
  apply (intervalIntegrable_congr_uIoo on_left).2
  exact (by fun_prop : Continuous (fun x : ℝ => x - π/2 - 1)).intervalIntegrable _ _

private theorem right_int : IntervalIntegrable w volume (π/2) π := by
  apply (intervalIntegrable_congr_uIoo on_right).2
  exact (by fun_prop : Continuous (fun x : ℝ => x - π/2 + 1)).intervalIntegrable _ _

theorem mean_zero : (∫ x in 0..π, w x) = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals left_int right_int,
    intervalIntegral.integral_congr_uIoo on_left, intervalIntegral.integral_congr_uIoo on_right]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => x - π / 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable
  simp_rw [intervalIntegral.integral_sub (hint _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (hint _ _) intervalIntegrable_const]
  simp [intervalIntegral.integral_sub, continuous_id.intervalIntegrable, integral_id, smul_eq_mul]
  <;> ring

theorem order_w : StrictMonoOn w (Ioo 0 π) := by
  intro x hx y hy hxy
  simp only [w,abs_of_pos hx.1,abs_of_pos hy.1]
  split_ifs <;> linarith

theorem misses_zero {x : ℝ} (hx : x ∈ Ioo 0 π) : w x ≠ 0 := by
  simp only [w,abs_of_pos hx.1]
  split_ifs <;> linarith

end ToeplitzGap

open ToeplitzGap

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2203_11338.main) := by
  intro h
  obtain ⟨ρ, _, hall⟩ := h w
  have hw : symbol w := ⟨by intro x _; simp [w],left_int.trans right_int⟩
  obtain ⟨K,C,_,hK⟩ := hall w (fun _ => 1) hw ⟨by simp,intervalIntegrable_const⟩
    (by simp) (by simp) order_w
  obtain ⟨s,_,hs,hdet,_⟩ := hK 1 (by decide)
  have he := hdet 0
  simp [Matrix.det_fin_one, toeplitz, mean_zero, pi_ne_zero] at he
  exact misses_zero (hs 0) he.symm
