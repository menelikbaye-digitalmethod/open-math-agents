import OMAStatements.S_mo_397903
import Mathlib
open OMA.S_mo_397903 Set
open scoped Interval
theorem OMA.solution : type_of% @OMA.S_mo_397903.main := by
 intro F r a b m q K hab hm hq _ _ _ _ _ _ hu hv hang hrate
 have cj : Continuous (Function.uncurry (J F)) := by
  change Continuous (fun p : ℝ × ℝ => Real.sqrt (‖Function.uncurry (U F) p‖^2 * ‖Function.uncurry (V F) p‖^2 - inner ℝ (Function.uncurry (U F) p) (Function.uncurry (V F) p)^2))
  fun_prop
 let g := fun t => m*q*(‖V F a t‖ + ‖V F b t‖ - K*(b-a))/2
 have cv (s : ℝ) : Continuous (V F s) := hv.comp (Continuous.prodMk_right s)
 have cg : Continuous g := by dsimp [g]; fun_prop
 have hi (s) (hs : s ∈ Icc a b) : (∫ t in (0:ℝ)..1, g t) ≤ ∫ t in (0:ℝ)..1, J F s t := by
  apply intervalIntegral.integral_mono_on (by norm_num) (cg.intervalIntegrable _ _) ((cj.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)
  intro t ht
  obtain ⟨h1,h2⟩ := hang s hs t ht
  have h3 := (abs_le.mp (hrate a ⟨le_rfl,hab.le⟩ s hs t ht)).2
  have h4 := (abs_le.mp (hrate b ⟨hab.le,le_rfl⟩ s hs t ht)).2
  rw [abs_of_nonpos (sub_nonpos.mpr hs.1)] at h3
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at h4
  have hx : ‖V F a t‖ + ‖V F b t‖ - K*(b-a) ≤ 2*‖V F s t‖ := by linarith
  have hy := mul_le_mul_of_nonneg_left hx (mul_pos hm hq).le
  change m*q*_ / 2 ≤ Real.sqrt _
  apply le_trans _ (Real.le_sqrt_of_sq_le (x := q*‖U F s t‖*‖V F s t‖) (by nlinarith only [h2]))
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hq.le) (norm_nonneg (V F s t))
  linarith
 have hj := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cj 0 1 (μ := MeasureTheory.volume)
 have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le (continuous_const.intervalIntegrable a b) (hj.intervalIntegrable a b) hi
 rw [intervalIntegral.integral_const] at hh
 simp only [smul_eq_mul] at hh
 change (b-a)* (∫ t in (0:ℝ)..1, m*q*(‖V F a t‖ + ‖V F b t‖ - K*(b-a))/2) ≤ area F a b at hh
 rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_const] at hh
 · simp only [sub_zero, smul_eq_mul, one_mul] at hh
   unfold L
   linarith
 all_goals first | exact (cv _).norm.intervalIntegrable _ _ | exact ((cv _).norm.add (cv _).norm).intervalIntegrable _ _ | exact continuous_const.intervalIntegrable _ _
