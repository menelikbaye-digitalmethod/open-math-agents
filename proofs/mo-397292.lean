import OMAStatements.S_mo_397292
import Mathlib
open MeasureTheory Filter Topology
open scoped ENNReal
open OMA.S_mo_397292
theorem OMA.solution : type_of% @OMA.S_mo_397292.main := by
  intro D K V W u v δ c M hc hM hu hv hD gap hmin hδ hW hU hV
  have err (n : ℕ) (f : ℝ → ℂ) (hf : f ∈ D) : |energy K (W n) f - energy K V f| ≤ δ n := by
    obtain ⟨_, hs, hn, hi, hj⟩ := hD f hf
    unfold energy
    rw [add_sub_add_left_eq_sub, ← integral_sub (hj n) hi]
    calc
      _ ≤ ∫ x, |W n x * ‖f x‖ ^ 2 - V x * ‖f x‖ ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ x, δ n * ‖f x‖ ^ 2 := by
        apply integral_mono_ae ((hj n).sub hi).abs (hs.const_mul _)
        filter_upwards [hW n] with x hx
        simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
        exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = _ := by rw [integral_const_mul, hn, mul_one]
  have bound (n : ℕ) : (∫ x, ‖v n x - u x‖ ^ 2) ≤ 2 * δ n / c := by
    apply (le_div_iff₀ hc).2
    have A := (abs_le.mp (err n u hu)).2
    have B := (abs_le.mp (err n (v n) (hv n))).1
    linarith [gap _ (hv n), hmin n u hu]
  have meas (n k : ℕ) : AEStronglyMeasurable (fun x => ‖v n x - u x‖ ^ k) volume := (((hD _ (hv n)).1.sub (hD _ hu).1).norm.pow k)
  have int2 (n : ℕ) : Integrable (fun x => ‖v n x - u x‖ ^ 2) := by
    apply Integrable.mono' (((hD _ (hv n)).2.1.add (hD _ hu).2.1).const_mul 2) (meas n 2)
    filter_upwards with x
    change ‖‖v n x - u x‖^2‖ ≤ 2*(‖v n x‖^2 + ‖u x‖^2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := norm_sub_le (v n x) (u x)
    nlinarith [sq_nonneg (‖v n x‖ - ‖u x‖), mul_self_le_mul_self (norm_nonneg _) h]
  have dom (n : ℕ) : ∀ᵐ x ∂volume, ‖v n x - u x‖ ^ 4 ≤ (2*M)^2 * ‖v n x - u x‖^2 := by
    filter_upwards [hU, hV n] with x hx hy
    have hh : ‖v n x - u x‖ ≤ 2*M := by linarith [norm_sub_le (v n x) (u x)]
    calc
      _ = ‖v n x - u x‖^2 * ‖v n x - u x‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _)
  have int4 (n : ℕ) : Integrable (fun x => ‖v n x - u x‖ ^ 4) := by
    apply Integrable.mono' ((int2 n).const_mul ((2*M)^2)) (meas n 4)
    filter_upwards [dom n] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  have H : Tendsto (fun n => (2*M)^2 * (2*δ n/c)) atTop (𝓝 0) := by
    simpa using (((hδ.const_mul 2).div_const c).const_mul ((2*M)^2))
  have hlim : Tendsto (fun n => ∫ x, ‖v n x - u x‖^4) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg (fun _ => by positivity)) (fun n => ?_) H
    calc
      _ ≤ ∫ x, (2*M)^2 * ‖v n x - u x‖^2 := integral_mono_ae (int4 n) ((int2 n).const_mul _) (dom n)
      _ = (2*M)^2 * ∫ x, ‖v n x - u x‖^2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound n) (sq_nonneg _)
  have eqn (n : ℕ) : eLpNorm (fun x => v n x - u x) 4 volume = (ENNReal.ofReal (∫ x, ‖v n x - u x‖^4)) ^ (1/4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ofReal_integral_eq_lintegral_ofReal (int4 n) (ae_of_all _ fun x => pow_nonneg (norm_nonneg _) 4)]
    have hr (z : ℝ≥0∞) : z ^ (4:ℝ) = z ^ (4:ℕ) := ENNReal.rpow_natCast z 4
    simp only [show (4:ℝ≥0∞).toReal = 4 by norm_num, hr, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [eqn]
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/4)] using ((ENNReal.continuous_rpow_const (y := (1/4:ℝ))).continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim))
