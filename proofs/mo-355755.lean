import OMAStatements.S_mo_355755
import Mathlib

open Filter MeasureTheory
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_355755.main := by
  intro d hd z s hs _
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let radius (r : ℝ) := (‖z‖ + s) / r
  let c : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hradius (r : ℝ) (hr : 0 < r) : 0 < radius r := by
    exact div_pos (by positivity) hr
  have hsubset (r : ℝ) (hr : 0 < r) :
      convexHull ℝ ({0} ∪ Metric.ball (r⁻¹ • z) (s / r)) ⊆ Metric.ball 0 (radius r) := by
    refine convexHull_min ?_ (convex_ball 0 _)
    intro x hx
    rcases hx with hx | hx
    · have he : x = 0 := hx
      subst x
      exact Metric.mem_ball_self (hradius r hr)
    · have hdist := Metric.mem_ball.mp hx
      have hnorm : ‖r⁻¹ • z‖ = ‖z‖ / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv, mul_comm]
      have ht := norm_add_le (x - r⁻¹ • z) (r⁻¹ • z)
      rw [sub_add_cancel, ← dist_eq_norm, hnorm] at ht
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [radius]
      rw [add_div]
      linarith
  have hrlim : Tendsto radius atTop (𝓝 0) := by
    simpa [radius, div_eq_mul_inv] using (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)) :
        Tendsto (fun r : ℝ => (‖z‖ + s) * r⁻¹) atTop (𝓝 ((‖z‖ + s) * 0)))
  have hreal : Tendsto (fun r : ℝ => (radius r) ^ d * c) atTop (𝓝 0) := by
    simpa [zero_pow hd.ne'] using (hrlim.pow d).mul_const c
  have hu : Tendsto (fun r : ℝ => ENNReal.ofReal ((radius r) ^ d * c)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => zero_le)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  refine (measure_mono (Set.inter_subset_left.trans (hsubset r hr))).trans_eq ?_
  rw [EuclideanSpace.volume_ball (Fin d), Fintype.card_fin,
    ← ENNReal.ofReal_pow (hradius r hr).le,
    ← ENNReal.ofReal_mul (pow_nonneg (hradius r hr).le _)]
