import OMAStatements.S_mo_416651
import Mathlib

open Filter
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_416651.main := by
  constructor
  · intro H _ _ _ A hA z T hi hd hs
    have hz : ∀ x, T x = 0 → x = 0 := fun x hx => hi (hx.trans T.map_zero.symm)
    refine ⟨hz, ?_⟩
    have hsmall : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧ ‖T x‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      by_contra! hn
      have hp : 0 < (n : ℝ) + 1 := by positivity
      have hb (x : H) : ‖x‖ ≤ ((n : ℝ) + 1) * ‖T x‖ := by
        by_cases hx : x = 0
        · simp [hx]
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have he : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact inv_mul_cancel₀ hpos.ne'
        have hh := hn _ he
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), ← div_eq_inv_mul] at hh
        calc
          ‖x‖ = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * ‖x‖) := by field_simp
          _ ≤ ((n : ℝ) + 1) * ‖T x‖ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mp hh) hp.le
      have ha : AntilipschitzWith ⟨(n : ℝ) + 1, hp.le⟩ T := by
        apply AntilipschitzWith.of_le_mul_dist
        intro x y
        change dist x y ≤ ((n : ℝ) + 1) * dist (T x) (T y)
        simpa [dist_eq_norm, ← map_sub] using hb (x - y)
      exact hs (fun y => by
        have hc := ha.isClosed_range T.uniformContinuous
        have hy : y ∈ closure (Set.range T) := hd y
        rw [hc.closure_eq] at hy
        exact hy)
    choose u hu hTu using hsmall
    have ht : Tendsto (fun n => T (u n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun n => norm_nonneg _) (fun n => (hTu n).le)
      simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    refine ⟨u, hu, ht, ?_⟩
    rintro ⟨x, hx⟩
    have hx0 : x = 0 := hz x (tendsto_nhds_unique ((T.continuous.tendsto x).comp hx) ht)
    have hnx := tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hx)
      (show Tendsto (fun n => ‖u n‖) atTop (𝓝 (1 : ℝ)) by simpa only [hu] using tendsto_const_nhds)
    simpa [hx0] using hnx
  · intro a ha
    obtain ⟨u, x, hu, hx⟩ := ha
    have he : (fun j => x j) = a := by
      funext j
      have hj : Tendsto (fun n => u n j) atTop (𝓝 (x j)) :=
        ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).continuous.tendsto x).comp hx
      apply tendsto_nhds_unique hj
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop j.natAbs] with n hn
      simp [hu, hn]
    rw [← he]
    exact x.property
