import OMAStatements.S_mo_366441
import Mathlib

open MeasureTheory Filter Topology

/-- If `h` has derivative `d` at `0` and along a sequence `u k → 0`, `u k ≠ 0`, the increments are
`c * u k`, then `d = c`. -/
lemma OMA.deriv_along_seq (h : ℝ → ℝ) (d c : ℝ) (hd : HasDerivAt h d 0) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hne : ∀ k, u k ≠ 0) (hval : ∀ k, h (u k) - h 0 = c * u k) :
    d = c := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hu' : Tendsto u atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hu, Eventually.of_forall hne⟩
  have h1 := hs.comp hu'
  have h2 : (slope h 0 ∘ u) = fun _ => c := by
    funext k
    simp only [Function.comp, slope, vsub_eq_sub, sub_zero, smul_eq_mul]
    rw [hval k]
    field_simp [hne k]
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

theorem OMA.solution : type_of% @OMA.S_mo_366441.main := by
  intro p hp1 hptop
  set μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1) with hμ
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1.out).ne'
  have hS : ∀ u : ℝ, MeasurableSet (Metric.closedBall (Int.fract (1 / u)) u) :=
    fun u => Metric.isClosed_closedBall.measurableSet
  refine ⟨fun u => indicatorConstLp p (hS u) (measure_ne_top μ _) u, ?_, ?_⟩
  · rw [hasFDerivAt_iff_tendsto]
    have hc : 0 < 1 / p.toReal := by
      have : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      positivity
    have hlim : Tendsto (fun u : ℝ => (2 * |u|) ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun u : ℝ => (2 * |u|) ^ (1 / p.toReal)) :=
        (continuous_const.mul continuous_abs).rpow_const (fun _ => Or.inr hc.le)
      have := hcont.tendsto 0
      simp only [abs_zero, mul_zero, Real.zero_rpow hc.ne'] at this
      exact this
    refine squeeze_zero (fun u => by positivity) (fun u => ?_) hlim
    have hmeas : μ.real (Metric.closedBall (Int.fract (1 / u)) u) ≤ 2 * |u| := by
      have h1 : μ (Metric.closedBall (Int.fract (1 / u)) u) ≤ ENNReal.ofReal (2 * u) := by
        rw [← Real.volume_closedBall]
        exact Measure.restrict_apply_le _ _
      have h2 : μ.real (Metric.closedBall (Int.fract (1 / u)) u) ≤ (ENNReal.ofReal (2 * u)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      refine h2.trans ?_
      rw [ENNReal.toReal_ofReal']
      exact max_le (by linarith [le_abs_self u]) (by positivity)
    have hpow : μ.real (Metric.closedBall (Int.fract (1 / u)) u) ^ (1 / p.toReal)
        ≤ (2 * |u|) ^ (1 / p.toReal) :=
      Real.rpow_le_rpow measureReal_nonneg hmeas hc.le
    have h0 : (indicatorConstLp p (hS 0) (measure_ne_top μ _) (0 : ℝ) : Lp ℝ p μ) = 0 := by
      simp [indicatorConstLp]
    simp only [h0, sub_zero, zero_apply]
    rw [norm_indicatorConstLp hp0 hptop]
    by_cases hu : u = 0
    · subst hu
      simp
      positivity
    · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      exact hpow
  · intro g hg
    have h1 : ∀ᵐ ω ∂μ, ∀ q : ℚ, g (q : ℝ) ω =
        (Metric.closedBall (Int.fract (1 / (q : ℝ))) (q : ℝ)).indicator (fun _ => (q : ℝ)) ω := by
      rw [ae_all_iff]
      intro q
      filter_upwards [hg (q : ℝ), indicatorConstLp_coeFn (p := p) (hs := hS (q : ℝ))
        (hμs := measure_ne_top μ _) (c := (q : ℝ))] with ω ha hb
      rw [ha]
      exact hb
    have h2 : ∀ᵐ ω ∂μ, ω ∈ Set.Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
    filter_upwards [h1, h2] with ω hω hmem hdiff
    have hd := hdiff.hasDerivAt
    have g0 : g 0 ω = 0 := by
      have := hω 0
      simpa using this
    -- along negative rationals the increments vanish
    have e0 : deriv (fun u => g u ω) 0 = 0 := by
      refine OMA.deriv_along_seq _ _ 0 hd (fun k : ℕ => -(1 / ((k : ℝ) + 1))) ?_ ?_ ?_
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        simpa using this
      · intro k
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · intro k
        have hneg : -(1 / ((k : ℝ) + 1)) < 0 := by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        have hq := hω (-(1 / ((k : ℚ) + 1)))
        push_cast at hq
        simp only [g0, sub_zero, zero_mul]
        rw [hq, Metric.closedBall_eq_empty.mpr hneg]
        simp
    -- along a suitable positive rational sequence the increments equal the step
    have e1 : deriv (fun u => g u ω) 0 = 1 := by
      have hx : ∀ k : ℕ, 0 ≤ (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) / ((k : ℝ) + 2) ∧
          (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) / ((k : ℝ) + 2) ≤ ω ∧
          ω - (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 2) ∧
          (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) / ((k : ℝ) + 2) < 1 := by
        intro k
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hnn : 0 ≤ ω * ((k : ℝ) + 2) := mul_nonneg hmem.1 hk.le
        have hj1 : (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) ≤ ω * ((k : ℝ) + 2) := Nat.floor_le hnn
        have hj2 : ω * ((k : ℝ) + 2) < (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle : (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) / ((k : ℝ) + 2) ≤ ω := by
          rw [div_le_iff₀ hk]; exact hj1
        refine ⟨by positivity, hle, ?_, lt_of_le_of_lt hle hmem.2⟩
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hk]
        linarith
      refine OMA.deriv_along_seq _ _ 1 hd
        (fun k : ℕ => 1 / ((k : ℝ) + 1 + (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) / ((k : ℝ) + 2))) ?_ ?_ ?_
      · refine squeeze_zero (fun k => ?_) (fun k => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        · have := (hx k).1
          positivity
        · have := (hx k).1
          apply one_div_le_one_div_of_le (by positivity)
          linarith
      · intro k
        have := (hx k).1
        positivity
      · intro k
        obtain ⟨hx0, hx1, hx2, hx3⟩ := hx k
        set x : ℝ := (⌊ω * ((k : ℝ) + 2)⌋₊ : ℝ) / ((k : ℝ) + 2) with hxdef
        have hq := hω (1 / ((k : ℚ) + 1 + (⌊ω * ((k : ℝ) + 2)⌋₊ : ℚ) / ((k : ℚ) + 2)))
        push_cast at hq
        rw [← hxdef] at hq
        have hfr : Int.fract (1 / (1 / ((k : ℝ) + 1 + x))) = x := by
          rw [one_div_one_div]
          have : (k : ℝ) + 1 + x = ((k + 1 : ℕ) : ℝ) + x := by push_cast; ring
          rw [this, Int.fract_natCast_add]
          exact Int.fract_eq_self.mpr ⟨hx0, hx3⟩
        have hmemball : ω ∈ Metric.closedBall (Int.fract (1 / (1 / ((k : ℝ) + 1 + x))))
            (1 / ((k : ℝ) + 1 + x)) := by
          rw [hfr, Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (by linarith)]
          have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1 + x) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        simp only [g0, sub_zero, one_mul]
        rw [hq, Set.indicator_of_mem hmemball]
    rw [e0] at e1
    exact zero_ne_one e1
