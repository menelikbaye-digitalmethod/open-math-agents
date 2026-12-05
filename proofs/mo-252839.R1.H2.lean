import OMAReductions.R_mo_252839_R1

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace Mo252839KernelContinuity

private noncomputable def kernel (K : Set ℝ) (x y : ℝ) : ℝ :=
  (32 / infDist y K) * max 0 (1 - 32 * |x - y| / infDist y K)

private theorem kernel_nonneg (K : Set ℝ) (x y : ℝ) : 0 ≤ kernel K x y :=
  mul_nonneg (div_nonneg (by norm_num) infDist_nonneg) (le_max_left _ _)

private theorem kernel_measurable (K : Set ℝ) (x : ℝ) :
    Measurable (kernel K x) := by
  unfold kernel
  have hd : Measurable (fun y => infDist y K) := (continuous_infDist_pt K).measurable
  fun_prop

private theorem kernel_continuous (K : Set ℝ) (y : ℝ) :
    Continuous (fun x => kernel K x y) := by
  unfold kernel
  fun_prop

private theorem kernel_le (K : Set ℝ) (x y : ℝ) :
    kernel K x y ≤ 32 / infDist y K := by
  have hc : 0 ≤ 32 * |x - y| / infDist y K :=
    div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) infDist_nonneg
  have hmax : max 0 (1 - 32 * |x - y| / infDist y K) ≤ 1 :=
    max_le (by norm_num) (by linarith)
  unfold kernel
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hmax
      (div_nonneg (by norm_num) (infDist_nonneg (x := y) (s := K)))

private theorem support_comparison {K : Set ℝ} {x y : ℝ} (h : kernel K x y ≠ 0) :
    0 < infDist y K ∧ infDist x K ≤ (33 / 32) * infDist y K ∧
      dist x y ≤ infDist x K / 31 := by
  have hdy : 0 < infDist y K := by
    by_contra! hn
    have hz : infDist y K = 0 := le_antisymm hn infDist_nonneg
    exact h (by simp [kernel, hz])
  have harg : 0 < 1 - 32 * |x - y| / infDist y K := by
    by_contra! hn
    exact h (by simp [kernel, max_eq_left hn])
  have hclose := (div_lt_iff₀ hdy).mp (show 32 * |x - y| / infDist y K < 1 by linarith)
  rw [← Real.dist_eq] at hclose
  have hxy : infDist x K ≤ infDist y K + dist x y := infDist_le_infDist_add_dist
  have hyx : infDist y K ≤ infDist x K + dist x y := by
    rw [dist_comm x y]
    exact infDist_le_infDist_add_dist
  exact ⟨hdy, by linarith, by linarith⟩

private theorem kernel_zero_on {K : Set ℝ} {x : ℝ} (hx : x ∈ K) (y : ℝ) :
    kernel K x y = 0 := by
  by_contra h
  obtain ⟨hdy, _, hdist⟩ := support_comparison h
  have hy : infDist y K ≤ dist x y := by
    rw [dist_comm x y]
    exact infDist_le_dist_of_mem hx
  rw [infDist_zero_of_mem hx] at hdist
  linarith

private theorem kernel_le_at {K : Set ℝ} {x y : ℝ} (hx : 0 < infDist x K)
    (h : kernel K x y ≠ 0) : kernel K x y ≤ 33 / infDist x K := by
  obtain ⟨hy, hxy, _⟩ := support_comparison h
  apply (kernel_le K x y).trans
  apply (div_le_div_iff₀ hy hx).2
  linarith

private theorem ballBound_integrable (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (z r B : ℝ) :
    Integrable ((closedBall z r).indicator (fun _ => B)) ν :=
  (integrable_indicator_iff isClosed_closedBall.measurableSet).2
    (integrableOn_const ((isCompact_closedBall z r).measure_lt_top (μ := ν)).ne)

private theorem continuous_off (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (K : Set ℝ) (x₀ : ℝ) (h₀ : 0 < infDist x₀ K) :
    ContinuousAt (fun x => ∫ y, kernel K x y ∂ν) x₀ := by
  let d := infDist x₀ K
  let bound := (closedBall x₀ d).indicator (fun _ => (66 : ℝ) / d)
  have hd : 0 < d := h₀
  apply MeasureTheory.continuousAt_of_dominated (bound := bound)
  · exact Eventually.of_forall fun x => (kernel_measurable K x).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ (show 0 < d / 2 by positivity)] with x hx
    exact Eventually.of_forall fun y => by
      have hnear : dist x x₀ < d / 2 := mem_ball.mp hx
      rw [Real.norm_of_nonneg (kernel_nonneg K x y)]
      by_cases h : kernel K x y = 0
      · rw [h]
        exact Set.indicator_nonneg (fun _ _ => div_nonneg (by norm_num) hd.le) _
      · have hxd : infDist x K ≤ d + dist x x₀ := infDist_le_infDist_add_dist
        have hdx : d ≤ infDist x K + dist x x₀ := by
          rw [dist_comm x x₀]
          exact infDist_le_infDist_add_dist
        have hxpos : 0 < infDist x K := by linarith
        have htriangle := dist_triangle y x x₀
        obtain ⟨_, _, hdist⟩ := support_comparison h
        rw [dist_comm y x] at htriangle
        have hy : y ∈ closedBall x₀ d := mem_closedBall.mpr (by linarith)
        rw [show bound y = 66 / d by simp [bound, hy]]
        exact (kernel_le_at hxpos h).trans ((div_le_div_iff₀ hxpos hd).mpr (by linarith))
  · exact ballBound_integrable ν x₀ d _
  · exact Eventually.of_forall fun y => (kernel_continuous K y).continuousAt

private theorem integral_near_bound (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {K : Set ℝ} {x p : ℝ} (hp : infDist x K = dist x p) (hx : 0 < infDist x K) :
    (∫ y, kernel K x y ∂ν) ≤ (33 / infDist x K) *
      (ν (closedBall p (2 * infDist x K))).toReal := by
  let B := 33 / infDist x K
  let R := 2 * infDist x K
  let bound := (closedBall p R).indicator (fun _ => B)
  have hbound : ∀ y, kernel K x y ≤ bound y := by
    intro y
    by_cases h : kernel K x y = 0
    · rw [h]
      exact Set.indicator_nonneg (fun _ _ => div_nonneg (by norm_num) hx.le) _
    · obtain ⟨_, _, hdist⟩ := support_comparison h
      have htriangle := dist_triangle y x p
      rw [dist_comm y x, ← hp] at htriangle
      have hy : y ∈ closedBall p R := mem_closedBall.mpr (by dsimp [R]; linarith)
      simpa [bound, hy, B] using kernel_le_at hx h
  have hI : Integrable bound ν := ballBound_integrable ν p R B
  have hK : Integrable (kernel K x) ν :=
    hI.mono' (kernel_measurable K x).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (kernel_nonneg K x y)]
        exact hbound y)
  have hupper := integral_mono_ae hK hI (Eventually.of_forall hbound)
  change (∫ y, kernel K x y ∂ν) ≤ ∫ y, (closedBall p R).indicator (fun _ => B) y ∂ν at hupper
  rw [integral_indicator_const B isClosed_closedBall.measurableSet] at hupper
  simpa [B, R, Measure.real, smul_eq_mul, mul_comm] using hupper

theorem continuous_and_zero (ν : Measure ℝ) (K : Set ℝ) (hK : IsCompact K)
    (hne : K.Nonempty) [IsLocallyFiniteMeasure ν]
    (thin : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ r : ℝ, 0 < r → r < δ →
      ν (closedBall z r) ≤ ENNReal.ofReal (ε * r)) :
    Continuous (fun x => (∫ y, kernel K x y ∂ν).toNNReal) ∧
      ∀ z ∈ K, (∫ y, kernel K z y ∂ν).toNNReal = 0 := by
  let W (x : ℝ) := ∫ y, kernel K x y ∂ν
  have zeroW (z : ℝ) (hz : z ∈ K) : W z = 0 := by
    simp [W, kernel_zero_on hz]
  have posDist (x : ℝ) (hx : x ∉ K) : 0 < infDist x K :=
    (hK.isClosed.notMem_iff_infDist_pos hne).mp hx
  have nonnegW (x : ℝ) : 0 ≤ W x := integral_nonneg (kernel_nonneg K x)
  have continuousW : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ K
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hthin⟩ := thin (ε / 132) (by positivity)
      refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
      rw [zeroW z hz, Real.dist_eq, sub_zero, abs_of_nonneg (nonnegW x)]
      by_cases hxK : x ∈ K
      · rwa [zeroW x hxK]
      · have hd := posDist x hxK
        have hdz : infDist x K ≤ dist x z := infDist_le_dist_of_mem hz
        obtain ⟨p, hpK, hp⟩ := hK.exists_infDist_eq_dist hne x
        have hm := hthin p hpK (2 * infDist x K) (by positivity) (by linarith)
        have hmReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rw [ENNReal.toReal_ofReal (by positivity)] at hmReal
        calc
          W x ≤ (33 / infDist x K) * (ν (closedBall p (2 * infDist x K))).toReal :=
            integral_near_bound ν hp hd
          _ ≤ (33 / infDist x K) * (ε / 132 * (2 * infDist x K)) :=
            mul_le_mul_of_nonneg_left hmReal (by positivity)
          _ = ε / 2 := by
            field_simp [hd.ne']
            ring
          _ < ε := by linarith
    · exact continuous_off ν K z (posDist z hz)
  refine ⟨continuous_real_toNNReal.comp continuousW, ?_⟩
  intro z hz
  change (W z).toNNReal = 0
  simp [zeroW z hz]

end Mo252839KernelContinuity

theorem OMA.solution : OMA.R_mo_252839_R1.H2 := by
  intro ν K hK hne hloc hthin
  letI := hloc
  exact Mo252839KernelContinuity.continuous_and_zero ν K hK hne hthin
