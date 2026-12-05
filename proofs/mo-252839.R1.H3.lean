import OMAReductions.R_mo_252839_R1

open MeasureTheory Metric Set Filter OMA.S_mo_252839
open scoped Topology ENNReal NNReal

namespace Mo252839KernelEstimates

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

private noncomputable def weight (ν : Measure ℝ) (K : Set ℝ) (x : ℝ) : ℝ≥0 :=
  (∫ y, kernel K x y ∂ν).toNNReal

private theorem mul_support {K : Set ℝ} {x y : ℝ} (h : kernel K x y ≠ 0) :
    32 * dist x y < infDist y K := by
  obtain ⟨hy, _, _⟩ := support_comparison h
  by_contra! hbad
  have h' : 1 ≤ 32 * |x - y| / infDist y K := by
    apply (le_div_iff₀ hy).2
    simpa [Real.dist_eq] using hbad
  exact h (by simp [kernel, max_eq_left (sub_nonpos.mpr h')])

private theorem kernel_integrable (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {K : Set ℝ} (hK : IsClosed K) (hne : K.Nonempty) (x : ℝ) :
    Integrable (kernel K x) ν := by
  by_cases hx : x ∈ K
  · have heq : kernel K x = fun _ => 0 := funext (kernel_zero_on hx)
    rw [heq]
    exact integrable_zero _ _ _
  · let d := infDist x K
    have hd : 0 < d := (hK.notMem_iff_infDist_pos hne).mp hx
    have hb := ballBound_integrable ν x d (33 / d)
    apply hb.mono' (kernel_measurable K x).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (kernel_nonneg K x y)]
    by_cases hy : kernel K x y = 0
    · rw [hy]
      exact indicator_nonneg (fun _ _ => div_nonneg (by norm_num) hd.le) _
    · have hdist := (support_comparison hy).2.2
      have hmem : y ∈ closedBall x d := by
        rw [mem_closedBall, dist_comm]
        change dist x y ≤ infDist x K
        linarith
      simpa [hmem, d] using kernel_le_at hd hy

private theorem weight_coe (ν : Measure ℝ) (K : Set ℝ) (x : ℝ) :
    (weight ν K x : ℝ) = ∫ y, kernel K x y ∂ν :=
  Real.coe_toNNReal _ (integral_nonneg (kernel_nonneg K x))

private theorem affine_integral (a b p q : ℝ) :
    (∫ t in a..b, p * t + q) = p * ((b ^ 2 - a ^ 2) / 2) + (b - a) * q := by
  have hp : IntervalIntegrable (fun t : ℝ => p * t) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hq : IntervalIntegrable (fun _ : ℝ => q) volume a b :=
    continuous_const.intervalIntegrable _ _
  calc
    _ = (∫ t in a..b, p * t) + ∫ _ in a..b, q := intervalIntegral.integral_add hp hq
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]

private theorem triangle_norm {K : Set ℝ} {y : ℝ} (hd : 0 < infDist y K) :
    (∫ x, kernel K x y) = 1 := by
  let d := infDist y K
  let a := y - d / 32
  let b := y + d / 32
  have hpos : 0 < d := hd
  have ha : a ≤ y := by dsimp [a]; linarith
  have hb : y ≤ b := by dsimp [b]; linarith
  have hs : Function.support (fun x => kernel K x y) ⊆ Ioc a b := by
    intro x hx
    have hc := mul_support hx
    rw [Real.dist_eq] at hc
    have hleft := neg_le_abs (x - y)
    have hright := le_abs_self (x - y)
    exact ⟨by dsimp [a, d]; linarith, by dsimp [b, d]; linarith⟩
  have hf := kernel_continuous K y
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a y) (hf.intervalIntegrable y b)]
  have hl : (∫ x in a..y, kernel K x y) =
      ∫ x in a..y, (32 / d)^2 * x + (32 / d - (32 / d)^2 * y) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    have hsub : x - y ≤ 0 := sub_nonpos.mpr hx.2
    have hcap : 32 * -(x - y) / d ≤ 1 := by
      apply (div_le_iff₀ hpos).2
      dsimp only [a] at hx
      linarith [hx.1]
    change (32 / d) * max 0 (1 - 32 * |x - y| / d) = _
    rw [abs_of_nonpos hsub, max_eq_right (sub_nonneg.mpr hcap)]
    ring
  have hr : (∫ x in y..b, kernel K x y) =
      ∫ x in y..b, (-(32 / d)^2) * x + (32 / d + (32 / d)^2 * y) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb] at hx
    have hsub : 0 ≤ x - y := sub_nonneg.mpr hx.1
    have hcap : 32 * (x - y) / d ≤ 1 := by
      apply (div_le_iff₀ hpos).2
      dsimp only [b] at hx
      linarith [hx.2]
    change (32 / d) * max 0 (1 - 32 * |x - y| / d) = _
    rw [abs_of_nonneg hsub, max_eq_right (sub_nonneg.mpr hcap)]
    ring
  rw [hl, hr, affine_integral, affine_integral]
  dsimp only [a, b]
  field_simp [hpos.ne']
  ring

private theorem lintegral_norm {K : Set ℝ} {y : ℝ} (hd : 0 < infDist y K) :
    (∫⁻ x, ENNReal.ofReal (kernel K x y)) = 1 := by
  have hs : Function.support (fun x => kernel K x y) ⊆ closedBall y (infDist y K / 32) := by
    intro x hx
    exact mem_closedBall.mpr (by linarith [mul_support hx])
  have hi : Integrable (fun x => kernel K x y) :=
    (kernel_continuous K y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => kernel_nonneg K x y), triangle_norm hd]
  norm_num

private theorem kernel_mass (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {K : Set ℝ} (hK : IsClosed K) (hne : K.Nonempty) {s : Set ℝ} (hs : MeasurableSet s) :
    weightedVolume (weight ν K) s = ∫⁻ y, (∫⁻ z in s,
      ENNReal.ofReal (kernel K z y)) ∂ν := by
  rw [weightedVolume, withDensity_apply _ hs]
  calc
    _ = ∫⁻ z in s, ∫⁻ y, ENNReal.ofReal (kernel K z y) ∂ν := by
      apply lintegral_congr
      intro z
      rw [← ofReal_integral_eq_lintegral_ofReal (kernel_integrable ν hK hne z)
        (Eventually.of_forall (kernel_nonneg K z))]
      rfl
    _ = _ := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      unfold Function.uncurry kernel
      have hd : Measurable (fun p : ℝ × ℝ => infDist p.2 K) :=
        (continuous_infDist_pt K).measurable.comp measurable_snd
      fun_prop

private theorem near (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] {K : Set ℝ}
    (hK : IsClosed K) (hne : K.Nonempty) (hnull : ν K = 0)
    (x r : ℝ) (hr : 0 < r) (hd : infDist x K ≤ 8 * r) :
    ν (closedBall x (r / 2)) ≤ weightedVolume (weight ν K) (closedBall x r) ∧
      weightedVolume (weight ν K) (closedBall x (2 * r)) ≤ ν (closedBall x (3 * r)) := by
  constructor
  · rw [kernel_mass ν hK hne measurableSet_closedBall]
    let A := closedBall x (r / 2) \ K
    have hA : MeasurableSet A := measurableSet_closedBall.diff hK.measurableSet
    calc
      ν (closedBall x (r / 2)) = ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) y ∂ν := by
        rw [lintegral_indicator_const hA, one_mul]
        exact (measure_sdiff_null hnull).symm
      _ ≤ _ := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ A
        · rw [indicator_of_mem hy]
          have hypos := (hK.notMem_iff_infDist_pos hne).mp hy.2
          have hyx := mem_closedBall.mp hy.1
          have hdy : infDist y K ≤ infDist x K + dist y x := infDist_le_infDist_add_dist
          have hsupp (z : ℝ) (hz : z ∉ closedBall x r) : kernel K z y = 0 := by
            by_contra h
            have ht := dist_triangle z y x
            have hz' := mul_support h
            have hzr : r < dist z x := lt_of_not_ge (fun h' => hz (mem_closedBall.mpr h'))
            linarith
          change 1 ≤ ∫⁻ z in closedBall x r, ENNReal.ofReal (kernel K z y)
          rw [← lintegral_indicator measurableSet_closedBall]
          have heq : (closedBall x r).indicator (fun z => ENNReal.ofReal (kernel K z y)) =
              fun z => ENNReal.ofReal (kernel K z y) := by
            funext z
            by_cases hz : z ∈ closedBall x r <;> simp [hz, hsupp]
          rw [heq, lintegral_norm hypos]
        · simp [hy]
  · rw [kernel_mass ν hK hne measurableSet_closedBall,
      ← one_mul (ν (closedBall x (3 * r))), ← lintegral_indicator_const measurableSet_closedBall]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ closedBall x (3 * r)
    · rw [indicator_of_mem hy]
      by_cases hyK : y ∈ K
      · simp [kernel, infDist_zero_of_mem hyK]
      · have hyp := (hK.notMem_iff_infDist_pos hne).mp hyK
        exact (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_norm hyp))
    · rw [indicator_of_notMem hy]
      change (∫⁻ z in closedBall x (2 * r), ENNReal.ofReal (kernel K z y)) ≤ 0
      rw [← lintegral_indicator measurableSet_closedBall]
      have heq : (closedBall x (2 * r)).indicator (fun z => ENNReal.ofReal (kernel K z y)) =
          fun _ => 0 := by
        funext z
        by_cases hz : z ∈ closedBall x (2 * r)
        · rw [indicator_of_mem hz]
          have hzero : kernel K z y = 0 := by
            by_contra h
            have hdz : infDist z K ≤ infDist x K + dist z x := infDist_le_infDist_add_dist
            have hclose := (support_comparison h).2.2
            have ht := dist_triangle y z x
            rw [dist_comm y z] at ht
            have hzx := mem_closedBall.mp hz
            have hy' : 3 * r < dist y x := lt_of_not_ge (fun h' => hy (mem_closedBall.mpr h'))
            linarith
          rw [hzero, ENNReal.ofReal_zero]
        · exact indicator_of_notMem hz _
      rw [heq, lintegral_zero]

private theorem integral_bounds (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {K : Set ℝ} (hK : IsClosed K) (hne : K.Nonempty) (x p r B : ℝ) :
    ((∀ y, kernel K x y ≤ (closedBall p r).indicator (fun _ => B) y) →
      (weight ν K x : ℝ) ≤ B * ν.real (closedBall p r)) ∧
    ((∀ y, (closedBall p r).indicator (fun _ => B) y ≤ kernel K x y) →
      B * ν.real (closedBall p r) ≤ (weight ν K x : ℝ)) := by
  have hi := ballBound_integrable ν p r B
  have hk := kernel_integrable ν hK hne x
  have heq : (∫ y, (closedBall p r).indicator (fun _ => B) y ∂ν) =
      B * ν.real (closedBall p r) := by
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
  rw [weight_coe, ← heq]
  exact ⟨fun h => integral_mono_ae hk hi (Eventually.of_forall h),
    fun h => integral_mono_ae hi hk (Eventually.of_forall h)⟩

private theorem doubling_pow (ν : Measure ℝ) (D : ℝ≥0)
    (hD : ∀ z r : ℝ, 0 < r → ν (closedBall z (2 * r)) ≤
      (D : ℝ≥0∞) * ν (closedBall z r))
    (z r : ℝ) (hr : 0 < r) (n : ℕ) :
    ν (closedBall z (2^n * r)) ≤ (D : ℝ≥0∞)^n * ν (closedBall z r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ' (D : ℝ≥0∞), mul_assoc]
    exact (hD z (2^n * r) (by positivity)).trans (mul_le_mul_right ih _)

private theorem far (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] {K : Set ℝ}
    (hK : IsClosed K) (hne : K.Nonempty) (D : ℝ≥0)
    (hD : ∀ z r : ℝ, 0 < r → ν (closedBall z (2 * r)) ≤
      (D : ℝ≥0∞) * ν (closedBall z r))
    (x r : ℝ) (hr : 0 < r) (hd : 8 * r < infDist x K) :
    ∃ m : ℝ≥0, (∀ z ∈ closedBall x r, m ≤ weight ν K z) ∧
      ∀ z ∈ closedBall x (2 * r), weight ν K z ≤ (6 * (max 1 D)^7) * m := by
  let d := infDist x K
  let M : ℝ≥0 := max 1 D
  let V := ν.real (closedBall x (d / 2))
  let m : ℝ≥0 := ((8 / d) * V / (M : ℝ)^7).toNNReal
  have hd0 : 0 < d := by dsimp only [d]; linarith
  have hMr : 0 < (M : ℝ) := by
    have hM : (1 : ℝ≥0) ≤ M := le_max_left _ _
    exact zero_lt_one.trans_le (by exact_mod_cast hM)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hm : (m : ℝ) = (8 / d) * V / (M : ℝ)^7 :=
    Real.coe_toNNReal _ (by positivity)
  have hDM (z s : ℝ) (hs : 0 < s) : ν (closedBall z (2 * s)) ≤
      (M : ℝ≥0∞) * ν (closedBall z s) :=
    (hD z s hs).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _)
  refine ⟨m, ?_, ?_⟩
  · intro z hz
    have hzdist := mem_closedBall.mp hz
    have hmeasure : V ≤ (M : ℝ)^7 * ν.real (closedBall z (d / 128)) := by
      have hsub : closedBall x (d / 2) ⊆ closedBall z d := by
        intro y hy
        have ht := dist_triangle y x z
        rw [dist_comm x z] at ht
        have hy' := mem_closedBall.mp hy
        exact mem_closedBall.mpr (by dsimp only [d] at *; linarith)
      have h := (measure_mono hsub).trans
        (show ν (closedBall z d) ≤ (M : ℝ≥0∞)^7 * ν (closedBall z (d / 128)) from by
          have hpow := doubling_pow ν M hDM z (d / 128) (by positivity) 7
          rw [show (2 : ℝ)^7 * (d / 128) = d by ring] at hpow
          exact hpow)
      have hfinite : (M : ℝ≥0∞)^7 * ν (closedBall z (d / 128)) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
          ((isCompact_closedBall z (d / 128)).measure_lt_top (μ := ν)).ne
      simpa [V, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using
        ENNReal.toReal_mono hfinite h
    have hl : (8 / d) * ν.real (closedBall z (d / 128)) ≤ (weight ν K z : ℝ) := by
      apply (integral_bounds ν hK hne z z (d / 128) (8 / d)).2
      intro y
      by_cases hy : y ∈ closedBall z (d / 128)
      · rw [indicator_of_mem hy]
        have hzy := mem_closedBall.mp hy
        have ht := dist_triangle y z x
        have huy : infDist y K ≤ d + dist y x := infDist_le_infDist_add_dist
        have hly : d ≤ infDist y K + dist y x := by
          rw [dist_comm y x]
          exact infDist_le_infDist_add_dist
        have hyp : 0 < infDist y K := by dsimp only [d] at *; linarith
        have hyu : infDist y K ≤ 2 * d := by dsimp only [d] at *; linarith
        have hshape : 32 * |z - y| / infDist y K ≤ 1 / 2 := by
          apply (div_le_iff₀ hyp).2
          rw [← Real.dist_eq, dist_comm z y]
          dsimp only [d] at *
          linarith
        have hcoeff : 16 / d ≤ 32 / infDist y K :=
          (div_le_div_iff₀ hd0 hyp).mpr (by linarith)
        have hmax : (1 / 2 : ℝ) ≤ max 0 (1 - 32 * |z - y| / infDist y K) :=
          (show (1 / 2 : ℝ) ≤ 1 - 32 * |z - y| / infDist y K by linarith).trans
            (le_max_right _ _)
        unfold kernel
        calc
          _ = (16 / d) * (1 / 2) := by ring
          _ ≤ _ := mul_le_mul hcoeff hmax (by norm_num) (by positivity)
      · rw [indicator_of_notMem hy]
        exact kernel_nonneg _ _ _
    change (m : ℝ) ≤ (weight ν K z : ℝ)
    rw [hm]
    apply le_trans _ hl
    apply (div_le_iff₀ (pow_pos hMr 7)).mpr
    calc
      _ ≤ (8 / d) * ((M : ℝ)^7 * ν.real (closedBall z (d / 128))) :=
        mul_le_mul_of_nonneg_left hmeasure (by positivity)
      _ = _ := by ring
  · intro z hz
    have hzdist := mem_closedBall.mp hz
    have hdz : d ≤ infDist z K + dist z x := by
      rw [dist_comm z x]
      exact infDist_le_infDist_add_dist
    have hzd : infDist z K ≤ d + dist z x := infDist_le_infDist_add_dist
    have hzp : 0 < infDist z K := by dsimp only [d] at *; linarith
    have hu : (weight ν K z : ℝ) ≤ (44 / d) * V := by
      apply (integral_bounds ν hK hne z x (d / 2) (44 / d)).1
      intro y
      by_cases h : kernel K z y = 0
      · rw [h]
        exact indicator_nonneg (fun _ _ => div_nonneg (by norm_num) hd0.le) _
      · have hzy := (support_comparison h).2.2
        have ht := dist_triangle y z x
        rw [dist_comm y z] at ht
        have hy : y ∈ closedBall x (d / 2) := mem_closedBall.mpr (by
          dsimp only [d] at *
          linarith)
        rw [indicator_of_mem hy]
        exact (kernel_le_at hzp h).trans ((div_le_div_iff₀ hzp hd0).mpr (by
          dsimp only [d] at *
          linarith))
    change (weight ν K z : ℝ) ≤ (((6 * M^7) * m : ℝ≥0) : ℝ)
    push_cast
    rw [hm]
    calc
      _ ≤ (44 / d) * V := hu
      _ ≤ (48 / d) * V := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hd0.le) hV
      _ = _ := by field_simp [hd0.ne', hMr.ne'] <;> ring

end Mo252839KernelEstimates

theorem OMA.solution : OMA.R_mo_252839_R1.H3 := by
  intro ν K D hK hne hloc hnull hD
  letI := hloc
  refine ⟨6 * (max 1 D)^7, ?_, ?_⟩
  · intro x r hr hd
    exact Mo252839KernelEstimates.near ν hK.isClosed hne hnull x r hr hd
  · intro x r hr hd
    exact Mo252839KernelEstimates.far ν hK.isClosed hne D hD x r hr hd

