import OMAStatements.S_mo_223312

open MeasureTheory Filter Set OMA.S_mo_223312
open scoped Topology

namespace RadialDetector

private lemma detect_lower {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (noise phase : Ω → ℂ) (hn : Measurable noise)
    (hp : ∀ w, ‖phase w‖ = 1)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {w | r ≤ ‖noise w‖} = Real.exp (-(r ^ 2)))
    (u : ℝ) (hu : 0 ≤ u) :
    1 - Real.exp (-(u ^ 2)) ≤ detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u) := by
  have hm : MeasurableSet {w | u ≤ ‖noise w‖} :=
    measurableSet_Ici.preimage hn.norm
  rw [← htail u hu, ← probReal_compl_eq_one_sub hm, detector]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro w hw
  have hu' : ‖noise w‖ < u := lt_of_not_ge hw
  have ha : ‖u ^ 2 • phase w‖ = u ^ 2 := by
    rw [norm_smul, hp w, mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  have htri := norm_sub_le (u ^ 2 • phase w + noise w) (noise w)
  rw [add_sub_cancel_right, ha] at htri
  exact (show u ^ 2 - u ≤ ‖u ^ 2 • phase w + noise w‖ by linarith)

private lemma reference_bounds {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (noise reference : Ω → ℂ)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {w | r ≤ ‖noise w‖} = Real.exp (-(r ^ 2)))
    (A t : ℝ) (hA : 0 ≤ A) (hAt : A < t) (hR : ∀ w, ‖reference w‖ ≤ A) :
    Real.exp (-((t + A) ^ 2)) ≤ detector μ reference noise t ∧
      detector μ reference noise t ≤ Real.exp (-((t - A) ^ 2)) := by
  rw [← htail (t + A) (by linarith), ← htail (t - A) (by linarith), detector]
  constructor
  · refine measureReal_mono ?_ (measure_ne_top μ _)
    intro w hw
    have ht' : t + A ≤ ‖noise w‖ := hw
    have htri := norm_sub_le (reference w + noise w) (reference w)
    rw [show reference w + noise w - reference w = noise w by abel] at htri
    exact (show t ≤ ‖reference w + noise w‖ by linarith [hR w])
  · refine measureReal_mono ?_ (measure_ne_top μ _)
    intro w hw
    have ht' : t ≤ ‖reference w + noise w‖ := hw
    exact (show t - A ≤ ‖noise w‖ by linarith [norm_add_le (reference w) (noise w), hR w])

private lemma entropy_lower (p q L : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hL : q ≤ Real.exp (-L)) :
    p * L - Real.log 2 ≤ binaryDivergence p q := by
  have hlog : Real.log q ≤ -L := by simpa using Real.log_le_log hq₀ hL
  have hterm := mul_le_mul_of_nonneg_left hlog h₀
  have hr : Real.log (1 - q) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hterm' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) hr
  have he : Real.binEntropy p ≤ Real.log 2 := Real.binEntropy_le_log_two
  unfold binaryDivergence
  linarith

private lemma quantitative {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (noise phase reference : Ω → ℂ) (A : ℝ)
    (hn : Measurable noise) (hp : ∀ w, ‖phase w‖ = 1) (hR : ∀ w, ‖reference w‖ ≤ A)
    (hA : 0 ≤ A)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {w | r ≤ ‖noise w‖} = Real.exp (-(r ^ 2)))
    (u : ℝ) (hu : 0 < u) (hAt : A < u ^ 2 - u) :
    let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
    let q := detector μ reference noise (u ^ 2 - u)
    1 - Real.exp (-(u ^ 2)) ≤ p ∧
      Real.exp (-((u ^ 2 - u + A) ^ 2)) ≤ q ∧
      q ≤ Real.exp (-((u ^ 2 - u - A) ^ 2)) ∧
      0 < q ∧ q < 1 ∧ detectionBound A u ≤ binaryDivergence p q := by
  let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
  let q := detector μ reference noise (u ^ 2 - u)
  have hlow : 1 - Real.exp (-(u ^ 2)) ≤ p := detect_lower μ noise phase hn hp htail u hu.le
  have ⟨hql, hqu⟩ := reference_bounds μ noise reference htail A (u ^ 2 - u) hA hAt hR
  have hq0 : 0 < q := (Real.exp_pos _).trans_le hql
  have hq1 : q < 1 := hqu.trans_lt (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (sq_pos_of_pos (sub_pos.mpr hAt))))
  have hD : p * (u ^ 2 - u - A) ^ 2 - Real.log 2 ≤ binaryDivergence p q :=
    entropy_lower p q _ measureReal_nonneg measureReal_le_one hq0 hq1 hqu
  refine ⟨hlow, hql, hqu, hq0, hq1, ?_⟩
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)) _).trans hD

private lemma bound_tendsto (A : ℝ) :
    Tendsto (fun u : ℝ => detectionBound A u / u ^ 4) atTop (𝓝 1) := by
  have hinv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hpow : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hexp : Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)
  have hshift : Tendsto (fun u : ℝ => 1 - u⁻¹ - A * (u⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).sub ((hinv.pow 2).const_mul A)
  have hfront : Tendsto (fun u : ℝ => 1 - Real.exp (-(u ^ 2))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hback : Tendsto (fun u : ℝ => Real.log 2 * (u⁻¹) ^ 4) atTop (𝓝 0) := by
    simpa using (hinv.pow 4).const_mul (Real.log 2)
  have hvalue : Tendsto
      (fun u : ℝ => (1 - Real.exp (-(u ^ 2))) * (1 - u⁻¹ - A * (u⁻¹) ^ 2) ^ 2 -
        Real.log 2 * (u⁻¹) ^ 4) atTop (𝓝 1) := by
    simpa using (hfront.mul (hshift.pow 2)).sub hback
  apply hvalue.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hne : u ≠ 0 := (zero_lt_one.trans_le hu).ne'
  unfold detectionBound
  field_simp [hne]

private lemma binary_info_limit (p q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun η : ℝ => binaryMutualInformation p q η / η) (𝓝[>] 0)
      (𝓝 (binaryDivergence p q)) := by
  have hq : HasDerivAt Real.binEntropy (Real.log (1 - q) - Real.log q) q := by
    rw [← Real.deriv_binEntropy]
    exact (Real.differentiableAt_binEntropy hq0.ne' hq1.ne).hasDerivAt
  have hlinear : HasDerivAt (fun η : ℝ => q + η * (p - q)) (p - q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p - q)).const_add q
  have hq' : HasDerivAt Real.binEntropy (Real.log (1 - q) - Real.log q)
      (q + (0 : ℝ) * (p - q)) := by simpa using hq
  have hcomp : HasDerivAt (fun η : ℝ => Real.binEntropy (q + η * (p - q)))
      ((Real.log (1 - q) - Real.log q) * (p - q)) 0 := by
    simpa only [Function.comp_def] using hq'.comp 0 hlinear
  have hinfo : HasDerivAt (binaryMutualInformation p q) (binaryDivergence p q) 0 := by
    have heq : (Real.log (1 - q) - Real.log q) * (p - q) +
        (Real.binEntropy q - Real.binEntropy p) = binaryDivergence p q := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub q]
      simp only [binaryDivergence, Real.negMulLog]
      ring
    rw [← heq]
    unfold binaryMutualInformation
    simpa only [id_eq, one_mul] using
      (hcomp.sub_const (Real.binEntropy q)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (Real.binEntropy q - Real.binEntropy p))
  simpa [binaryMutualInformation, div_eq_inv_mul] using hinfo.tendsto_slope_zero_right

private lemma large_threshold (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ u : ℝ in atTop, 0 < u ∧ A < u ^ 2 - u := by
  filter_upwards [eventually_ge_atTop (A + 2)] with u hu
  have huz : 0 < u := by linarith
  exact ⟨huz, by nlinarith [mul_nonneg huz.le (show 0 ≤ u - 2 by linarith)]⟩

private lemma eventually_divergence {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (noise phase reference : Ω → ℂ) (A : ℝ)
    (hn : Measurable noise) (hp : ∀ w, ‖phase w‖ = 1) (hR : ∀ w, ‖reference w‖ ≤ A)
    (hA : 0 ≤ A)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {w | r ≤ ‖noise w‖} = Real.exp (-(r ^ 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop,
      let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
      let q := detector μ reference noise (u ^ 2 - u)
      1 - ε < binaryDivergence p q / u ^ 4 := by
  have he := (bound_tendsto A).eventually_const_lt (show 1 - ε < 1 by linarith)
  filter_upwards [he, large_threshold A hA] with u hu hlarge
  obtain ⟨huz, hut⟩ := hlarge
  have hD := (quantitative μ noise phase reference A hn hp hR hA htail u huz hut).2.2.2.2.2
  exact hu.trans_le (div_le_div_of_nonneg_right hD (pow_nonneg huz.le 4))

private lemma small_duty_cycle {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (noise phase reference : Ω → ℂ) (A : ℝ)
    (hn : Measurable noise) (hp : ∀ w, ‖phase w‖ = 1) (hR : ∀ w, ‖reference w‖ ≤ A)
    (hA : 0 ≤ A)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {w | r ≤ ‖noise w‖} = Real.exp (-(r ^ 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ η : ℝ in 𝓝[>] 0,
      let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
      let q := detector μ reference noise (u ^ 2 - u)
      1 - ε < binaryMutualInformation p q η / (η * u ^ 4) := by
  obtain ⟨u, hu, huD⟩ := ((large_threshold A hA).and
    (eventually_divergence μ noise phase reference A hn hp hR hA htail ε hε)).exists
  obtain ⟨huz, hut⟩ := hu
  let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
  let q := detector μ reference noise (u ^ 2 - u)
  have hq := (quantitative μ noise phase reference A hn hp hR hA htail u huz hut).2.2.2
  have hlimit : Tendsto (fun η : ℝ => binaryMutualInformation p q η / (η * u ^ 4))
      (𝓝[>] 0) (𝓝 (binaryDivergence p q / u ^ 4)) := by
    simpa only [div_div] using (binary_info_limit p q hq.1 hq.2.1).div_const (u ^ 4)
  exact ⟨u, huz, hlimit.eventually_const_lt huD⟩

end RadialDetector

open RadialDetector in
theorem OMA.solution : type_of% @OMA.S_mo_223312.main := by
  refine ⟨bound_tendsto, binary_info_limit, ?_⟩
  intro Ω _ μ _ noise phase reference A hn hp hR hA htail
  exact ⟨quantitative μ noise phase reference A hn hp hR hA htail,
    eventually_divergence μ noise phase reference A hn hp hR hA htail,
    small_duty_cycle μ noise phase reference A hn hp hR hA htail⟩
