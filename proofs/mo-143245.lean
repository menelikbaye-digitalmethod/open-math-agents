import OMAStatements.S_mo_143245
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology OMA.S_mo_143245
private lemma hm (t μ β : ℝ) (ht : 0 ≤ t) (q : ℝ → ℝ) (hq : Continuous q) (n : ℕ) : Measurable (approxVal t μ β q n) := by
  have hev : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) := measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have he : Measurable (fun p : (ℕ → ℝ) × ℝ => p.1 ⌊p.2 * ((n:ℝ)+1)⌋₊) := hev.comp (show Measurable (fun p : (ℕ → ℝ) × ℝ => (p.1,⌊p.2 * ((n:ℝ)+1)⌋₊)) by fun_prop)
  have h : Measurable (fun p : (ℕ → ℝ) × ℝ => q p.2 * Real.exp (μ + β * p.1 ⌊p.2 * ((n:ℝ)+1)⌋₊)) := by fun_prop
  change Measurable (fun v : ℕ → ℝ => ∫ s in (0:ℝ)..t, q s * Real.exp (μ + β * v ⌊s * ((n:ℝ)+1)⌋₊))
  simp only [intervalIntegral.integral_of_le ht]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem OMA.solution : type_of% @OMA.S_mo_143245.main := by
  intro Ω _ P _ t μ β ht q hq W hc hLaw f hf hb
  have hz : Measurable walk := by unfold walk; fun_prop
  have heq (n : ℕ) := (hLaw n).integral_comp (hf.measurable.comp (hm t μ β ht.le q hq n)).aestronglyMeasurable
  simp only [integral_map hz.aemeasurable (hf.measurable.comp (hm t μ β ht.le q hq _)).aestronglyMeasurable] at heq
  simp only [Function.comp_def] at heq
  simp_rw [← heq]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact ((hf.measurable.comp (hm t μ β ht.le q hq n)).comp_aemeasurable (hLaw n).aemeasurable).aestronglyMeasurable
  · exact integrable_const _
  · intro n; exact Filter.Eventually.of_forall fun w => hb _
  filter_upwards [hc] with w hw
  apply hf.continuousAt.tendsto.comp
  simp_rw [approxVal, intervalIntegral.integral_of_le ht.le]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).bddAbove_image hq.abs.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).bddAbove_image (by fun_prop : Continuous (fun s => Real.exp (μ + β * W s w))).continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _ => C*D)
  · intro n; apply Measurable.aestronglyMeasurable; fun_prop
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hn : 0 < (n:ℝ)+1 := by positivity
    have h₁ := Nat.floor_le (mul_nonneg hs.1.le hn.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul (hC ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩) (hD ⟨_, ⟨by positivity, (div_le_iff₀ hn).2 (h₁.trans (mul_le_mul_of_nonneg_right hs.2 hn.le))⟩, rfl⟩) (Real.exp_pos _).le
    exact (abs_nonneg _).trans (hC ⟨s, ⟨hs.1.le,hs.2⟩,rfl⟩)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  have hlim : Tendsto (fun n : ℕ => (⌊s*((n:ℝ)+1)⌋₊:ℝ)/((n:ℝ)+1)) atTop (𝓝 s) := by
    have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hzero := (tendsto_const_nhds (x := (1:ℝ))).div_atTop htop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto (fun n : ℕ => s-1/((n:ℝ)+1)) _ (𝓝 s) by simpa using tendsto_const_nhds.sub hzero) tendsto_const_nhds
    · intro n; apply (le_div_iff₀ (by positivity)).2; have := Nat.lt_floor_add_one (s*((n:ℝ)+1)); field_simp; nlinarith
    · intro n; exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le (mul_nonneg hs.1.le (by positivity)))
  exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.add (tendsto_const_nhds.mul (hw.continuousAt.tendsto.comp hlim))))
