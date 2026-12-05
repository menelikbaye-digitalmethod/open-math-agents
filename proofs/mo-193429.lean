import OMAStatements.S_mo_193429
import Mathlib

namespace OMA.P_mo_193429

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def nu : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure nu := by
  unfold nu; infer_instance

noncomputable def PP : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => nu)

instance : IsProbabilityMeasure PP := by
  unfold PP; infer_instance

noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

noncomputable def g (i : ℕ) (b : Bool) : ℝ := (1 / 3 : ℝ) ^ i * sgn b

noncomputable def XX (i : ℕ) (ω : ℕ → Bool) : ℝ := g i (ω i)

lemma g_meas (i : ℕ) : Measurable (g i) := measurable_of_countable _

lemma XX_meas (i : ℕ) : Measurable (XX i) :=
  (g_meas i).comp (measurable_pi_apply i)

lemma norm_XX (i : ℕ) (ω : ℕ → Bool) : ‖XX i ω‖ = (1 / 3 : ℝ) ^ i := by
  unfold XX g sgn
  cases ω i <;> simp

lemma nu_true : nu {true} = 2⁻¹ := by
  unfold nu
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

lemma PP_coord (i : ℕ) : PP {ω | ω i = true} = 2⁻¹ := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => nu) i).measure_preimage
    (s := {true}) (measurableSet_singleton _).nullMeasurableSet
  unfold PP
  rw [← nu_true, ← h]
  rfl

lemma nondeg {f : (ℕ → Bool) → ℝ} (hf : Measurable f) (i : ℕ)
    (h : f ⁻¹' Set.Ioi 0 = {ω | ω i = true}) (c : ℝ) : PP.map f ≠ Measure.dirac c := by
  intro heq
  have := congrArg (fun m : Measure ℝ => m (Set.Ioi 0)) heq
  rw [Measure.map_apply hf measurableSet_Ioi, h, PP_coord, Measure.dirac_apply' _ measurableSet_Ioi] at this
  by_cases hc : c ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hc] at this
    simp at this
  · rw [Set.indicator_of_notMem hc] at this
    simp at this

lemma summ (ω : ℕ → Bool) : Summable (fun i => XX i ω) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun i => (norm_XX i ω).le)

noncomputable def ZZ (ω : ℕ → Bool) : ℝ := ∑' i, XX i ω

lemma partial_tendsto (ω : ℕ → Bool) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, XX i ω) atTop (𝓝 (ZZ ω)) :=
  (summ ω).hasSum.tendsto_sum_nat

lemma ZZ_meas : Measurable ZZ := by
  refine measurable_of_tendsto_metrizable (f := fun n ω => ∑ i ∈ Finset.range n, XX i ω)
    (fun n => Finset.measurable_sum _ (fun i _ => XX_meas i)) ?_
  exact tendsto_pi_nhds.2 partial_tendsto

lemma tail_bound (ω : ℕ → Bool) : |∑' i, XX (i + 1) ω| ≤ 1 / 2 := by
  have hs : Summable (fun i => XX (i + 1) ω) := (summable_nat_add_iff 1).2 (summ ω)
  have hg : Summable (fun i : ℕ => (1 / 3 : ℝ) ^ (i + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have h1 : ‖∑' i, XX (i + 1) ω‖ ≤ ∑' i : ℕ, (1 / 3 : ℝ) ^ (i + 1) :=
    tsum_of_norm_bounded hg.hasSum (fun i => (norm_XX (i + 1) ω).le)
  have h2 : ∑' i : ℕ, (1 / 3 : ℝ) ^ (i + 1) = 1 / 2 := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [← Real.norm_eq_abs]; linarith

lemma ZZ_pos (ω : ℕ → Bool) : 0 < ZZ ω ↔ ω 0 = true := by
  have hsplit : ZZ ω = XX 0 ω + ∑' i, XX (i + 1) ω := (summ ω).tsum_eq_zero_add
  have hb := abs_le.1 (tail_bound ω)
  have h0 : XX 0 ω = sgn (ω 0) := by simp [XX, g]
  rw [hsplit, h0]
  unfold sgn
  cases ω 0 <;> simp <;> linarith [hb.1, hb.2]

lemma XX_pos (n : ℕ) : XX n ⁻¹' Set.Ioi 0 = {ω | ω n = true} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
  unfold XX g sgn
  have : (0 : ℝ) < (1 / 3) ^ n := by positivity
  cases ω n <;> simp

end OMA.P_mo_193429

open MeasureTheory ProbabilityTheory Filter Topology OMA.P_mo_193429 in
theorem OMA.solution : type_of% @OMA.S_mo_193429.main := by
  refine ⟨ℕ → Bool, inferInstance, PP, inferInstance, XX, XX_meas, ?_, ?_, ?_, ?_,
    1, by norm_num, ZZ, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => nu) (X := g) g_meas
  · intro n ω
    have h := norm_XX n ω
    rw [Real.norm_eq_abs] at h
    have h2 : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact abs_le.1 (h ▸ h2)
  · intro n c
    exact nondeg (XX_meas n) n (XX_pos n) c
  · refine tendstoInMeasure_of_tendsto_ae ?_ (ae_of_all _ fun ω => ?_)
    · intro n
      exact ((Finset.measurable_sum _ (fun i _ => XX_meas i)).div_const _).aestronglyMeasurable
    · exact (partial_tendsto ω).div_atTop tendsto_natCast_atTop_atTop
  · refine tendstoInDistribution_of_ae_tendsto ?_ ZZ_meas.aemeasurable (ae_of_all _ fun ω => ?_)
    · intro n
      exact (((Finset.measurable_sum _ (fun i _ => XX_meas i)).div_const _).const_mul _).aemeasurable
    · refine (partial_tendsto ω).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold OMA.S_mo_193429.avg
      have : (n : ℝ) ≠ 0 := by positivity
      rw [Real.rpow_one]
      field_simp
  · intro c
    exact nondeg ZZ_meas 0 (by ext ω; exact ZZ_pos ω) c
