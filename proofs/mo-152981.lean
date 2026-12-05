import OMAStatements.S_mo_152981
import Mathlib

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace OMA

open S_mo_152981

private abbrev Sample := ∀ k : ℕ, Fin (k + 1)

private noncomputable def uniform (k : ℕ) : Measure (Fin (k + 1)) :=
  (PMF.uniformOfFintype _).toMeasure

private instance uniformProbability (k : ℕ) : IsProbabilityMeasure (uniform k) := by
  unfold uniform
  infer_instance

private noncomputable def distribution : Measure Sample := Measure.infinitePi uniform

private instance distributionProbability : IsProbabilityMeasure distribution := by
  unfold distribution
  infer_instance

-- Each block of indices is assigned to one outcome of one experiment.
private def attend (x : Sample) (t : ℕ) : Bool :=
  decide ((x (Nat.unpair t.log2).1).val = (Nat.unpair t.log2).2)

private theorem measurableAttend : Measurable attend := by
  apply measurable_pi_lambda
  intro t
  let label := Nat.unpair t.log2
  have hEval : Measurable (fun x : Sample => x label.1) := measurable_pi_apply label.1
  exact (measurable_of_finite (fun y : Fin (label.1 + 1) => decide (y.val = label.2))).comp hEval

private theorem ratioBound (S : Set ℕ) (n : ℕ) : countingRatio S n ≤ 1 := by
  classical
  unfold countingRatio
  by_cases hn : n = 0
  · simp [hn]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2
    simp only [one_mul]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private theorem finiteDensity {S : Set ℕ} (hS : S.Finite) : upperDensity S = 0 := by
  classical
  have hless (n) : countingRatio S n ≤ (hS.toFinset.card : ℝ) / n := by
    unfold countingRatio
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (by
      intro t ht
      exact hS.mem_toFinset.mpr (Finset.mem_filter.mp ht).2)
  have hnonneg (n) : 0 ≤ countingRatio S n := by
    unfold countingRatio
    positivity
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat _) hnonneg hless).limsup_eq

private theorem attendanceDensity (x : Sample) :
    (1 / 2 : ℝ) ≤ upperDensity {t | attend x t = true} := by
  classical
  apply le_limsup_of_frequently_le
  · rw [frequently_atTop]
    intro k
    let m := Nat.pair k (x k).val
    let N : ℕ := 2 ^ (m + 1)
    have hlarge : m ≤ N :=
      (Nat.le_succ m).trans (show m + 1 < 2 ^ (m + 1) from Nat.lt_two_pow_self).le
    refine ⟨N, (Nat.left_le_pair _ _).trans hlarge, ?_⟩
    have hsub : Finset.Ico (2 ^ m) N ⊆
        (Finset.range N).filter (fun t => attend x t = true) := by
      intro t ht
      obtain ⟨ht₁, ht₂⟩ := Finset.mem_Ico.mp ht
      have hpos : t ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) ht₁)
      have hm : t.log2 = m := (Nat.log2_eq_iff hpos).mpr ⟨ht₁, ht₂⟩
      have hlabel : Nat.unpair t.log2 = (k, (x k).val) := by
        rw [hm]
        exact Nat.unpair_pair _ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht₂, ?_⟩
      unfold attend
      rw [hlabel]
      simp
    have hlen : (Finset.Ico (2 ^ m) N).card = 2 ^ m := by
      simp [Nat.card_Ico, N, pow_succ, mul_two]
    have hc := (Finset.card_le_card hsub)
    rw [hlen] at hc
    unfold countingRatio
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (pow_pos (by omega : 0 < (2 : ℕ)) _)
    apply (le_div_iff₀ hNpos).mpr
    have hfilter :
        @Finset.filter ℕ (fun t => t ∈ {i | attend x i = true})
          (fun _ => Classical.propDecidable _) (Finset.range N) =
          (Finset.range N).filter (fun t => attend x t = true) := by
      ext t
      simp only [Finset.mem_filter, Set.mem_ofPred_eq]
    have hn : (N : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
      simp [N, pow_succ, mul_comm]
    rw [hfilter, hn]
    have hc' : ((2 ^ m : ℕ) : ℝ) ≤
        (((Finset.range N).filter (fun t => attend x t = true)).card : ℝ) := by exact_mod_cast hc
    linarith
  · exact ⟨1, Filter.eventually_map.mpr (Eventually.of_forall (ratioBound _))⟩

private theorem attendanceProbability (t : ℕ) :
    distribution {x | attend x t = true} =
      if (Nat.unpair t.log2).2 < (Nat.unpair t.log2).1 + 1
      then (((Nat.unpair t.log2).1 + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  let k := (Nat.unpair t.log2).1
  let j := (Nat.unpair t.log2).2
  change _ = if j < k + 1 then ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
  by_cases hj : j < k + 1
  · rw [if_pos hj]
    let v : Fin (k + 1) := ⟨j, hj⟩
    have he : {x | attend x t = true} = (fun x : Sample => x k) ⁻¹' {v} := by
      ext x
      simp [attend, k, j, v, Fin.ext_iff]
    rw [he, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton v),
      distribution, Measure.infinitePi_map_eval, uniform, PMF.toMeasure_apply_singleton _
        _ (measurableSet_singleton v), PMF.uniformOfFintype_apply, Fintype.card_fin]
  · rw [if_neg hj]
    have he : {x | attend x t = true} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, attend, decide_eq_true_eq, mem_empty_iff_false, iff_false]
      intro h
      have h' : (x k).val = j := h
      apply hj
      rw [← h']
      exact (x k).isLt
    simp [he]

private theorem popularFinite (b : ℝ≥0∞) (hb : 0 < b) :
    {t | b ≤ distribution {x | attend x t = true}}.Finite := by
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hb.ne')
  apply (finite_Iio (2 ^ (K ^ 2 + 1))).subset
  intro t ht
  change b ≤ distribution {x | attend x t = true} at ht
  rw [attendanceProbability] at ht
  let k := (Nat.unpair t.log2).1
  let j := (Nat.unpair t.log2).2
  change b ≤ (if j < k + 1 then ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) at ht
  split at ht
  · rename_i hj
    have hk : k + 1 < K := by
      have hh : ((k + 1 : ℕ) : ℝ≥0∞) ≤ b⁻¹ := by
        simpa only [inv_inv] using ENNReal.inv_le_inv' ht
      exact_mod_cast hh.trans_lt hK
    have hmax : max k j + 1 ≤ K := by omega
    have hlog : t.log2 < K ^ 2 := by
      have hp : Nat.pair k j = t.log2 := Nat.pair_unpair _
      rw [← hp]
      exact (Nat.pair_lt_max_add_one_sq _ _).trans_le (by gcongr)
    exact Nat.lt_log2_self.trans_le (by gcongr; omega)
  · exact (not_le_of_gt hb ht).elim

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152981.main) := by
  intro h
  let : MetricSpace OMA.Sample := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨b, S, hb, hD, hP⟩ := h OMA.Sample OMA.distribution OMA.attend
    OMA.measurableAttend (1 / 2) (by norm_num) (ae_of_all _ OMA.attendanceDensity)
  have hfin := (OMA.popularFinite (ENNReal.ofReal b) (ENNReal.ofReal_pos.mpr hb)).subset hP
  rw [OMA.finiteDensity hfin] at hD
  exact (not_lt_of_ge hb.le) hD
