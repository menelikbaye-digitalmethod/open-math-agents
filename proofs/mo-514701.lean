import OMAStatements.S_mo_514701

open MeasureTheory Set Filter
open scoped ENNReal Topology


open OMA.S_mo_514701

theorem OMA.solution : type_of% @OMA.S_mo_514701.main := by
  rintro ⟨μ, hμ, h⟩
  letI : IsProbabilityMeasure μ := hμ
  let A : ℕ → Set UnitCube := fun i => {x | (1 / 2 : ℝ) ≤ x.val i}
  let T : ℕ → Set UnitCube := fun n => ⋃ i : ℕ, ⋃ (_ : n ≤ i), A i
  have hA (i : ℕ) : MeasurableSet (A i) :=
    measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_subtype_coe)
  have hT (n : ℕ) : MeasurableSet (T n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA i
  have hm : Antitone T := by
    intro a b hab x hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hbi, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hab.trans hbi, hxi⟩⟩
  have hEmpty : (⋂ n, T n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hz : Tendsto (fun i => (x.val i) ^ 2) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using x.property.1.tendsto_cofinite_zero
    have he := hz.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ 2 by norm_num)
    obtain ⟨n, hn⟩ := eventually_atTop.mp he
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    obtain ⟨hni, hxi⟩ := mem_iUnion.mp hi
    change (1 / 2 : ℝ) ≤ x.val i at hxi
    exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hxi 2)) (hn i hni)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hT n).nullMeasurableSet) hm ⟨0, measure_ne_top μ _⟩
  rw [hEmpty, measure_empty] at hlim
  have hlow (n : ℕ) : (1 / 2 : ℝ≥0∞) ≤ μ (T n) := by
    rw [← h n]
    exact measure_mono fun _ hx => mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
  have hf : (1 / 2 : ℝ≥0∞) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hlow)
  norm_num at hf

