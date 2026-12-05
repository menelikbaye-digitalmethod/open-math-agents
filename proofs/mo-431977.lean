import OMAStatements.S_mo_431977

open OMA.S_mo_431977 MeasureTheory Set Filter
open scoped NNReal Topology

namespace DeterministicFlow

lemma cont (t : ℝ≥0) : Continuous (flow t) := by
  unfold flow
  exact continuous_id.div₀ (continuous_const.add (continuous_const.mul continuous_id))
    (fun x => ne_of_gt (by positivity))

lemma unique_inv (ν : ProbabilityMeasure ℝ≥0) :
    (∀ t, (ν : Measure ℝ≥0).map (flow t) = ν) ↔ (ν : Measure ℝ≥0) = Measure.dirac 0 := by
  constructor
  · intro h
    have hbound (n : ℕ) : ∀ᵐ x ∂(ν : Measure ℝ≥0), x < 1 / (n+1 : ℝ≥0) := by
      rw [← h (n+1), ae_map_iff (cont _).aemeasurable measurableSet_Iio]
      apply ae_of_all
      intro x
      change x / (1 + (n+1 : ℝ≥0)*x) < 1/(n+1 : ℝ≥0)
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul, mul_comm x]
      exact lt_add_of_pos_left _ zero_lt_one
    have hall := ae_all_iff.mpr hbound
    have he : (fun x : ℝ≥0 => x) =ᵐ[(ν : Measure ℝ≥0)] (fun _ => 0) := by
      filter_upwards [hall] with x hx
      by_contra hn
      obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (pos_of_ne_zero hn)
      exact (not_lt.mpr (hx n).le) hn'
    calc
      (ν : Measure ℝ≥0) = (ν : Measure ℝ≥0).map id := Measure.map_id.symm
      _ = (ν : Measure ℝ≥0).map (fun _ => 0) := Measure.map_congr he
      _ = _ := by simp [Measure.map_const]
  · intro h t
    rw [h,Measure.map_dirac' (cont _).measurable]
    simp [flow]

end DeterministicFlow

theorem OMA.solution : type_of% @OMA.S_mo_431977.main := by
  refine ⟨by simp [flow],?_,DeterministicFlow.unique_inv,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s t x
    apply NNReal.eq
    push_cast [flow]
    field_simp
    ring
  · intro t x
    exact Measure.map_dirac' (measurable_pi_apply t) _
  · apply MeasureTheory.continuous_diracProba.continuousAt.tendsto.comp
    simpa [flow,one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun t : ℝ≥0 => le_add_self) tendsto_id))
  · intro s
    rw [law,Measure.map_dirac' (measurable_pi_lambda _ (fun t => measurable_pi_apply (s+t)))]
    simp [flow]
  · apply Set.eq_univ_of_forall
    intro t
    exact Set.mem_iUnion.mpr ⟨⌊t⌋₊,Nat.floor_le ((bot_le : (0:ℝ≥0) ≤ t)),Nat.lt_floor_add_one t⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro t ⟨hi,hi'⟩ ⟨hj,hj'⟩
    have hfi : ⌊t⌋₊ = i := (Nat.floor_eq_iff (bot_le : (0:ℝ≥0) ≤ t)).mpr ⟨hi,hi'⟩
    have hfj : ⌊t⌋₊ = j := (Nat.floor_eq_iff (bot_le : (0:ℝ≥0) ≤ t)).mpr ⟨hj,hj'⟩
    exact hij (hfi.symm.trans hfj)
  · intro j
    exact ⟨⟨le_rfl,lt_add_of_pos_right _ zero_lt_one⟩, measurableSet_lt measurable_const (measurable_pi_apply _)⟩
  · have he (j : ℕ) : |((law 1) (event j)).toReal - ((law 0) (event j)).toReal| = 1 := by
      have hm : MeasurableSet (event j) := measurableSet_lt measurable_const (measurable_pi_apply _)
      have hp : (fun t => flow t 1) ∈ event j := by change 0 < 1/(1+(_ : ℝ≥0)*1); positivity
      have hz : (fun t => flow t 0) ∉ event j := by simp [event,flow]
      simp [law,Measure.dirac_apply' _ hm,hp,hz]
    simp_rw [he]
    intro h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
