import OMAStatements.S_mo_378234

-- Problem: mo-378234
-- Credit: @Aryan-Poonacha

open MeasureTheory Filter Topology

theorem fat_set : ∃ E : Set (EuclideanSpace ℝ (Fin 1)), IsClosed E ∧ Bornology.IsBounded E ∧
    interior E = ∅ ∧ 0 < volume E := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin 1))
  have h0 : volume (Set.range u) = 0 := (Set.countable_range u).measure_zero _
  have hB : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Metric.measure_closedBall_pos _ _ one_pos
  obtain ⟨U, hUs, hUo, hUm⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) _ _ (h0 ▸ hB)
  refine ⟨Metric.closedBall 0 1 \ U, Metric.isClosed_closedBall.sdiff hUo,
    Metric.isBounded_closedBall.subset Set.sdiff_subset, ?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨i, hi⟩ := hu.exists_mem_open isOpen_interior ⟨x, hx⟩
    exact (interior_subset hi).2 (hUs ⟨i, rfl⟩)
  · calc (0 : ENNReal) < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) - volume U :=
          tsub_pos_of_lt hUm
      _ ≤ volume (Metric.closedBall 0 1 \ U) := le_measure_sdiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378234.main) := by
  intro h
  obtain ⟨E, hEc, hEb, hEi, hEm⟩ := fat_set
  set f : EuclideanSpace ℝ (Fin 1) → ℂ := E.indicator (fun _ => (1 : ℂ)) with hf
  have hsupp : Function.support f = E := by
    rw [hf, Set.support_indicator, Function.support_const one_ne_zero, Set.inter_univ]
  have hts : tsupport f = E := by rw [tsupport, hsupp, hEc.closure_eq]
  have hcs : HasCompactSupport f := by
    rw [HasCompactSupport, hts]; exact hEb.isCompact_closure.of_isClosed_subset hEc subset_closure
  have hmem : MemLp f 2 :=
    memLp_indicator_const 2 hEc.measurableSet _ (Or.inr (hEb.measure_lt_top).ne)
  obtain ⟨g, hlim, hsub⟩ := h 1 f hmem hcs
  have hg : ∀ k, ⇑(g k) = 0 := by
    intro k
    funext x
    by_contra hx
    have hopen : IsOpen {y | g k y ≠ 0} := isOpen_ne_fun (g k).continuous continuous_const
    have : {y | g k y ≠ 0} ⊆ interior E :=
      interior_maximal (fun y hy => hts ▸ hsub k (subset_tsupport _ hy)) hopen
    rw [hEi] at this
    exact this hx
  simp only [hg, sub_zero] at hlim
  have hz : eLpNorm f 2 volume = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [eLpNorm_eq_zero_iff hmem.1 (by norm_num)] at hz
  have : volume {x | f x ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hz; simpa using hz
  rw [show {x | f x ≠ 0} = E from hsupp] at this
  exact hEm.ne' this
