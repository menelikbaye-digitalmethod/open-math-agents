import OMAStatements.S_mo_342160

open OMA.S_mo_342160 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_342160.main := by
  classical
  intro n F s c μ hμ hs
  have addCost (z : Fin n → ℝ) (u : Finset (Fin n)) :
      cost (c + z) u = cost c u + cost z u := by simp [cost, Finset.sum_add_distrib]
  have contCost (u : Finset (Fin n)) : Continuous (fun z : Fin n → ℝ => cost z u) := by
    unfold cost
    fun_prop
  constructor
  · let H : Set (Fin n → ℝ) := ⋂ t ∈ F, {z | cost z s - cost z t ≤ cost c t - cost c s}
    have closedH : IsClosed H := isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le ((contCost s).sub (contCost t)) continuous_const
    have eqset : {z | ¬ optimal F s (c + z)} = Hᶜ := by
      ext z
      change (¬ optimal F s (c + z)) ↔ ¬ z ∈ H
      apply not_congr
      simp only [H, mem_iInter, mem_setOf_eq, optimal, hs.1, true_and, addCost]
      constructor <;> intro h t ht <;> specialize h t ht <;> linarith
    rw [eqset, measure_compl closedH.measurableSet (measure_ne_top _ _), measure_univ]
  · let H : Set (Fin n → ℝ) := ⋂ t ∈ F.erase s, {z | cost z s - cost z t < cost c t - cost c s}
    have measH : MeasurableSet H := MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      (isOpen_lt ((contCost s).sub (contCost t)) continuous_const).measurableSet
    have eqset : {z | ∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)} = Hᶜ := by
      ext z
      simp only [H, mem_compl_iff, mem_iInter, mem_setOf_eq, Finset.mem_erase, not_forall,
        exists_prop, not_lt]
      constructor
      · rintro ⟨t, ht, hn, _, hm⟩
        refine ⟨t, ⟨hn, ht⟩, ?_⟩
        have h := hm s hs.1
        simp only [addCost] at h
        linarith
      · rintro ⟨t, ⟨hn, ht⟩, h⟩
        obtain ⟨u, hu, hm⟩ := F.exists_min_image (cost (c + z)) ⟨s, hs.1⟩
        by_cases eq : u = s
        · subst u
          refine ⟨t, ht, hn, ht, fun v hv => le_trans ?_ (hm v hv)⟩
          simp only [addCost]
          linarith
        · exact ⟨u, hu, eq, hu, hm⟩
    rw [eqset, measure_compl measH (measure_ne_top _ _), measure_univ]
