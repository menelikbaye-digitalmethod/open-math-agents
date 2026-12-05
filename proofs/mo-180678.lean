import OMAStatements.S_mo_180678

open MeasureTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_180678.main := by
  intro X _ _ _ _ μ n hn
  letI := borel (Compacts X)
  letI : BorelSpace (Compacts X) := ⟨rfl⟩
  rcases hn with rfl | hσ
  · refine ⟨μ.map (fun x => ({x} : Compacts X)), ?_⟩
    intro U hU
    rw [Measure.map_apply Compacts.continuous_singleton.measurable
      (Compacts.isOpen_subsets_of_isOpen hU).measurableSet, pow_one]
    congr 1
    ext x
    simp
  · letI : SigmaFinite μ := hσ
    let f : (Fin n → X) → Compacts X := fun x => Finset.univ.sup fun i => {x i}
    have hf : Continuous f := by
      dsimp [f]
      fun_prop
    refine ⟨(Measure.pi (fun _ : Fin n => μ)).map f, ?_⟩
    intro U hU
    rw [Measure.map_apply hf.measurable (Compacts.isOpen_subsets_of_isOpen hU).measurableSet]
    have hpre : f ⁻¹' {K : Compacts X | (K : Set X) ⊆ U} =
        Set.univ.pi (fun _ : Fin n => U) := by
      ext x
      change (↑(Finset.univ.sup (fun i => ({x i} : Compacts X))) : Set X) ⊆ U ↔ _
      simp [Compacts.coe_finset_sup, Finset.sup_eq_iSup, Set.iUnion_subset_iff, Set.mem_pi, Set.range_subset_iff]
    rw [hpre, Measure.pi_pi]
    simp
