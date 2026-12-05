import OMAStatements.S_mo_411906

open OMA.S_mo_411906

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  let A : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0]
  have hmem_cone : A ∈ cone := by
    refine ⟨A, 1, ?_, by simp⟩
    have hrange_eq : LinearMap.range A.mulVecLin = Submodule.span ℂ ({![(1 : ℂ), 0]} : Set (Fin 2 → ℂ)) := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hv : A.mulVecLin v = v 0 • ![(1 : ℂ), 0] := by
          ext i
          fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨![1, 0, 0], ?_⟩
        ext i
        fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [Matrix.rank, hrange_eq, finrank_span_singleton]
    intro h0
    have := congrFun h0 0
    simp at this
  have hmem_prop : A ∈ proposed := h ▸ hmem_cone
  have hval : ((Complex.normSq (A 0 0) + Complex.normSq (A 0 1) +
      Complex.normSq (A 0 2) + Complex.normSq (A 1 0) : ℝ) : ℂ) +
      (A 1 1) ^ 2 + (A 1 2) ^ 2 = 0 := hmem_prop
  have h00 : A 0 0 = 1 := rfl
  have h01 : A 0 1 = 0 := rfl
  have h02 : A 0 2 = 0 := rfl
  have h10 : A 1 0 = 0 := rfl
  have h11 : A 1 1 = 0 := rfl
  have h12 : A 1 2 = 0 := rfl
  rw [h00, h01, h02, h10, h11, h12] at hval
  norm_num at hval
