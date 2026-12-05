import OMAStatements.S_mo_46462

open OMA.S_mo_46462

theorem OMA.solution : type_of% @OMA.S_mo_46462.main := by
  intro R _ ι n L
  classical
  apply le_antisymm
  · apply le_iInf; intro c
    apply Ideal.radical_mono
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (∏ j, L i j) ∈ choiceIdeal L c
    rw [← Finset.mul_prod_erase Finset.univ (fun j => L i j) (Finset.mem_univ (c i))]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro P ⟨hle, hp⟩
    haveI : P.IsPrime := hp
    have ex (i : ι) : ∃ j, L i j ∈ P := by
      have hm : (∏ j, L i j) ∈ P := hle (Ideal.subset_span ⟨i,rfl⟩)
      simpa using Ideal.IsPrime.prod_mem_iff.mp hm
    choose c hc using ex
    apply (iInf_le _ c).trans
    apply hp.radical_le_iff.mpr
    exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hc i)
