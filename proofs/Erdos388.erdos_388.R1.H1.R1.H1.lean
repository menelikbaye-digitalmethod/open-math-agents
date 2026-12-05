import OMAReductions.R_Erdos388_erdos_388_R1_H1_R1

-- Step Erdos388.erdos_388.R1.H1.R1.H1: hypothesis H1 of reduction Erdos388.erdos_388.R1.H1.R1
-- Credit: @luciuscarr
-- If b ≥ a + k₁ and k₁ ≤ k₂, the product of k₂ consecutive integers above b is strictly larger
-- than the product of k₁ consecutive integers above a, termwise and then by adding factors.

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R1.H1 := by
  intro k₁ k₂ h1 h2 h12
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hab heq
  have hlt : ∏ i ∈ Finset.Icc 1 k₁, (a + i) < ∏ j ∈ Finset.Icc 1 k₁, (b + j) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · exact ⟨1, by simp; omega⟩
  have hle : ∏ j ∈ Finset.Icc 1 k₁, (b + j) ≤ ∏ j ∈ Finset.Icc 1 k₂, (b + j) := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · exact Finset.Icc_subset_Icc le_rfl h12
    · intro i _ _; omega
  omega
