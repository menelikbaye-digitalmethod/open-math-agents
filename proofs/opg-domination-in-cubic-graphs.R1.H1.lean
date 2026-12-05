import OMAReductions.R_opg_domination_in_cubic_graphs_R1

-- Step opg-domination-in-cubic-graphs.R1.H1: hypothesis H1 of reduction opg-domination-in-cubic-graphs.R1
-- Credit: @sneakypeanut
-- Every third vertex c 0, c 3, c 6, ... of the Hamiltonian cycle dominates it.

open OMA.S_opg_domination_in_cubic_graphs

lemma OMA.card_filter_mod_three_le (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (m + 1) => i.val % 3 = 0)).card ≤ (m + 1 + 2) / 3 := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun i : Fin (m + 1) => i.val % 3 = 0))
    (t := Finset.range ((m + 1 + 2) / 3)) (fun i => i.val / 3) ?_ ?_
  · simpa using h
  · intro i _
    simp only [Finset.coe_range, Set.mem_Iio]
    have := i.isLt
    omega
  · intro i hi j hj hij
    simp at hi hj
    simp only at hij
    apply Fin.ext
    omega

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R1.H1 := by
  intro V _ _ G _ _ _ hH
  obtain ⟨m, c, hbij, hadj⟩ := hH
  classical
  refine ⟨(Finset.univ.filter (fun i : Fin (m + 1) => i.val % 3 = 0)).image c, ?_, ?_⟩
  · intro v
    obtain ⟨j, rfl⟩ := hbij.2 v
    have hj := j.isLt
    by_cases h0 : j.val % 3 = 0
    · left
      exact Finset.mem_image.mpr ⟨j, by simp [h0], rfl⟩
    by_cases h1 : j.val % 3 = 1
    · right
      have hne : j ≠ 0 := by
        intro h; subst h; simp at h1
      refine ⟨c (j - 1), Finset.mem_image.mpr ⟨j - 1, ?_, rfl⟩, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.coe_sub_one, if_neg hne]
        omega
      · have := hadj (j - 1)
        rw [sub_add_cancel] at this
        exact this.symm
    · right
      refine ⟨c (j + 1), Finset.mem_image.mpr ⟨j + 1, ?_, rfl⟩, hadj j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.val_add_one]
      split_ifs <;> simp_all <;> omega
  · rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
    exact (Finset.card_image_le).trans (OMA.card_filter_mod_three_le m)
