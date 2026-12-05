import OMAStatements.S_arxiv_2604_22135

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22135.main := fun m n π hav hadj i hi => by
  by_contra! h
  have hlt : (i : ℕ) + 1 < n := by omega
  set k : Fin n := ⟨i + 1, hlt⟩
  have hk : k ≠ i := by simp [Fin.ext_iff, k]
  have hmax : ∀ t, t ≠ i → π t < π i := fun t ht => Fin.lt_def.2 (by
    have := (π t).isLt
    have : (π t : ℕ) ≠ π i := fun e => ht (π.injective (Fin.ext e))
    omega)
  have hcard : (Finset.Iic i).card ≤ (Finset.Ioi (π k)).card := by
    refine Finset.card_le_card_of_injOn π (fun j hj => ?_) π.injective.injOn
    simp only [Finset.coe_Iic, Finset.coe_Ioi, Set.mem_Iic, Set.mem_Ioi] at hj ⊢
    rcases hj.lt_or_eq with hj | rfl
    · by_contra! e
      refine hav ⟨j, i, k, hj, Fin.lt_def.2 (by simp [k]), lt_of_le_of_ne e fun e => ?_, hmax _ hk⟩
      have := congrArg Fin.val (π.injective e)
      simp [k] at this
      omega
    · exact hmax _ hk
  rw [Fin.card_Iic, Fin.card_Ioi] at hcard
  have h3 : |((π k : ℕ) : ℤ) - ((π i : ℕ) : ℤ)| ≤ m := hadj i hlt
  have := (abs_le.1 h3).1
  have := (π k).isLt
  omega
