import OMAStatements.S_mo_271939

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_271939.main := by
  intro n adj _ hHall
  classical
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun s : Fin n => Finset.univ.filter (fun t => adj s t))).mp hHall
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  refine ⟨fun s t => if t = f s then (1 : ℝ) else 0, ?_, ?_, ?_, ?_⟩
  · intro s t
    dsimp only
    split_ifs <;> norm_num
  · intro s t hna
    have hne : t ≠ f s := by
      intro h
      subst h
      have := hf_mem s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hna this
    simp [hne]
  · intro s
    simp
  · intro t
    obtain ⟨s₀, hs₀⟩ := hf_bij.2 t
    rw [Finset.sum_eq_single s₀]
    · simp [hs₀]
    · intro s _ hne
      have : t ≠ f s := by
        intro h
        exact hne (hf_inj (h.symm.trans hs₀.symm))
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ s₀) h
