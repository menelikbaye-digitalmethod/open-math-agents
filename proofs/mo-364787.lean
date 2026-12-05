import OMAStatements.S_mo_364787

open MatrixGroups CongruenceSubgroup

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364787.main) := by
  intro h
  obtain ⟨f, χ, hf, _⟩ := h 2 ⟨1, rfl⟩ 1 (by decide)
  have hlevel : Gamma1 1 = ⊤ := by
    apply top_unique
    intro γ _
    rw [Gamma1_mem]
    exact ⟨Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩
  have hgroup : (↑(Gamma1 1) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    rw [← Gamma_one_coe_eq_SL, Gamma_one_top, hlevel]
  have hs : Subsingleton (ModularForm (Gamma1 1) 2) := by
    rw [hgroup]
    have hz := rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero
    exact ⟨fun u v => (hz u).trans (hz v).symm⟩
  exact hf (hs.elim f 0)
