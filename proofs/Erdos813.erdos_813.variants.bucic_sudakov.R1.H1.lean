import OMAReductions.R_Erdos813_erdos_813_variants_bucic_sudakov_R1

/-! For the nonpositive exponent range, every graph on at least one vertex
has a singleton clique, so the infimum of the clique numbers is at least one. -/

open Filter Erdos813

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_bucic_sudakov_R1.H1 := by
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h1 : 1 ≤ h n := by
    unfold h
    refine le_csInf ⟨_, ⊤, everySevenHasTriangle_top n, rfl⟩ ?_
    rintro _ ⟨G, _, rfl⟩
    have hc : G.IsClique (↑({⟨0, hn⟩} : Finset (Fin n))) := by simp
    simpa using hc.card_le_cliqueNum
  exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (sub_nonpos.mpr hε)).trans
    (by exact_mod_cast h1)
