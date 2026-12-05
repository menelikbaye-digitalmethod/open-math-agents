import OMAStatements.S_mo_264571

open OMA.S_mo_264571 in
theorem OMA.solution : type_of% @OMA.S_mo_264571.main := by
  intro G _ _ H _
  let w := lowerWielandt G
  have hanti : Antitone w := antitone_nat_of_succ_le fun a =>
    (iInf₂_le (w a) le_rfl).trans ((iInf₂_le (w a) (.refl _)).trans inf_le_right)
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (Set.range w).toFinite.exists_minimal (Set.range_nonempty w)
  have hlast : w N ≤ lastWielandt G :=
    le_iInf fun k => (hN (Set.mem_range_self _) (hanti (le_max_left N k))).trans
      (hanti (le_max_right N k))
  exact (iInf_le w (N + 1)).trans (iInf₂_le _ (hlast.trans le_sup_right))
