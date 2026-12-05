import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3

/-! The finite slices by prime-factor count supply the required bound.
Original solve: @DPS0340; shortened by @P46V using Codex. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1 := by
  choose F hF using fun k : ℕ =>
    (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors (k + 1)).bddAbove
  refine ⟨F, fun n hn ha => hF _ ⟨hn, (Finset.card_erase_add_one ?_).symm⟩⟩
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn.2.ne'⟩
