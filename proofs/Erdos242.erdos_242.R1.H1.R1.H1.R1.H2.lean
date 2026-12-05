import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1

/-! The three allowed residue classes yield explicit Erdős–Straus identities. -/

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1.H2 := by
  intro p _ h24 _ h11
  rcases h11 with h | h | h
  case' inl =>
    obtain ⟨k, rfl⟩ : ∃ k, p = 44 * k + 29 := ⟨p / 44, by omega⟩
    refine ⟨4 * (3*k+2), 44 * (3*k+2), 11 * (3*k+2) * (44*k+29),
      ?_, ?_, ?_, ?_⟩
  case' inr.inl =>
    obtain ⟨k, rfl⟩ : ∃ k, p = 44 * k + 41 := ⟨p / 44, by omega⟩
    refine ⟨11 * (k+1), 4 * (k+1) * (44*k+41), 44 * (k+1) * (44*k+41),
      ?_, ?_, ?_, ?_⟩
  case' inr.inr =>
    obtain ⟨k, rfl⟩ : ∃ k, p = 88 * k + 65 := ⟨p / 88, by omega⟩
    refine ⟨22 * (k+1), (k+1) * (88*k+65), 22 * (k+1) * (88*k+65),
      ?_, ?_, ?_, ?_⟩
  all_goals first | omega | nlinarith | (push_cast; field_simp; ring)
