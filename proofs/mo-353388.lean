import OMAStatements.S_mo_353388

theorem OMA.solution : type_of% @OMA.S_mo_353388.main := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro p q r hp hq hr
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  constructor
  · intro h
    have hqr : q < r := by nlinarith
    refine ⟨r - q, r + q, Nat.sub_pos_of_lt hqr, ?_, ?_, ?_, ?_, ?_⟩
    · have hqpos : 0 < q := hq.pos
      omega
    · zify [le_of_lt hqr, hp1] at h ⊢
      linarith
    · omega
    · omega
    · omega
  · rintro ⟨d, e, _, hde, hmul, hmod, hq_eq, hr_eq⟩
    have h1 : 2 * q = e - d := by omega
    have h2 : 2 * r = e + d := by omega
    zify [le_of_lt hde, hp1] at hmul h1 h2 ⊢
    nlinarith
