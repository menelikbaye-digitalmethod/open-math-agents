import OMAReductions.R_oeis_a108068_R1

-- Credit: @RiverMint78

private lemma fac_seven : Nat.factorial 7 = 5040 := by decide

private lemma lt_seven_of_mul_fac_eq {i j : ℕ}
    (h : Nat.factorial i * Nat.factorial j = 720) : i < 7 := by
  by_contra hge
  have hi7 : 7 ≤ i := by omega
  have hle : Nat.factorial 7 ≤ Nat.factorial i := Nat.factorial_le hi7
  rw [fac_seven] at hle
  have hj : 1 ≤ Nat.factorial j := Nat.factorial_pos j
  have hmul : 5040 * 1 ≤ Nat.factorial i * Nat.factorial j := Nat.mul_le_mul hle hj
  omega

private lemma filter_720_eq :
    (Finset.range (720 + 1) ×ˢ Finset.range (720 + 1)).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720) =
    (Finset.range 7 ×ˢ Finset.range 7).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    have hp1 : p.1 < 7 := lt_seven_of_mul_fac_eq h
    have hcomm : Nat.factorial p.2 * Nat.factorial p.1 = 720 := by
      rw [Nat.mul_comm]
      exact h
    have hp2 : p.2 < 7 := lt_seven_of_mul_fac_eq hcomm
    exact ⟨⟨hp1, hp2⟩, h⟩
  · rintro ⟨⟨hp1, hp2⟩, h⟩
    exact ⟨⟨by omega, by omega⟩, h⟩

private lemma card_7_eq :
    ((Finset.range 7 ×ˢ Finset.range 7).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)).card = 6 := by
  decide

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  unfold OMA.S_oeis_a108068.a
  rw [filter_720_eq]
  exact card_7_eq
