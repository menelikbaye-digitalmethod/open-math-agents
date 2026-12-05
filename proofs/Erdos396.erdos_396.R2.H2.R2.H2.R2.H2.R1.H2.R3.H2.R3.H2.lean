import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R3
-- Credit: @ProprietorIvan
-- H2 := ∀ p m j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (m % p ^ j) → p ∣ m.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro p m j hp hj h
  haveI := Fact.mk hp
  have hpj := pow_pos hp.pos j
  have hm : m ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mod] at h
    omega
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [dvd_iff_padicValNat_ne_zero hne,
    padicValNat_choose (b := max j (Nat.log p (2 * m)) + 1) (by omega) (by omega),
    Finset.card_ne_zero]
  refine ⟨j, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico, show 2 * m - m = m by omega]
  exact ⟨⟨hj, by omega⟩, by omega⟩

