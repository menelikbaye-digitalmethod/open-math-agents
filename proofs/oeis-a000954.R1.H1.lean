import OMAReductions.R_oeis_a000954_R1

/-! For each even input in the finite range, the kernel searches for a small
prime summand and checks the complementary summand. -/

set_option maxHeartbeats 6000000 in
private theorem bounded (k : ℕ) (hlo : 2 ≤ k) (hhi : k ≤ 501) :
    ∃ p : Fin 128, p.val ≤ k + k ∧ p.val.Prime ∧ (k + k - p.val).Prime := by
  interval_cases k <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a000954_R1.H1 := by
  intro n h2 he hn
  obtain ⟨k, rfl⟩ := he
  obtain ⟨p, hpk, hp, hq⟩ := bounded k (by omega) (by omega)
  exact ⟨p.val, k + k - p.val, hp, hq, Nat.add_sub_of_le hpk⟩
