import OMAReductions.R_Erdos1059_erdos_1059_R1

/-! Proof of H1 for Erdos1059.erdos_1059.R1. -/

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1059_erdos_1059_R1.H1 := by
  intro h2
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, hp, hfac⟩ := h2 (N + 1)
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  rintro d ⟨hd_lt, k, rfl⟩
  have hfac_d : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = p - k ! := by
    by_cases hk0 : k = 0
    · subst hk0
      simpa using hfac 1 le_rfl (by simpa using hd_lt)
    · exact hfac k (by omega) hd_lt
  rcases hfac_d with ⟨a, b, ha2, hb2, hab⟩
  refine ⟨by nlinarith, ?_⟩
  rw [← hab]
  exact Nat.not_prime_mul (by omega) (by omega)
