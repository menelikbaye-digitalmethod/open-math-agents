import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_c_R1

-- Credit: @Oceanswave
/-! Mod-30 Fermat-tower invariance and `Nat.minFac` trial-division bridge
(`Erdos1209.erdos_1209.parts.iii.c.R1.H1`). -/

private lemma two_pow_two_pow_mod_30 {k : ℕ} (hk : 2 ≤ k) : 2 ^ (2 ^ k) % 30 = 16 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have hsq : 2 ^ (2 ^ (m + 1 + 2)) = (2 ^ (2 ^ (m + 2))) * (2 ^ (2 ^ (m + 2))) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ, mul_two, pow_add]
    rw [hsq, Nat.mul_mod, ih]
    norm_num

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1.H1 := by
  rintro ⟨n, hn2, hn3, hn5, hinf⟩
  refine ⟨n, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro K
  obtain ⟨k, hk, hnodiv⟩ := hinf (K + 1)
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hkK : K < k := lt_of_lt_of_le (Nat.lt_succ_self K) ((le_max_left _ _).trans hk)
  refine ⟨k, ?_, hkK⟩
  set N := n + 2 ^ (2 ^ k)
  have hmod30 : 2 ^ (2 ^ k) % 30 = 16 := two_pow_two_pow_mod_30 hk2
  have := Nat.mod_le (2 ^ (2 ^ k)) 30
  have hlarge : 1 < N := by omega
  by_contra h
  have hp := Nat.minFac_prime (show N ≠ 1 by omega)
  have hd := Nat.minFac_dvd N
  apply hnodiv _ hp _ (Nat.minFac_sq_le_self (by omega) h) hd
  by_contra! small
  have := hp.two_le
  interval_cases q : N.minFac <;> omega
