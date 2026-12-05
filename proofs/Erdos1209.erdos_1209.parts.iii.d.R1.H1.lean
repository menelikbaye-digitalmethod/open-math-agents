import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R1

-- Credit: @Oceanswave
/-! Mod-4 Fermat-tower invariance and bounded odd-prime-square bridge
(`Erdos1209.erdos_1209.parts.iii.d.R1.H1`). -/

private lemma four_dvd_two_pow_two_pow {k : ℕ} (hk : 1 ≤ k) : 4 ∣ 2 ^ (2 ^ k) := by
  have h2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  have hdvd : 2 ^ 2 ∣ 2 ^ (2 ^ k) := Nat.pow_dvd_pow 2 h2
  simpa using hdvd

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1.H1 := by
  rintro ⟨n, hn4, hinf⟩
  refine ⟨n, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro K
  obtain ⟨k, hk, hnodiv⟩ := hinf (K + 1)
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hkK : K < k := lt_of_lt_of_le (Nat.lt_succ_self K) ((le_max_left _ _).trans hk)
  refine ⟨k, ?_, hkK⟩
  change Squarefree (n + 2 ^ (2 ^ k))
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  rw [← sq] at hdvd
  have hN_pos : 0 < n + 2 ^ (2 ^ k) := Nat.add_pos_right n (pow_pos (by decide) _)
  have hp_sq_le : p ^ 2 ≤ n + 2 ^ (2 ^ k) := Nat.le_of_dvd hN_pos hdvd
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h4N : 4 ∣ n + 2 ^ (2 ^ k) := by simpa using hdvd
    have h4pow : 4 ∣ 2 ^ (2 ^ k) := four_dvd_two_pow_two_pow hk1
    have h4n : 4 ∣ n := (Nat.dvd_add_left h4pow).mp h4N
    exact hn4 (Nat.mod_eq_zero_of_dvd h4n)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  exact hnodiv p hp hp3 hp_sq_le hdvd
