import OMAReductions.R_Erdos396_erdos_396_R8

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8.H1 := by
  refine fun k n hkn => ⟨fun hdvd p hp hpk hpD => ?_, fun hs hl => ?_⟩
  · by_contra! hlt
    obtain ⟨i, hi, c, hc⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp (Nat.descFactorial_eq_prod_range n (k + 1) ▸ hpD)
    have hpos : 0 < ((n + n).choose n).factorization p := by
      simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using
        hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) (hpD.trans hdvd)
    rw [Nat.factorization_choose' (b := Nat.log p (n + n) + 1) hp (by omega)] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    rcases lt_or_ge j 2 with h2 | h2
    · obtain rfl : j = 1 := by omega
      have hi' := Finset.mem_range.mp hi
      have hmod : n % p = i := by
        rw [show n = i + p * c by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [pow_one, hmod] at hj; omega
    · have := Nat.pow_le_pow_right hp.pos h2
      have := Nat.mod_le n (p ^ j); omega
  · rw [← Nat.factorization_le_iff_dvd (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega)) (Nat.centralBinom_ne_zero n)]
    intro p
    by_cases hp : p.Prime
    · by_cases hc : p ≤ 2 * k ∨ p ^ 2 ≤ 2 * n
      · exact hs p hp hc
      · push_neg at hc; rw [Nat.factorization_eq_zero_of_not_dvd (hl p hp hc.1 hc.2)]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
