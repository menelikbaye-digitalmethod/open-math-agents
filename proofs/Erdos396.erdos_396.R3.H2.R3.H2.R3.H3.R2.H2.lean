import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2

/- Digit r of n at least p/2 forces a carry at position r+1, so p divides C(2n,n) by Kummer. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2.H2 := by
  have carry : ∀ n p r : ℕ, p ≤ 2 * ((n / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    intro n p r h
    rw [Nat.mod_pow_succ, pow_succ]
    nlinarith [Nat.zero_le (n % p ^ r), Nat.zero_le (p ^ r)]
  have A1 : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
    intro n p j hp hj h
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hne : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
    rw [hp.dvd_iff_one_le_factorization hne,
      Nat.factorization_choose hp (by omega) (b := Nat.log p (2 * n) + j + 1) (by omega),
      Finset.one_le_card]
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩⟩
    rw [show 2 * n - n = n by omega]; omega
  intro n p r hp h
  exact A1 n p (r + 1) hp (by omega) (carry n p r h)
