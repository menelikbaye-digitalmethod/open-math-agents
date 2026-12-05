import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2

/- Kummer: a carry at digit position j (p^j ≤ 2(n mod p^j)) makes the p-adic valuation of C(2n,n) positive. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2.H1 := by
  have A1 : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
    intro n p j hp hj h
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hne : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
    rw [hp.dvd_iff_one_le_factorization hne,
      Nat.factorization_choose hp (by omega) (b := Nat.log p (2 * n) + j + 1) (by omega),
      Finset.one_le_card]
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩⟩
    rw [show 2 * n - n = n by omega]; omega
  exact A1
