import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3

/-- Kummer: a carry at position `j` when adding `n + n` in base `p` gives `p ∣ C(2n, n)`. -/
lemma one_le_padicValNat_centralBinom_of_carry (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j)
    (h : p ^ j ≤ 2 * (n % p ^ j)) : 1 ≤ padicValNat p n.centralBinom := by
  have := Fact.mk hp
  have hjle : p ^ j ≤ 2 * n := le_trans h (by have := Nat.mod_le n (p ^ j); omega)
  have hlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hjle
  have hv : padicValNat p n.centralBinom = ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]; exact padicValNat_choose (by omega) (by omega)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, ?_⟩
    rw [show 2 * n - n = n by omega]; omega
  rw [hv]; exact Finset.card_pos.2 ⟨j, hmem⟩

/-- A carry in `n + n` makes the base-`p` digit sum of `2n` smaller than twice that of `n`. -/
lemma digit_sum_lt_of_carry : ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum := by
  intro p n hp hc
  obtain ⟨j, hj, h⟩ := hc
  have := Fact.mk hp
  have h1 := one_le_padicValNat_centralBinom_of_carry n p j hp hj h
  have e := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at e
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h2 : 1 ≤ (p - 1) * padicValNat p n.centralBinom := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (by omega))
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3.H2 := digit_sum_lt_of_carry
