import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3

/-!
# Step Erdos396.erdos_396.R2.H2.R3.H1

Write `n = p ^ j * q + s` with `s = n % p ^ j`. Then `⌊2n / p^j⌋ = 2q + ⌊2s / p^j⌋`, so the hypothesis
`2q < ⌊2n / p^j⌋` forces `p ^ j ≤ 2 s`. By Kummer, `v_p (centralBinom n)` counts the indices `i ≥ 1`
with `p ^ i ≤ n % p ^ i + n % p ^ i`; `i = j` is one, so `p ∣ centralBinom n`.
-/

-- Step Erdos396.erdos_396.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3.H1 := by
  intro n p j hp hj hlt
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have hc : p ^ j ≤ n % p ^ j + n % p ^ j := by
    by_contra hcon
    push_neg at hcon
    have h2n : 2 * n = (n % p ^ j + n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
      have h := Nat.div_add_mod n (p ^ j)
      have e : p ^ j * (2 * (n / p ^ j)) = 2 * (p ^ j * (n / p ^ j)) := by ring
      rw [e]
      generalize p ^ j * (n / p ^ j) = X at h ⊢
      omega
    have key : 2 * n / p ^ j = 2 * (n / p ^ j) := by
      rw [h2n, Nat.add_mul_div_left _ _ hpj, Nat.div_eq_of_lt hcon, zero_add]
    rw [key] at hlt
    exact lt_irrefl _ hlt
  have hne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hcb : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hp.dvd_iff_one_le_factorization hne, hcb,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
  apply Finset.card_pos.mpr
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, hc⟩⟩
