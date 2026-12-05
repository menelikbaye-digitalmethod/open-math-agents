import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4

/-! An odd quotient after doubling forces a carry. Below `p ^ 2` only the first carry can occur,
and the descending-factorial residue bound rules it out. -/

-- First proof: @intellicoins1 (#61242).
open Finset OMA.R_Erdos396_erdos_396_R2_H2_R4 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4.H1 := by
  constructor
  · intro n p j m hp hj hlo hhi
    have hq : (2 * n) / p ^ j = 2 * m + 1 := Nat.div_eq_of_lt_le hlo hhi
    have hc : p ^ j ≤ n % p ^ j + n % p ^ j := by
      rw [two_mul n, Nat.add_div (pow_pos hp.pos j)] at hq
      split_ifs at hq <;> omega
    apply Nat.dvd_of_factorization_pos
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
    exact (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, hc⟩⟩).ne'
  · intro k n p hp hkp hkn hd hsmall hcb
    have hm := (prime_dvd_descFactorial_iff_mod_le hp (by omega) hkn).mp hd
    have hv := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hcb
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.log_lt_of_lt_pow' two_ne_zero (by omega : n + n < p ^ 2)),
      Nat.Ico_succ_singleton, filter_singleton, pow_one] at hv
    simp [show ¬ p ≤ n % p + n % p by omega] at hv
