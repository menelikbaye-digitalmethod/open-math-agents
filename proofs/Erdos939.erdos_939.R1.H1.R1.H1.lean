import OMAReductions.R_Erdos939_erdos_939_R1_H1_R1
import Mathlib

/-!
# Erdos939.erdos_939.R1.H1.R1.H1

A positive `4`-full `n = ∏ p ^ e_p` (all `e_p ≥ 4`) is `a ^ 4 * u` with
`a = ∏ p ^ (e_p / 4)` and `u = ∏ p ^ (e_p % 4)`, and `u ∣ a ^ 3` because
`e_p % 4 ≤ 3 ≤ 3 * (e_p / 4)`. Conversely every prime factor of `a ^ 4 * u` with `u ∣ a ^ 3`
divides `a`, so its fourth power divides `a ^ 4`.
-/

theorem OMA.solution : OMA.R_Erdos939_erdos_939_R1_H1_R1.H1 := by
  intro n hn
  constructor
  · intro hfull
    unfold Nat.Full at hfull
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 4),
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 4), ?_, ?_, ?_, ?_⟩
    · exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    · exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    · rw [← Finset.prod_pow]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      rw [← pow_mul]
      apply pow_dvd_pow
      have h4 : 4 ≤ n.factorization p :=
        ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (by omega)).mp
          (hfull p hp)
      omega
    · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      conv_lhs => rw [← Nat.factorization_prod_pow_eq_self (show n ≠ 0 by omega)]
      rw [Finsupp.prod, Nat.support_factorization]
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
  · rintro ⟨a, u, ha, hu, hdu, rfl⟩
    unfold Nat.Full
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpa : p ∣ a := by
      rcases hpp.dvd_mul.mp hd with h | h
      · exact hpp.dvd_of_dvd_pow h
      · exact hpp.dvd_of_dvd_pow (h.trans hdu)
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpa 4) u
