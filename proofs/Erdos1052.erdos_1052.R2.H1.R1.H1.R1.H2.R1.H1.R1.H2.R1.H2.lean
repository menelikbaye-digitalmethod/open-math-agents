import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Proof of the 2-adic prime-factor accounting inequality for unitary perfect numbers. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
  dsimp only
  repeat intro _
  refine ⟨0, fun n hn hobs => ?_⟩
  exfalso
  have ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne', hsum]
  let E := n.primeFactors.erase 2
  let F := n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
  let w : ℕ → ℕ := fun p => if p % 4 = 3 ∧ Odd (n.factorization p) then 2 else 1
  have hsum_w : ∑ p ∈ E, w p = E.card + F.card := by
    have h1 : ∀ p ∈ E, w p = 1 + if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0 := by
      intro p _; dsimp only [w]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    congr 1
    apply congrArg Finset.card
    ext p
    simp [E, F, Finset.mem_erase, Finset.mem_filter]
    tauto
  have hdvd_each : ∀ p ∈ E, 2 ^ w p ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    dsimp only [w]
    split_ifs with h34
    · rcases h34 with ⟨hp4, ⟨k, hk⟩⟩
      rw [hk, pow_add, pow_mul, pow_one, Nat.dvd_iff_mod_eq_zero]
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h22]
      have hp2mod : (p ^ 2) % 4 = 1 := by rw [Nat.pow_mod, hp4]
      have hpowmod : ((p ^ 2) ^ k) % 4 = 1 := by rw [Nat.pow_mod, hp2mod]; norm_num
      have hmulmod : ((p ^ 2) ^ k * p) % 4 = 3 := by rw [Nat.mul_mod, hpowmod, hp4]
      omega
    · rw [pow_one, Nat.dvd_iff_mod_eq_zero]
      have hpowmod : (p ^ n.factorization p) % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; norm_num
      omega
  have hpow_dvd_E : 2 ^ (∑ p ∈ E, w p) ∣ ∏ p ∈ E, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ hdvd_each
  have hE_dvd_prod : ∏ p ∈ E, (1 + p ^ n.factorization p) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset E n.primeFactors (fun p => 1 + p ^ n.factorization p) (Finset.erase_subset 2 _)
  have hpow_dvd_2n : 2 ^ (∑ p ∈ E, w p) ∣ 2 * n := hpow_dvd_E.trans (hE_dvd_prod.trans (hprod ▸ dvd_refl _))
  have hle_val : ∑ p ∈ E, w p ≤ (2 * n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd_2n
  have hval_2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, add_comm]
  rw [hsum_w, hval_2n] at hle_val
  dsimp only [E, F] at hle_val
  omega
