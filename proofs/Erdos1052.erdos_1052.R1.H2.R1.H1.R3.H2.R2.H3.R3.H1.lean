import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R3.H1
-- Credit: @tsik2011-dev

/-!
Unconditional Subbarao-Wall `mod 4` weighted `2`-adic prime-count bound over
`n.primeFactors.erase 2`.
-/

namespace Scratch_Erdos1052_R1_H2_R1_H1_R3_H2_R2_H3_R3_H1

open scoped BigOperators

private lemma two_dvd_one_add_of_odd {x : ℕ} (hx : Odd x) : 2 ∣ 1 + x := by
  obtain ⟨m, rfl⟩ := hx
  exact ⟨m + 1, by ring⟩

private lemma four_dvd_one_add_pow_of_mod4_three {p e : ℕ} (hp : p % 4 = 3) (he : Odd e) :
    2 ^ 2 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ 2) % 4 = 1 := by
    rw [pow_two, Nat.mul_mod, hp]
  have hpow : (p ^ (2 * k + 1)) % 4 = 3 := by
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp]
    norm_num
  have hmod0 : (1 + p ^ (2 * k + 1)) % 4 = 0 := by
    rw [Nat.add_mod, hpow]
  show 4 ∣ 1 + p ^ (2 * k + 1)
  exact Nat.dvd_of_mod_eq_zero hmod0

end Scratch_Erdos1052_R1_H2_R1_H1_R3_H2_R2_H3_R3_H1

open Scratch_Erdos1052_R1_H2_R1_H1_R3_H2_R2_H3_R3_H1 in
open scoped BigOperators in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3.H1 := by
  intro n _ hsum
  set Q := n.primeFactors.erase 2
  set A := Q.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  set B := Q.filter (fun p => ¬ (p % 4 = 3 ∧ Odd (n.factorization p)))
  have hcard_split : A.card + B.card = Q.card :=
    Finset.card_filter_add_card_filter_not (s := Q) (p := fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  have hsum_split :
      (∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2) +
        (∑ p ∈ B, (1 + p ^ n.factorization p).factorization 2) =
      ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_filter_add_sum_filter_not Q (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
      (fun p => (1 + p ^ n.factorization p).factorization 2)
  have hA_bound : A.card * 2 ≤ ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 := by
    have hpt : ∀ p ∈ A, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      obtain ⟨_, hp4, hodd⟩ := Finset.mem_filter.mp hp
      have h4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := four_dvd_one_add_pow_of_mod4_three hp4 hodd
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4
    simpa [smul_eq_mul] using
      (Finset.card_nsmul_le_sum A (fun p => (1 + p ^ n.factorization p).factorization 2) 2 hpt)
  have hB_bound : B.card ≤ ∑ p ∈ B, (1 + p ^ n.factorization p).factorization 2 := by
    have hpt : ∀ p ∈ B, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      have hpQ : p ∈ Q := (Finset.mem_filter.mp hp).1
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpQ
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have h2d : 2 ^ 1 ∣ 1 + p ^ n.factorization p := by
        rw [pow_one]
        exact two_dvd_one_add_of_odd ((hpPrime.odd_of_ne_two hp2).pow)
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2d
    simpa [smul_eq_mul] using
      (Finset.card_nsmul_le_sum B (fun p => (1 + p ^ n.factorization p).factorization 2) 1 hpt)
  omega
