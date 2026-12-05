import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2
-- Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2.H2: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2.H2

`2 ^ a + 1` is a factor of `∏_{p ∣ n} (1 + p ^ e_p) = 2 n` (reduction Erdos1052.erdos_1052.R2), and it is odd, so each prime divisor is an odd prime factor of `n`; `a ≥ 3` gives `2 ^ a + 1 ≥ 9`; if `p ^ 2 ∣ 2 ^ a + 1` then `p ^ 2 ∣ 2 n` with `p` odd, so `p ^ 2 ∣ n`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2
-- Credit: @SulkBash

namespace Erdos1052R2Lin

open Finset

/-- `∏ (1 + p ^ e_p) = 2 n` for unitary perfect `n` (`sum_udiv_eq_prod`, `sum_udiv_of_isUnitaryPerfect`
of reduction Erdos1052.erdos_1052.R2). -/
lemma prod2n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h).2

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ n.factorization 2) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha, hn0⟩

lemma odd_two_pow_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 1 + 2 ^ a := by
  have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  generalize 2 ^ a = w at h2d ⊢
  omega

/-- An odd prime dividing a divisor of `2 n` divides `n` and is an odd prime factor. -/
lemma mem_erase_of_dvd {n q m : ℕ} (hn0 : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2) (hqm : q ∣ m)
    (hm : m ∣ 2 * n) : q ∈ n.primeFactors.erase 2 := by
  have hq2n := hqm.trans hm
  have hqn : q ∣ n := by
    rcases (Nat.Prime.dvd_mul hq).mp hq2n with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
    · exact h
  exact mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩

lemma fermat_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    1 + 2 ^ n.factorization 2 ∣ 2 * n := by
  rw [← prod2n hn]
  exact dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (two_mem hn.2.ne' ha)

end Erdos1052R2Lin

open Finset Erdos1052R2Lin in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2.H2 := by
  intro n hn ha
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ n.factorization 2 := by omega
  have hF : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [add_comm]
    exact fermat_dvd hn ha1
  have hodd : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [add_comm]
    exact odd_two_pow_add_one ha1
  refine ⟨fun q hq => ?_, ?_, fun p hp hne => ?_⟩
  · obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd hqd
    exact mem_erase_of_dvd hn0 hqp hq2 hqd hF
  · have : 2 ^ 3 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha
    omega
  · obtain ⟨hpp, hpd, hF0⟩ := Nat.mem_primeFactors.mp hp
    have h1 := hpp.factorization_pos_of_dvd hF0 hpd
    have h2le : 2 ≤ (2 ^ n.factorization 2 + 1).factorization p := by omega
    have hp2d : p ^ 2 ∣ 2 ^ n.factorization 2 + 1 := (hpp.pow_dvd_iff_le_factorization hF0).mpr h2le
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hodd hpd
    have hcop : Nat.Coprime (p ^ 2) 2 :=
      Nat.Coprime.pow_left 2 ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2)
    exact hcop.dvd_of_dvd_mul_left (hp2d.trans hF)
