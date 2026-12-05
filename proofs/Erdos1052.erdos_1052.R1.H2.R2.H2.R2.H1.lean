import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H1
-- Credit: @josephcsoti
-- Uses helper lemmas declared in the merged reductions Erdos1052.erdos_1052.R1 and
-- Erdos1052.erdos_1052.R1.H2.R2 (prod_eq_two_mul, card_primeFactors_le, two_dvd_of_isUnitaryPerfect, ...).

open OMA.R_Erdos1052_erdos_1052_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R2

namespace OMA.E1Aux

lemma two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have ha : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have h2dvd : 2 ∣ n :=
    (dvd_pow_self 2 (by omega)).trans (pow_padicValNat_dvd (p := 2) (n := n))
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩

end OMA.E1Aux

open OMA.E1Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H1 := by
  intro n hn
  have ha : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem := two_mem hn
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hbal := prod_eq_two_mul hn
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = (2 * n).factorization 2 := by rw [hbal]
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ _ h2mem, hf2] at hfac
  have hodd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' ha
    rw [hb, pow_succ]; omega
  rw [Nat.factorization_eq_zero_of_not_dvd hodd] at hfac
  refine ⟨by omega, fun p hp => ?_⟩
  obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hpo : Odd p := hpp.odd_of_ne_two hp2
  have hev : 2 ∣ 1 + p ^ n.factorization p := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) hev
