import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2
import Mathlib

/-!
We evaluate the exponent of two in the unitary divisor sum, then partition
its odd primes by multiplicity. This split is adapted from the sibling
proof Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1. Here the odd
part is unrestricted: no nonemptiness of the repeated-prime set is needed.
The evenness input is the merged ancestor's Subbarao–Warren lemma.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2.H1 := by
  intro n hn
  dsimp only
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hn0 : n ≠ 0 := hn.2.ne'
  have hv := Nat.factorization_def n Nat.prime_two
  have hpos := OMA.R_Erdos1052_erdos_1052_R1_H2_R3.one_le_padicValNat_two hn
  have ht : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat hpos, hn0⟩
  have hsplit : n.primeFactors.erase 2 = P ∪ Q := by
    ext i
    simp only [P, Q, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
    tauto
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun i hP hQ =>
    (Finset.mem_filter.mp hQ).2.2 (Finset.mem_filter.mp hP).2.2
  have hbal := congrArg (fun x : ℕ => x.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ ht] at hbal
  have hz : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hpow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro h
    have := (Nat.dvd_add_left hpow).mp h
    omega
  have hP : ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ P, (p + 1).factorization 2 := Finset.sum_congr rfl fun p hp => by
    rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
  rw [hz, zero_add, hsplit, Finset.sum_union hd, hP] at hbal
  refine ⟨by omega, ?_, ?_⟩
  · intro q hq
    obtain ⟨hm, _, hne⟩ := Finset.mem_filter.mp hq
    have hex : n.factorization q ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    omega
  · intro q hq
    obtain ⟨hm, hq2, _⟩ := Finset.mem_filter.mp hq
    have ho := ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hq2).pow (n := n.factorization q)
    obtain ⟨k, hk⟩ := ho
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
