import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H2

Take `.factorization 2` of `∏ (1 + p ^ e_p) = 2 * n` and evaluate `v_2(1 + p ^ e_p) = 1` on `A`.

Credit: @DPS0340
-/

namespace ProofR3H2R3H3R1H2

private lemma v2_eq_one_of_even_or_mod4 {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : Even e ∨ p % 4 = 1) : (1 + p ^ e).factorization 2 = 1 := by
  have hp_odd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hmod4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h1
    · have h2 : (p * p) % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h1 | h1 <;> (rw [Nat.mul_mod, h1]; try norm_num)
      rw [← two_mul, pow_mul, pow_two, Nat.pow_mod, h2, one_pow]; try norm_num
    · rw [Nat.pow_mod, h1, one_pow]; try norm_num
  have h2dvd : 2 ∣ 1 + p ^ e := by omega
  have hnot4 : ¬ (2 ^ 2 ∣ 1 + p ^ e) := by omega
  have hlo : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hhi : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun hle =>
    hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
  omega

theorem h2 : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H2 := by
  intro n hpos hprod ha1
  set A := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
  set C := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hpart : n.primeFactors.erase 2 = A ∪ C := by
    ext p
    simp only [A, C, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun p hpA hpC =>
    (Finset.mem_filter.mp hpC).2.2 (Finset.mem_filter.mp hpA).2.2
  have hv := congrArg (fun m : ℕ => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2mem] at hv
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [hodd2, zero_add, hpart, Finset.sum_union hdisj] at hv
  have hA_sum : ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 = A.card := by
    calc ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2
        = ∑ _p ∈ A, 1 := Finset.sum_congr rfl fun p hp => by
            obtain ⟨hpf, hp2, hcls⟩ := Finset.mem_filter.mp hp
            exact v2_eq_one_of_even_or_mod4 (Nat.prime_of_mem_primeFactors hpf) hp2 hcls
      _ = A.card := by simp
  rw [hA_sum] at hv
  omega

end ProofR3H2R3H3R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H2 :=
  ProofR3H2R3H3R1H2.h2
