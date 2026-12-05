import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H1

Prove `4 ≤ padicValNat 2 n`, split `prod_eq_two_mul hn` over `{2}`, `S`, `P`, and bound
`S.card + P.card ≤ padicValNat 2 n + 1`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R2H2R2H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private lemma even_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hfac_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply]
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
        have heven : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hbal, hv_rhs] at hv_lhs
  have hcard_eq1 : n.primeFactors.card = 1 := by
    have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
    omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n hn h4a S hS
  dsimp only
  set P := (n.primeFactors.erase 2) \ S
  have ha1 : 1 ≤ padicValNat 2 n := even_of_up hn
  have ha4 : 4 ≤ padicValNat 2 n := Nat.le_of_dvd (by omega) h4a
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hS_sub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr, hp2, hsq⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self p (by decide)).trans hsq, hn0⟩⟩
  have hodd_part : n.primeFactors.erase 2 = S ∪ P := (Finset.union_sdiff_of_subset hS_sub).symm
  have hdisj : Disjoint S P := Finset.disjoint_sdiff
  have hP1 : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hmem, hpnotS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hmem
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpf)
    have hlt : ¬ 2 ≤ n.factorization p := fun h2 =>
      hpnotS ((hS p).mpr ⟨hpr, hp2, (hpr.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hprod_lhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) := by
    rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisj, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun p hp => by rw [hP1 p hp, pow_one]
  have hprod_rhs : 2 * n =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisj]
    have hPpow : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by rw [hP1 p hp, pow_one]
    rw [hPpow, pow_succ]
    ring
  have hbal : (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
    rw [← hprod_lhs, ← hprod_rhs, hsum]
  have h2dvd_each : ∀ p ∈ S ∪ P, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp (hodd_part.symm ▸ hp)
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hpow2_dvd : 2 ^ (S.card + P.card) ∣ ∏ p ∈ S ∪ P, (1 + p ^ n.factorization p) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have h1 : ∏ _p ∈ S ∪ P, (2 : ℕ) ∣ ∏ p ∈ S ∪ P, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    simpa [Finset.prod_const] using h1
  have hpow2_2n : 2 ^ (S.card + P.card) ∣ 2 * n := by
    rw [← hsum]
    exact hpow2_dvd.trans (Finset.prod_dvd_prod_of_subset (S ∪ P) n.primeFactors _
      (hodd_part ▸ Finset.erase_subset 2 _))
  have hcnt : S.card + P.card ≤ padicValNat 2 n + 1 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ (S.card + P.card) ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr hpow2_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, haeq] at hv
    omega
  exact ⟨ha4, hbal, hcnt⟩

end ProofR1H2R1H2R2H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2.H1 :=
  ProofR1H2R1H2R2H2R2H1.h1
