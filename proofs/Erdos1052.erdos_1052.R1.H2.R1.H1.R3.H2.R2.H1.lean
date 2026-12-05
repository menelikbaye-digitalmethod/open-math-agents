import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2
import Mathlib

/-!
For a unitary perfect n, ∏ (1 + p^e_p) = 2n (via `sum_udiv_eq_prod` of reduction R1.H2.R1); n is even, and
comparing 2-adic valuations gives v₂(n) + 1 = Σ_{p odd} v₂(1 + p^e_p), each term ≥ 1.
-/

-- Adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R2.H1 (PR #52702 by mijuny),
-- without the hypothesis 4 ∣ v₂(n): `even_of_isUnitaryPerfect` supplies v₂(n) ≥ 1.

namespace E1052W48200H1

lemma even_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect hn
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hfac_eq : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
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
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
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
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

end E1052W48200H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := E1052W48200H1.even_of_isUnitaryPerfect hn
  have hfac_eq : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp2).pow (n := n.factorization p)
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  refine ⟨ha1, ?_, hge1⟩
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect hn
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod hpos.ne']
    exact hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hbal
  have h2a_fac : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hf := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply, h2a_fac,
    Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by omega) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hf
  omega
