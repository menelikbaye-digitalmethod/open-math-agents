import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H3
-- Credit: @josephcsoti
-- Uses helper lemmas declared in the merged reductions Erdos1052.erdos_1052.R1 and
-- Erdos1052.erdos_1052.R1.H2.R2 (prod_eq_two_mul, card_primeFactors_le, two_dvd_of_isUnitaryPerfect, ...).

open OMA.R_Erdos1052_erdos_1052_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R2

namespace OMA.E1Aux

lemma split_facts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∧
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) := by
  constructor
  · ext p
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro p hR hS
    exact (Finset.mem_filter.mp hR).2.2 (Finset.mem_filter.mp hS).2.2

end OMA.E1Aux

open OMA.E1Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H3 := by
  intro n hn hnsq S R hsum hge
  have hn0 : n ≠ 0 := hn.2.ne'
  have hunion : n.primeFactors.erase 2 = R ∪ S := (split_facts hn).1
  have hdisj : Disjoint R S := (split_facts hn).2
  constructor
  · rw [hsum, hunion, Finset.sum_union hdisj]
    have hR : R.card ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum (fun p hp => hge p ?_)
      rw [hunion]; exact Finset.mem_union_left _ hp
    have hS : (S.filter (fun p => p % 4 = 3)).card + S.card ≤
        ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hp1 : n.factorization p = 1 := (Finset.mem_filter.mp hp).2.2
      have h1 := hge p (by rw [hunion]; exact Finset.mem_union_right _ hp)
      split_ifs with h3
      · rw [hp1, pow_one] at h1 ⊢
        have h4 : 2 ^ 2 ∣ 1 + p := by
          have : (1 + p) % 4 = 0 := by omega
          exact Nat.dvd_of_mod_eq_zero this
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)).mp h4
        omega
      · omega
    exact Nat.add_le_add hS hR |>.trans (by omega)
  · -- a repeated odd prime exists (argument of exists_odd_repeated_prime, reduction R1.H2.R3)
    set m := n / 2 ^ padicValNat 2 n with hm
    have hdvd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have hmul : n = 2 ^ padicValNat 2 n * m := (Nat.mul_div_cancel' hdvd2).symm
    rw [Nat.squarefree_iff_prime_squarefree, not_forall] at hnsq
    obtain ⟨p, hp_neg⟩ := hnsq
    rw [Classical.not_imp, Classical.not_not] at hp_neg
    obtain ⟨hp, hppm⟩ := hp_neg
    have hp2n : p ^ 2 ∣ n := by
      have hp2m : p ^ 2 ∣ m := by simpa [sq] using hppm
      exact hp2m.trans ⟨2 ^ padicValNat 2 n, by linarith⟩
    have hle : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hp2n
    have hpne2 : p ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ m := dvd_of_mul_left_dvd hppm
      obtain ⟨k, hk⟩ := h2m
      have hpow : 2 ^ (padicValNat 2 n + 1) ∣ n := ⟨k, by
        calc
          n = 2 ^ padicValNat 2 n * m := hmul
          _ = 2 ^ padicValNat 2 n * (2 * k) := by rw [hk]
          _ = 2 ^ (padicValNat 2 n + 1) * k := by rw [pow_succ]; ring⟩
      have hle2 : padicValNat 2 n + 1 ≤ n.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow
      rw [Nat.factorization_def n Nat.prime_two] at hle2
      omega
    have hpR : p ∈ R := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans hp2n, hn0⟩, hpne2, by omega⟩
    exact Finset.card_pos.mpr ⟨p, hpR⟩
