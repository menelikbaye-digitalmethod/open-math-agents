import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H1 := by
  classical
  intro n hn h4 R U hUR
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp2).pow (n := n.factorization p)
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra hlt
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl | rfl | rfl
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 6); omega
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 60); omega
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 90); omega
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hsum
  have h2a_fac : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hf := congrArg (fun x => x.factorization 2) hsum
  rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply, h2a_fac,
    Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by omega) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hf
  have hunion : n.primeFactors.erase 2 = S ∪ R := by
    ext p; simp [S, R]; tauto
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hcard_le : S.card + R.card ≤ ∑ p ∈ n.primeFactors.erase 2,
      (1 + p ^ n.factorization p).factorization 2 := by
    rw [hunion, ← Finset.card_union_of_disjoint hdisj]
    calc (S ∪ R).card = ∑ _p ∈ S ∪ R, 1 := by simp
      _ ≤ ∑ p ∈ S ∪ R, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun p hp => hge1 p (hunion ▸ hp)
  have hRU : (R \ U).card + U.card = R.card := Finset.card_sdiff_add_card_eq_card hUR
  have hS4 : 4 ≤ S.card := h4
  refine ⟨by omega, by omega, fun q hq => ?_⟩
  have hqR : q ∈ R := (Finset.mem_sdiff.mp hq).1
  obtain ⟨hqmem, hq2, hq1⟩ := Finset.mem_filter.mp hqR
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hq_ge2 : 2 ≤ q := hqp.two_le
  have hq_pos_fac : 0 < n.factorization q :=
    hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqmem)
  exact ⟨hqp, by omega, by omega⟩
