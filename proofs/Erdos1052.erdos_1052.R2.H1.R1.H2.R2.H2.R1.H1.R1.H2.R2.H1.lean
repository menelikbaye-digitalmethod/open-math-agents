import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2

/-! Bounds on odd prime factors and their shifted products in a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  intro n hn S R hSc q hqR _ hqexp _ hsup
  let T := n.primeFactors.erase 2
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hprod : (∏ p ∈ n.primeFactors, f p) = 2 * n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hpartition : T = R ∪ S := by
    ext p
    simp only [T, R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdis : Disjoint R S := by
    exact Finset.disjoint_left.mpr fun p hr hs =>
      (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp hs).2.2
  have hpow : 2 ^ T.card ∣ 2 * n := by
    rw [← hprod]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset T n.primeFactors f (Finset.erase_subset _ _))
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨hp2, hpprime⟩ := Finset.mem_erase.mp hp
    have hodd := (Nat.prime_of_mem_primeFactors hpprime).odd_of_ne_two hp2
    change 2 ∣ 1 + p ^ n.factorization p
    rw [add_comm, ← even_iff_two_dvd]
    exact hodd.pow.add_one
  have hcard : S.card + R.card ≤ n.factorization 2 + 1 := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn.2.ne')).mp hpow
    rw [hpartition, Finset.card_union_of_disjoint hdis, Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply, Nat.prime_two.factorization_self] at h
    omega
  have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨q, hqR⟩
  have hfour : 4 ≤ n.factorization 2 := by omega
  refine ⟨⟨hcard, hfour⟩, ?_, ?_⟩
  · have htwo : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hSprod : (∏ p ∈ S, f p) = ∏ p ∈ S, (1 + p) := by
      exact Finset.prod_congr rfl fun p hp => by simp [f, (Finset.mem_filter.mp hp).2.2]
    have hbal : ((2 ^ n.factorization 2 + 1) * ∏ p ∈ R, f p) *
        (∏ p ∈ S, (1 + p)) = 2 * n := by
      rw [← hSprod, mul_assoc, ← Finset.prod_union hdis, ← hpartition]
      simpa only [f, add_comm (2 ^ n.factorization 2) 1] using
        (Finset.mul_prod_erase n.primeFactors f htwo).trans hprod
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hprime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have hm := Finset.max'_mem S hSne
    refine ⟨S.max' hSne, hm, Finset.le_max' S, ?_⟩
    have hd : S.max' hSne ∣ 2 * n := dvd_mul_of_dvd_right
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1) 2
    rw [← hbal] at hd
    exact ((hprime _ hm).1.dvd_mul.mp hd).resolve_right (max_not_dvd_shift hSne hprime)
  · let U := S.filter (fun p => q ∣ p + 1)
    have hpart (A : Finset ℕ) (hA : A ⊆ U) :
        (∏ p ∈ A, (p + 1)) ≤ ∏ p ∈ U, (p + 1) :=
      Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p)
        (Finset.prod_dvd_prod_of_subset A U _ hA)
    rcases hsup with ⟨p, hp, hd, hle⟩ | ⟨a, ha, b, hb, hab, hda, hdb, _⟩
    · have hqd : q ∣ p + 1 := (dvd_pow_self q (by omega : n.factorization q ≠ 0)).trans
          ((dvd_mul_left _ 2).trans hd)
      have hpU : p ∈ U := Finset.mem_filter.mpr ⟨hp, hqd⟩
      exact hle.trans (by simpa using hpart {p} (Finset.singleton_subset_iff.mpr hpU))
    · have haU : a ∈ U := Finset.mem_filter.mpr ⟨ha, (dvd_mul_left q 2).trans hda⟩
      have hbU : b ∈ U := Finset.mem_filter.mpr ⟨hb, (dvd_mul_left q 2).trans hdb⟩
      have hsub : ({a, b} : Finset ℕ) ⊆ U :=
        Finset.insert_subset haU (Finset.singleton_subset_iff.mpr hbU)
      have hpair : (a + 1) * (b + 1) ≤ ∏ p ∈ U, (p + 1) := by
        simpa [hab.ne] using hpart {a, b} hsub
      apply le_trans _ hpair
      have hmul := Nat.mul_le_mul (Nat.le_of_dvd (Nat.succ_pos a) hda)
        (Nat.le_of_dvd (Nat.succ_pos b) hdb)
      nlinarith
