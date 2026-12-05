import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2

/-! For a 3-free candidate with 2-adic valuation at least four, separate the repeated
odd prime factors from those of exponent one. A bound on the number of prime factors
for candidates passing the resulting product test gives finiteness by Subbarao–Warren. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1

-- Compare each factor with p² / ((p-1)(p+1)) and telescope from 5.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, 5 ≤ p ∧ 2 ≤ e p) →
    (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p)) ≤ 5 / 4

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∈ n.primeFactors →
    ¬ 3 ∣ n → 4 ≤ padicValNat 2 n →
    (3 / 2 : ℚ) < (∏ p ∈ n.primeFactors.filter
      (fun p => p % 3 = 1 ∧ n.factorization p = 1), (1 + 1 / (p : ℚ))) →
    n.primeFactors.card ≤ K

private lemma ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 := by
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  rw [← mul_div_cancel_right₀ (2 : ℚ) hnq, ← hnum, ← hden, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpq : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  field_simp
  exact add_comm _ _

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2.H2 := by
  classical
  intro hs ⟨K, hK⟩
  have hfin := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨max 3 A, ?_⟩
  intro n hn a h5 hmin _ _ _ h3 hfac _ _ _
  by_cases ha : 4 ≤ a
  · have he2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    have hm2 : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, he2]
      omega
    let S := n.primeFactors.erase 2
    let f := fun p : ℕ => (1 + 1 / (p : ℚ) ^ n.factorization p)
    let L := S.filter (fun p => n.factorization p = 1)
    let R := S.filter (fun p => ¬ n.factorization p = 1)
    have hR : (∏ p ∈ R, f p) ≤ 5 / 4 := by
      apply hs R (fun p => n.factorization p)
      intro p hp
      obtain ⟨hpS, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpS
      have hpos := (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors hpn)
      exact ⟨hmin p hpn hp2, by omega⟩
    have hsplit : (∏ p ∈ L, f p) * (∏ p ∈ R, f p) = ∏ p ∈ S, f p :=
      Finset.prod_filter_mul_prod_filter_not _ _ _
    have hprod : f 2 * ((∏ p ∈ L, f p) * (∏ p ∈ R, f p)) = 2 := by
      rw [hsplit, Finset.mul_prod_erase _ _ hm2]
      exact ratio_product hn
    have htwo : f 2 ≤ 17 / 16 := by
      have hpow : (16 : ℚ) ≤ 2 ^ a := by
        calc (16 : ℚ) = 2 ^ 4 := by norm_num
             _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
      dsimp [f]
      rw [he2]
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16) hpow
      linarith
    have hmass : (3 / 2 : ℚ) < ∏ p ∈ L, f p := by
      by_contra! hsmall
      have hr0 : 0 ≤ ∏ p ∈ R, f p := by dsimp [f]; positivity
      have hl0 : 0 ≤ ∏ p ∈ L, f p := by dsimp [f]; positivity
      have hh := mul_le_mul htwo (mul_le_mul hsmall hR hr0 (by norm_num))
        (mul_nonneg hl0 hr0) (by norm_num)
      linarith
    have hL : L = n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1) := by
      ext p
      simp only [L, S, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hp⟩, he⟩
        have hpn := Nat.dvd_of_mem_primeFactors hp
        have hnd : ¬ 3 ∣ p := fun h => h3 (h.trans hpn)
        have hh := hfac p hp
        rw [he, pow_one] at hh
        exact ⟨hp, by omega, he⟩
      · rintro ⟨hp, hm, he⟩
        exact ⟨⟨by omega, hp⟩, he⟩
    have hcard : n.primeFactors.card ≤ K := by
      apply hK n hn h5 h3 ha
      rw [← hL]
      convert hmass using 1
      apply Finset.prod_congr rfl
      intro p hp
      simp [f, (Finset.mem_filter.mp (show p ∈ L from hp)).2]
    apply le_trans _ (le_max_right 3 A)
    apply hA
    exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card)
      (Set.mem_Iic.mpr hcard) ⟨hn, rfl⟩, rfl⟩
  · exact le_trans (by omega : a ≤ 3) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1
