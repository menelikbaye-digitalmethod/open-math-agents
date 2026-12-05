import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H1 := fun n h0 hp => by
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self h0.ne'
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra! hf
    have hn2 : ∀ p ∈ n.primeFactors, p ≠ 2 := fun p hm e => by
      have := (Nat.prime_two.dvd_iff_one_le_factorization h0.ne').mp
        (e ▸ Nat.dvd_of_mem_primeFactors hm)
      omega
    have hd : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hp, ← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p hm => even_iff_two_dvd.mp
        (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two (hn2 p hm)).pow)
    have hc := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
    rw [Nat.factorization_mul two_ne_zero h0.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hc
    have hc1 : n.primeFactors.card ≤ 1 := by omega
    interval_cases hk : n.primeFactors.card
    · rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hk) with rfl | rfl <;>
        simp at h0 hp
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hk
      simp only [hq, Finset.prod_singleton] at hself hp
      have hn1 : n = 1 := by omega
      subst hn1; simp at hq
  have h2 : 2 ∈ n.primeFactors :=
    Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  let Q (p : ℕ) := Even (n.factorization p) ∨ p % 4 = 1
  have heA : (n.primeFactors.erase 2).filter Q =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ Q p) := by ext p; simp; tauto
  have heC : (n.primeFactors.erase 2).filter (fun p => ¬ Q p) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ Q p) := by ext p; simp; tauto
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast hp
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast hself
  have hrat : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    have hq : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := fun p hm => by
      have : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hm).pos
      field_simp; ring
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [Finset.prod_congr rfl hq, Finset.prod_div_distrib, hnum, hden]
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2, ← Finset.prod_filter_mul_prod_filter_not _ Q,
    heA, heC, ← mul_assoc] at hrat
  norm_num only [Nat.cast_ofNat] at hrat
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 3 / 2 := by
    have hi := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 1)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha1)
    norm_num at hi; linarith
  have hnn : (0 : ℚ) ≤
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ Q p), (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ Q p), (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hr' : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      ((∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ Q p), (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ Q p), (1 + ((p : ℚ) ^ n.factorization p)⁻¹))) = 2 := by
    simpa [mul_assoc] using hrat
  exact ⟨ha1, hrat, by nlinarith only [hr', h2le, hnn]⟩
