import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4

/-! A shorter proof that the specified unitary perfect numbers have at least eleven
odd prime factors. Among components congruent to one modulo six, only the bases
7 and 13 need corrections to the uniform factor bound 20/19. -/

namespace UnitaryEleven

lemma component_weight_bound {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2)
    (hQ : 7 ≤ p ^ n.factorization p)
    (hmod : p ^ n.factorization p % 6 = 1) :
    1 + ((p : ℚ) ^ n.factorization p)⁻¹ ≤
      (20 / 19 : ℚ) * (if p = 7 then 38 / 35 else 1) *
        (if p = 13 then 133 / 130 else 1) := by
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hd : p ∣ p ^ n.factorization p := dvd_pow_self p (by intro h; simp [h] at hQ)
  have hpQ : p ≤ p ^ n.factorization p := Nat.le_of_dvd (by omega) hd
  have ratio {k : ℕ} (hk : 0 < k) (hle : k ≤ p ^ n.factorization p) :
      1 + ((p : ℚ) ^ n.factorization p)⁻¹ ≤ 1 + (k : ℚ)⁻¹ := by
    gcongr; exact_mod_cast (by assumption)
  by_cases h7 : p = 7
  · have h := ratio (by decide : 0 < 7) hQ
    norm_num [h7] at h ⊢
    exact h
  by_cases h13 : p = 13
  · have h := ratio (by decide : 0 < 13) (by simpa [h13] using hpQ)
    norm_num [h13] at h ⊢
    exact h
  have h19 : 19 ≤ p ^ n.factorization p := by
    by_contra! h
    have hs : p ^ n.factorization p = 7 ∨ p ^ n.factorization p = 13 := by omega
    rcases hs with hs | hs
    · exact h7 ((Nat.prime_dvd_prime_iff_eq hpp (by decide : Nat.Prime 7)).mp (hs ▸ hd))
    · exact h13 ((Nat.prime_dvd_prime_iff_eq hpp (by decide : Nat.Prime 13)).mp (hs ▸ hd))
  have h := ratio (by decide : 0 < 19) h19
  norm_num [h7, h13] at h ⊢
  exact h

end UnitaryEleven

open Finset OMA.R_Erdos1052_erdos_1052_R6_H3_R4

namespace OMA.Short1052

theorem main : OMA.R_Erdos1052_erdos_1052_R6_H3_R4.H1 := by
  intro n hn ha hx
  by_contra! hc
  let S := n.primeFactors.erase 2
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff,
      Nat.factorization_def n Nat.prime_two]
    omega
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast upc_formula hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hr : (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    have he : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp; ring
    have ht : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
      rw [prod_congr rfl he, prod_div_distrib, hnum, hden]
      have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
      field_simp
    rw [← mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two] at ht
    exact ht
  have hb := prod_le_prod (s := S)
    (f := fun p : ℕ => 1 + ((p : ℚ) ^ n.factorization p)⁻¹)
    (fun _ _ => by positivity)
    (fun p hp => UnitaryEleven.component_weight_bound hp (hx p hp).1 (hx p hp).2)
  have ht : (20/19 : ℚ) ^ S.card ≤ (20/19 : ℚ) ^ 10 :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [S]; omega)
  have hl : (∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 15/8 := by
    simp only [prod_mul_distrib, prod_const, prod_ite_eq'] at hb
    split_ifs at hb <;> norm_num at hb ht ⊢ <;> linarith
  have hi : ((2 : ℚ)^padicValNat 2 n)⁻¹ ≤ 1/16 := by
    have hp : (16 : ℚ) ≤ 2^padicValNat 2 n :=
      (by norm_num : (16 : ℚ) = 2^4) ▸ pow_le_pow_right₀ (by norm_num) (by omega : 4 ≤ padicValNat 2 n)
    simpa only [one_div] using inv_anti₀ (by norm_num) hp
  have hz : 0 ≤ ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    prod_nonneg fun _ _ => by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hz]

end OMA.Short1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4.H1 :=
  OMA.Short1052.main
