import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1

/-! Classify the valuation-one slice using the weighted count of odd prime factors. -/

open OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1 (rem_prime_ge_five)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1.H1 := by
  intro n hn hd ha he hnprod hcard heq
  have hthree : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.ne'⟩⟩
  let S := (n.primeFactors.erase 2).erase 3
  have hErase : S.card + 1 = (n.primeFactors.erase 2).card :=
    Finset.card_erase_add_one hthree
  have hsCard : S.card ≤ 1 := by omega
  change n = 2 ^ padicValNat 2 n * 3 ^ n.factorization 3 *
    ∏ p ∈ S, p ^ n.factorization p at hnprod
  change (1 + ((2 : ℚ) ^ 1)⁻¹) * (1 + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
    (∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 at heq
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.prod_empty, mul_one] at heq
    have hx : (0 : ℚ) < 3 ^ n.factorization 3 := by positivity
    field_simp [hx.ne'] at heq
    have hx3 : (3 : ℚ) ^ n.factorization 3 = 3 := by linarith
    have hx3n : (3 : ℕ) ^ n.factorization 3 = 3 := by exact_mod_cast hx3
    left
    calc
      n = _ := hnprod
      _ = 6 := by rw [hs, Finset.prod_empty, ha, hx3n]; decide
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show S.card = 1 from by
      have := Finset.card_pos.mpr hs
      omega)
    have hpS : p ∈ S := by simp [hp]
    obtain ⟨_, _, _, hpow⟩ := rem_prime_ge_five hpS
    have he2 : 2 ≤ n.factorization 3 := by
      by_contra! hsmall
      have eone : n.factorization 3 = 1 := by omega
      have hm : 3 ∈ (n.primeFactors.erase 2).filter
          (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) := by
        exact Finset.mem_filter.mpr ⟨hthree, by norm_num [eone]⟩
      have := Finset.card_pos.mpr ⟨3, hm⟩
      have : S.card = 1 := by simp [hp]
      omega
    rw [hp, Finset.prod_singleton] at heq
    let x : ℚ := (3 : ℚ) ^ n.factorization 3
    let y : ℚ := (p : ℚ) ^ n.factorization p
    have hx9 : 9 ≤ x := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) he2
      norm_num at h
      exact h
    have hy5 : 5 ≤ y := by
      change (5 : ℚ) ≤ (p : ℚ) ^ n.factorization p
      exact_mod_cast hpow
    have hx : 0 < x := by linarith
    have hy : 0 < y := by linarith
    change (1 + ((2 : ℚ) ^ 1)⁻¹) * (1 + x⁻¹) * (1 + y⁻¹) = 2 at heq
    field_simp [hx.ne', hy.ne'] at heq
    have hmul : (x - 3) * (y - 3) = 12 := by linarith [heq]
    have hxeq : x = 9 := by
      by_contra hne
      have hlt : 6 < x - 3 := by linarith [lt_of_le_of_ne hx9 (fun h => hne h.symm)]
      have hgt := mul_lt_mul_of_pos_right hlt (show 0 < y - 3 by linarith)
      linarith
    have hyeq : y = 5 := by rw [hxeq] at hmul; linarith
    change (3 : ℚ) ^ n.factorization 3 = 9 at hxeq
    change (p : ℚ) ^ n.factorization p = 5 at hyeq
    have hxn : (3 : ℕ) ^ n.factorization 3 = 9 := by exact_mod_cast hxeq
    have hyn : p ^ n.factorization p = 5 := by exact_mod_cast hyeq
    right
    calc
      n = _ := hnprod
      _ = 90 := by rw [hp, Finset.prod_singleton, ha, hxn, hyn]; decide
