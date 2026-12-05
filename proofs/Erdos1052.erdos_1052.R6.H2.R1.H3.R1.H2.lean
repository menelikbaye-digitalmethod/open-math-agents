import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1

/-! Classify the valuation-two slice using the weighted count of odd prime factors. -/

open OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1 (card_erase2_eq_rem_add_one rem_prime_ge_five)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1.H2 := by
  intro n hn hd ha he hnprod hcard heq
  let S := (n.primeFactors.erase 2).erase 3
  let ratio (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  have ratio_nonneg (p : ℕ) : 0 ≤ ratio p := by dsimp [ratio]; positivity
  have ratio_le {p m : ℕ} (hm : 0 < m) (hle : m ≤ p ^ n.factorization p) :
      ratio p ≤ 1 + (m : ℚ)⁻¹ := by
    have hm' : (0 : ℚ) < m := by exact_mod_cast hm
    have hle' : (m : ℚ) ≤ (p : ℚ) ^ n.factorization p := by exact_mod_cast hle
    exact add_le_add_right (inv_anti₀ hm' hle') 1
  have hcount : (n.primeFactors.erase 2).card = S.card + 1 :=
    card_erase2_eq_rem_add_one hn hd
  have hthree : ratio 3 ≤ 4 / 3 := by
    have bound : (3 : ℕ) ^ 1 ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) he
    convert ratio_le (p := 3) (by decide : 0 < 3) bound using 1; norm_num
  have hthree_ge_two (he2 : 2 ≤ n.factorization 3) : ratio 3 ≤ 10 / 9 := by
    have bound : (3 : ℕ) ^ 2 ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) he2
    convert ratio_le (p := 3) (by decide : 0 < 9) bound using 1; norm_num
  change (1 + ((2 : ℚ) ^ 2)⁻¹) * ratio 3 * (∏ p ∈ S, ratio p) = 2 at heq
  rw [show 1 + ((2 : ℚ) ^ 2)⁻¹ = 5 / 4 by norm_num] at heq
  change n = 2 ^ padicValNat 2 n * 3 ^ n.factorization 3 *
    ∏ p ∈ S, p ^ n.factorization p at hnprod
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hzero | hone | htwo
  · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty, mul_one] at heq
    have bound := mul_le_mul_of_nonneg_left hthree (by norm_num : (0 : ℚ) ≤ 5 / 4)
    rw [heq] at bound
    norm_num at bound
  · obtain ⟨p, hS⟩ := Finset.card_eq_one.mp hone
    have hp : p ∈ S := by simp [hS]
    obtain ⟨_, _, _, hp5⟩ := rem_prime_ge_five hp
    have hp_ratio : ratio p ≤ 6 / 5 := by
      convert ratio_le (by decide : 0 < 5) hp5 using 1; norm_num
    rw [hS, Finset.prod_singleton] at heq
    have hthree_one : n.factorization 3 = 1 := by
      by_contra! hne
      have he2 : 2 ≤ n.factorization 3 := by omega
      have bound : (5 / 4 : ℚ) * ratio 3 * ratio p ≤ (5 / 4) * (10 / 9) * (6 / 5) := by
        gcongr
        exact hthree_ge_two he2
      rw [heq] at bound
      norm_num at bound
    let x : ℚ := (p : ℚ) ^ n.factorization p
    have hx : 0 < x := by
      change 0 < (p : ℚ) ^ n.factorization p
      exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ) < 5) hp5)
    change (5 / 4 : ℚ) * (1 + ((3 : ℚ) ^ n.factorization 3)⁻¹) * (1 + x⁻¹) = 2 at heq
    rw [hthree_one] at heq
    field_simp [hx.ne'] at heq
    have hx5 : (p : ℚ) ^ n.factorization p = 5 := by change x = 5; linarith
    have hpn : p ^ n.factorization p = 5 := by exact_mod_cast hx5
    calc
      n = _ := hnprod
      _ = 60 := by rw [hS, Finset.prod_singleton, ha, hthree_one, hpn]; decide
  · have he2 : 2 ≤ n.factorization 3 := by
      by_contra! hsmall
      have he1 : n.factorization 3 = 1 := by omega
      have hthree_mem : 3 ∈ n.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.ne'⟩⟩
      have hm : 3 ∈ (n.primeFactors.erase 2).filter
          (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) :=
        Finset.mem_filter.mpr ⟨hthree_mem, by norm_num [he1]⟩
      have := Finset.card_pos.mpr ⟨3, hm⟩
      omega
    obtain ⟨p, q, hpq, hS⟩ : ∃ p q : ℕ, p < q ∧ S = {p, q} := by
      obtain ⟨p, q, hne, hpq⟩ := Finset.card_eq_two.mp htwo
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨p, q, hlt, hpq⟩
      · exact ⟨q, p, hlt, hpq.trans (Finset.pair_comm p q)⟩
    have hp : p ∈ S := by simp [hS]
    have hq : q ∈ S := by simp [hS]
    obtain ⟨_, hp5, _, hp_pow⟩ := rem_prime_ge_five hp
    obtain ⟨hq_prime, _, hq_exp, _⟩ := rem_prime_ge_five hq
    have hq7 : 7 ≤ q := by
      by_contra! hsmall
      have hq6 : q = 6 := by omega
      exact (by decide : ¬ Nat.Prime 6) (hq6 ▸ hq_prime)
    have hq_pow : 7 ≤ q ^ n.factorization q := hq7.trans (Nat.le_self_pow (by omega) _)
    have hp_ratio : ratio p ≤ 6 / 5 := by
      convert ratio_le (by decide : 0 < 5) hp_pow using 1; norm_num
    have hq_ratio : ratio q ≤ 8 / 7 := by
      convert ratio_le (by decide : 0 < 7) hq_pow using 1; norm_num
    rw [hS, Finset.prod_pair hpq.ne] at heq
    have bound : (5 / 4 : ℚ) * ratio 3 * (ratio p * ratio q) ≤
        (5 / 4) * (10 / 9) * ((6 / 5) * (8 / 7)) := by
      gcongr
      exact hthree_ge_two he2
    rw [heq] at bound
    norm_num at bound
