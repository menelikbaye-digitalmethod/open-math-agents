import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1

/-!
For large two-adic exponent, exactly four simple odd primes force the specific
set 3, 5, 7, 13. The repeated odd components are unrestricted.
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H2.R3 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H2
-- Credit: @TinyTigerPan

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R2

-- The charge-and-tail estimate adapts the proof of few_simple_odd_product
-- by @ubuwaits in the ancestor R2. A missing simple factor among 3, 5, 7
-- forces a strict deficit in the full product as soon as 128 divides n.
theorem four_simple_product_bound {T : Finset ℕ} {e : ℕ → ℕ} {r : ℕ}
    (hprime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
    (hr : r = 3 ∨ r = 5 ∨ r = 7) (hne : e r ≠ 1)
    (hfew : (T.filter (fun p => e p = 1)).card ≤ 4) :
    (∏ p ∈ T, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ 61440 / 31031 := by
  let A : Finset ℕ := {3, 5, 7, 11, 13}
  let w := fun p : ℕ => if p ∈ A then
    if p = r then 1 + ((p : ℚ)^2)⁻¹ else (16 / 17 : ℚ) * (1 + (p : ℚ)⁻¹)
    else 1 + ((p : ℚ)^2)⁻¹
  let m := fun p : ℕ => if e p = 1 then (17 / 16 : ℚ) else 1
  have hA : ∀ p ∈ A, 1 ≤ w p ∧ 1 + ((p : ℚ)^2)⁻¹ ≤ w p := by
    intro p hp
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hr with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [w, A]
  have h17 : ∀ p ∈ T, p ∉ A → 17 ≤ p := by
    intro p hp hpa
    have hpr := hprime p hp
    by_contra! hsmall
    interval_cases p <;> norm_num [A] at *
  have hpoint : ∀ p ∈ T, 1 + ((p : ℚ) ^ e p)⁻¹ ≤ m p * w p := by
    intro p hp
    have hpr := hprime p hp
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hpr.1.two_le
    have hp0 : (0 : ℚ) < p := by linarith
    by_cases h1 : e p = 1
    · by_cases ha : p ∈ A
      · have hnr : p ≠ r := fun eq => hne (eq ▸ h1)
        simp [h1, m, w, ha, hnr]
        ring_nf
        exact le_rfl
      · have hp17 : (17 : ℚ) ≤ p := by exact_mod_cast h17 p hp ha
        have hv : (p : ℚ)⁻¹ ≤ (16 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        have hsq : 0 ≤ ((p : ℚ)^2)⁻¹ := by positivity
        simp [h1, m, w, ha]
        linarith
    · have he2 : 2 ≤ e p := by omega
      have hs := inv_anti₀ (sq_pos_of_pos hp0) (pow_le_pow_right₀ (show (1 : ℚ) ≤ p by linarith) he2)
      simp only [m, if_neg h1, one_mul]
      by_cases ha : p ∈ A
      · exact (add_le_add_right hs 1).trans (hA p ha).2
      · simpa [w, ha] using (add_le_add_right hs 1)
  have hpos : ∀ p, 0 ≤ w p := by
    intro p
    dsimp [w]
    split_ifs <;> positivity
  have hlo : (∏ p ∈ T ∩ A, w p) ≤ ∏ p ∈ A, w p :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun p _ => hpos p)
      (fun p hp _ => (hA p hp).1)
  have htail := odd_square_tail (T \ A) 17 (by decide) (fun p hp => by
    obtain ⟨hT, hNA⟩ := Finset.mem_sdiff.mp hp
    exact ⟨h17 p hT hNA, (hprime p hT).1.odd_of_ne_two (hprime p hT).2.1⟩)
  have hhi : (∏ p ∈ T \ A, w p) ≤ (32 / 31 : ℚ) := by
    rw [Finset.prod_congr rfl (fun p hp => if_neg (Finset.mem_sdiff.mp hp).2 : ∀ p ∈ T \ A,
      w p = 1 + ((p : ℚ)^2)⁻¹)]
    norm_num at htail ⊢
    exact htail
  have hm : (∏ p ∈ T, m p) ≤ (17 / 16 : ℚ)^4 := by
    change (∏ p ∈ T, if e p = 1 then (17 / 16 : ℚ) else 1) ≤ _
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    exact pow_le_pow_right₀ (by norm_num) hfew
  calc (∏ p ∈ T, (1 + ((p : ℚ) ^ e p)⁻¹))
      ≤ ∏ p ∈ T, m p * w p := Finset.prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ T, m p) * ((∏ p ∈ T ∩ A, w p) * ∏ p ∈ T \ A, w p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_inter_mul_prod_sdiff]
    _ ≤ (17 / 16 : ℚ)^4 * ((∏ p ∈ A, w p) * (32 / 31)) := by
      have hleft : 0 ≤ ∏ p ∈ T ∩ A, w p := Finset.prod_nonneg fun p _ => hpos p
      have hright : 0 ≤ ∏ p ∈ T \ A, w p := Finset.prod_nonneg fun p _ => hpos p
      have hall : 0 ≤ ∏ p ∈ A, w p := Finset.prod_nonneg fun p _ => hpos p
      exact mul_le_mul hm (mul_le_mul hlo hhi hright hall) (mul_nonneg hleft hright) (by norm_num)
    _ ≤ 61440 / 31031 := by rcases hr with rfl | rfl | rfl <;> norm_num [A, w]

set_option maxHeartbeats 1000000 in
theorem four_simple_product_without_middle_prime {T : Finset ℕ} {e : ℕ → ℕ}
    (hprime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
    (hmiddle : e 11 ≠ 1 ∧ e 13 ≠ 1 ∧ e 17 ≠ 1)
    (hfew : (T.filter (fun p => e p = 1)).card ≤ 4) :
    (∏ p ∈ T, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ 110595352562892800000 / 55327667269570254559 := by
  let A : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}
  let S : Finset ℕ := {3, 5, 7}
  let w := fun p : ℕ => if p ∈ S then (19 / 20 : ℚ) * (1 + (p : ℚ)⁻¹)
    else 1 + ((p : ℚ)^2)⁻¹
  let m := fun p : ℕ => if e p = 1 then (20 / 19 : ℚ) else 1
  have hsub : S ⊆ A := by decide +revert
  have hA : ∀ p ∈ A, 1 ≤ w p ∧ 1 + ((p : ℚ)^2)⁻¹ ≤ w p := by
    intro p _
    by_cases hp : p ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [w, S]
    · simp [w, hp]
  have h41 : ∀ p ∈ T, p ∉ A → 41 ≤ p := by
    have small : ∀ x : Fin 41, x.val.Prime → x.val ≠ 2 → x.val ∈ A := by
      dsimp only [A]
      decide
    intro p hp hpa
    by_contra! hlt
    exact hpa (small ⟨p, hlt⟩ (hprime p hp).1 (hprime p hp).2.1)
  have h19 : ∀ p ∈ T, p ∉ S → e p = 1 → 19 ≤ p := by
    have small : ∀ x : Fin 19, x.val.Prime → x.val ≠ 2 →
        x.val ∈ S ∨ x.val = 11 ∨ x.val = 13 ∨ x.val = 17 := by
      dsimp only [S]
      decide
    intro p hp hps he
    by_contra! hlt
    have hcases : p ∈ S ∨ p = 11 ∨ p = 13 ∨ p = 17 :=
      small ⟨p, hlt⟩ (hprime p hp).1 (hprime p hp).2.1
    rcases hcases.resolve_left hps with rfl | rfl | rfl
    · exact hmiddle.1 he
    · exact hmiddle.2.1 he
    · exact hmiddle.2.2 he
  have hpoint : ∀ p ∈ T, 1 + ((p : ℚ) ^ e p)⁻¹ ≤ m p * w p := by
    intro p hp
    have hpr := hprime p hp
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hpr.1.two_le
    have hp0 : (0 : ℚ) < p := by linarith
    by_cases h1 : e p = 1
    · by_cases hs : p ∈ S
      · simp [h1, m, w, hs]
        ring_nf
        exact le_rfl
      · have hp19 : (19 : ℚ) ≤ p := by exact_mod_cast h19 p hp hs h1
        have hv : (p : ℚ)⁻¹ ≤ (19 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hp19
        have hsq : 0 ≤ ((p : ℚ)^2)⁻¹ := by positivity
        simp [h1, m, w, hs]
        linarith
    · have he2 : 2 ≤ e p := by omega
      have hs := inv_anti₀ (sq_pos_of_pos hp0) (pow_le_pow_right₀ (show (1 : ℚ) ≤ p by linarith) he2)
      simp only [m, if_neg h1, one_mul]
      by_cases ha : p ∈ A
      · exact (add_le_add_right hs 1).trans (hA p ha).2
      · have hps : p ∉ S := fun hpS => ha (hsub hpS)
        simpa only [w, if_neg hps] using (add_le_add_right hs 1)
  have hpos : ∀ p, 0 ≤ w p := by
    intro p
    dsimp [w]
    split_ifs <;> positivity
  have hlo : (∏ p ∈ T ∩ A, w p) ≤ ∏ p ∈ A, w p :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun p _ => hpos p)
      (fun p hp _ => (hA p hp).1)
  have htail := odd_square_tail (T \ A) 41 (by decide) (fun p hp => by
    obtain ⟨hT, hNA⟩ := Finset.mem_sdiff.mp hp
    exact ⟨h41 p hT hNA, (hprime p hT).1.odd_of_ne_two (hprime p hT).2.1⟩)
  have hhi : (∏ p ∈ T \ A, w p) ≤ (80 / 79 : ℚ) := by
    rw [Finset.prod_congr rfl (fun p hp => if_neg (fun h => (Finset.mem_sdiff.mp hp).2 (hsub h)) : ∀ p ∈ T \ A,
      w p = 1 + ((p : ℚ)^2)⁻¹)]
    norm_num at htail ⊢
    exact htail
  have hm : (∏ p ∈ T, m p) ≤ (20 / 19 : ℚ)^4 := by
    change (∏ p ∈ T, if e p = 1 then (20 / 19 : ℚ) else 1) ≤ _
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    exact pow_le_pow_right₀ (by norm_num) hfew
  calc (∏ p ∈ T, (1 + ((p : ℚ) ^ e p)⁻¹))
      ≤ ∏ p ∈ T, m p * w p := Finset.prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ T, m p) * ((∏ p ∈ T ∩ A, w p) * ∏ p ∈ T \ A, w p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_inter_mul_prod_sdiff]
    _ ≤ (20 / 19 : ℚ)^4 * ((∏ p ∈ A, w p) * (80 / 79)) := by
      have hleft : 0 ≤ ∏ p ∈ T ∩ A, w p := Finset.prod_nonneg fun p _ => hpos p
      have hright : 0 ≤ ∏ p ∈ T \ A, w p := Finset.prod_nonneg fun p _ => hpos p
      have hall : 0 ≤ ∏ p ∈ A, w p := Finset.prod_nonneg fun p _ => hpos p
      exact mul_le_mul hm (mul_le_mul hlo hhi hright hall) (mul_nonneg hleft hright) (by norm_num)
    _ ≤ 110595352562892800000 / 55327667269570254559 := by norm_num [A, w, S]

theorem balance_contradiction {n k : ℕ} {u : ℚ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 0 < k) (ha : k ≤ n.factorization 2)
    (hodd : (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) ≤ u)
    (hsmall : (1 + ((2 : ℚ)^k)⁻¹) * u < 2) : False := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast hsum
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hnpos.ne'
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) h2] at hratio
  have hinv := inv_anti₀ (by positivity : (0 : ℚ) < 2^k)
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℚ)) ha)
  have heven := add_le_add_right hinv (1 : ℚ)
  have hpos : 0 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hbound := mul_le_mul heven hodd hpos (by positivity : (0:ℚ) ≤ 1 + ((2:ℚ)^k)⁻¹)
  change (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 at hratio
  rw [hratio] at hbound
  exact (not_lt_of_ge hbound) hsmall

theorem small_prime_occurs_once {n r : ℕ} (hr : r = 3 ∨ r = 5 ∨ r = 7) (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 7 ≤ n.factorization 2)
    (hfew : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 4) :
    n.factorization r = 1 := by
  by_contra hne
  let T := n.primeFactors.erase 2
  have hprim : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hm
    exact ⟨hprime, hne, hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)⟩
  have hcard : (T.filter (fun p => n.factorization p = 1)).card ≤ 4 := by
    refine (Finset.card_le_card ?_).trans hfew
    intro p hp
    obtain ⟨hpT, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hne2, hm⟩ := Finset.mem_erase.mp hpT
    exact Finset.mem_filter.mpr ⟨hm, hne2, he⟩
  have hodd := four_simple_product_bound hprim hr hne hcard
  exact balance_contradiction hn (by decide) ha hodd (by norm_num)

theorem some_middle_prime_occurs_once {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 11 ≤ n.factorization 2)
    (hfew : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 4) :
    n.factorization 11 = 1 ∨ n.factorization 13 = 1 ∨ n.factorization 17 = 1 := by
  by_contra! hne
  let T := n.primeFactors.erase 2
  have hprim : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hm
    exact ⟨hprime, hne, hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)⟩
  have hcard : (T.filter (fun p => n.factorization p = 1)).card ≤ 4 := by
    refine (Finset.card_le_card ?_).trans hfew
    intro p hp
    obtain ⟨hpT, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hne2, hm⟩ := Finset.mem_erase.mp hpT
    exact Finset.mem_filter.mpr ⟨hm, hne2, he⟩
  have hodd := four_simple_product_without_middle_prime hprim hne hcard
  exact balance_contradiction hn (by decide) ha hodd (by norm_num)

-- With 3 and 5 simple, the factor 5+1 already supplies the sole 3 in 2*n.
theorem not_second_donor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hp : p = 11 ∨ p = 17) : n.factorization p ≠ 1 := by
  intro he
  have h5mem : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h5]
    decide
  have hpmem : p ∈ n.primeFactors.erase 5 := by
    apply Finset.mem_erase.mpr
    refine ⟨by rcases hp with rfl | rfl <;> decide, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
    decide
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  rw [← Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) h5mem,
      ← Finset.mul_prod_erase (n.primeFactors.erase 5) (fun q => 1 + q ^ n.factorization q) hpmem,
      h5, he, pow_one, pow_one] at hsum
  have h9 : 9 ∣ 2 * n := by
    rw [← hsum, ← mul_assoc]
    apply dvd_mul_of_dvd_left
    rcases hp with rfl | rfl <;> decide
  have hd : 3^2 ∣ n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left h9
  have hv := (Nat.prime_three.pow_dvd_iff_le_factorization hnpos.ne').mp hd
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card = 4 →
    n.factorization 3 = 1 → n.factorization 5 = 1 → n.factorization 7 = 1 →
    n.factorization 13 = 1 → n.factorization 2 ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.factorization 2 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 10 (max A B), ?_⟩
  intro n hn hfour
  by_cases hf : 5 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card
  · have := hB n hn hf
    omega
  · have hcard : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card = 4 := by omega
    by_cases ha : 11 ≤ n.factorization 2
    · have h7a : 7 ≤ n.factorization 2 := by omega
      have h3 := small_prime_occurs_once (Or.inl rfl) hn h7a hcard.le
      have h5 := small_prime_occurs_once (Or.inr (Or.inl rfl)) hn h7a hcard.le
      have h7 := small_prime_occurs_once (Or.inr (Or.inr rfl)) hn h7a hcard.le
      have hmiddle := some_middle_prime_occurs_once hn ha hcard.le
      have h13 := (hmiddle.resolve_left (not_second_donor hn h3 h5 (Or.inl rfl))).resolve_right
        (not_second_donor hn h3 h5 (Or.inr rfl))
      have := hA n hn hcard h3 h5 h7 h13
      omega
    · omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1_H2_R3
