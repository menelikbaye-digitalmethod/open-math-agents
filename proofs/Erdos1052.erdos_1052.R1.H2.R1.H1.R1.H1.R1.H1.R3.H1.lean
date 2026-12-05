import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3
import Mathlib

-- Credit: @DPS0340

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H1 (PR #42479 H1)

Graham's residual prime-path weight bound after stripping `{5, 19, 31, 61}` from the
`e(3) = 5, m % 18 = 9` unitary perfect balance equation.
Using `master_gen` with kernel `N = {3, 19}`, `K = 1539`, `K' = 2048` and sharpened
weights `β 7 = 64/51`, `β 13 = 56/51`, `β 11 = 8/7`, the leaf product splits into:
- at most one leaf `q` with `3 ∣ q + 1` (since `3, 5 ∉ P`, `q = 11` or `q ≥ 17`, so `β q ≤ 8/7`),
- Mersenne leaves avoiding `3` and `31`, giving at most `(64/51) * (64/63) * (2048/2047)`.
Combined with `(1 + 1/2^m) * (2048/1539) ≤ (513/512) * (2048/1539) = 4/3`, the total
product is strictly less than `2`, contradicting `master_gen`.

Credit: @DPS0340
-/

namespace Proof42479H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

lemma prime_dvd_1539 {c : ℕ} (hc : c.Prime) (hd : c ∣ 1539) :
    c ∈ ({3, 19} : Finset ℕ) := by
  have h1539 : 1539 = 3 ^ 4 * 19 := by norm_num
  rw [h1539] at hd
  rcases hc.dvd_mul.mp hd with h3 | h19
  · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
    simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h19
    simp [this]

lemma child_7_ge_41 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h7 : 7 ∣ p + 1) (hp13 : p ≠ 13) :
    41 ≤ p := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨k, hk⟩ := h14
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by rintro rfl; omega
  have hk2 : k ≠ 2 := by
    rintro rfl
    have hp27 : p = 27 := by omega
    rw [hp27] at hp
    norm_num at hp
  omega

lemma child_13_ge_103 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h13 : 13 ∣ p + 1) :
    103 ≤ p := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h26 : 26 ∣ p + 1 := by omega
  obtain ⟨k, hk⟩ := h26
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    have h25 : p = 25 := by omega
    rw [h25] at hp
    norm_num at hp
  have hk2 : k ≠ 2 := by
    rintro rfl
    have h51 : p = 51 := by omega
    rw [h51] at hp
    norm_num at hp
  have hk3 : k ≠ 3 := by
    rintro rfl
    have h77 : p = 77 := by omega
    rw [h77] at hp
    norm_num at hp
  omega

lemma child_11_ge_43 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h11 : 11 ∣ p + 1) :
    43 ≤ p := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h22 : 22 ∣ p + 1 := by omega
  obtain ⟨k, hk⟩ := h22
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    have h21 : p = 21 := by omega
    rw [h21] at hp
    norm_num at hp
  omega

lemma three_leaf_cases {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (_hq3 : q ≠ 3) (hq5 : q ≠ 5)
    (hd : 3 ∣ q + 1) : q = 11 ∨ 17 ≤ q := by
  have hodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  omega

lemma prod_le_of_card_le_one {S : Finset ℕ} {f : ℕ → ℚ} {C : ℚ}
    (hcard : S.card ≤ 1) (hC : 1 ≤ C) (hf : ∀ x ∈ S, f x ≤ C) :
    ∏ x ∈ S, f x ≤ C := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]; exact hC
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.prod_singleton]
    exact hf x (Finset.mem_singleton_self x)

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3.H1 := by
  intro m P hm hP h3P h5P h31P h19 h3card E
  let β : ℕ → ℚ := fun p =>
    if p = 7 then 64 / 51
    else if p = 13 then 56 / 51
    else if p = 11 then 8 / 7
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b7 : β 7 = 64 / 51 := by simp [β]
  have b13 : β 13 = 56 / 51 := by simp [β]
  have b11 : β 11 = 8 / 7 := by simp [β]
  have bB : ∀ p, p ≠ 7 → p ≠ 13 → p ≠ 11 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p h7 h13 h11; simp [β, h7, h13, h11]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases c7 : p = 7
    · subst c7; rw [b7]; norm_num
    by_cases c13 : p = 13
    · subst c13; rw [b13]; norm_num
    by_cases c11 : p = 11
    · subst c11; rw [b11]; norm_num
    rw [bB p c7 c13 c11]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ :=
    master_gen (N := ({3, 19} : Finset ℕ)) hP (fun c hc hd => prime_dvd_1539 hc hd)
      (by norm_num) E β hB
      (fun p hp c hc hcp _ hne => by
        by_cases c7 : c = 7
        · subst c7
          by_cases p13 : p = 13
          · subst p13; rw [b13, b7]; norm_num
          · have h41 := child_7_ge_41 (hP p hp).1 (hP p hp).2 hcp p13
            have hle := (hB p hp).2.trans (B_anti (by norm_num) h41)
            rw [b7]
            have h0 : (0 : ℚ) ≤ 1 + 1 / ((7 : ℕ) : ℚ) := by norm_num
            have hm' := mul_le_mul_of_nonneg_left hle h0
            norm_num at hm' ⊢
            linarith
        by_cases c13 : c = 13
        · subst c13
          have h103 := child_13_ge_103 (hP p hp).1 (hP p hp).2 hcp
          have hle := (hB p hp).2.trans (B_anti (by norm_num) h103)
          rw [b13]
          have h0 : (0 : ℚ) ≤ 1 + 1 / ((13 : ℕ) : ℚ) := by norm_num
          have hm' := mul_le_mul_of_nonneg_left hle h0
          norm_num at hm' ⊢
          linarith
        by_cases c11 : c = 11
        · subst c11
          have h43 := child_11_ge_43 (hP p hp).1 (hP p hp).2 hcp
          have hle := (hB p hp).2.trans (B_anti (by norm_num) h43)
          rw [b11]
          have h0 : (0 : ℚ) ≤ 1 + 1 / ((11 : ℕ) : ℚ) := by norm_num
          have hm' := mul_le_mul_of_nonneg_left hle h0
          norm_num at hm' ⊢
          linarith
        exact absurd (bB c c7 c13 c11) hne)
  let L3 := L.filter (fun q => 3 ∣ q + 1)
  let LM := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hsplit : ∏ q ∈ L, β q = (∏ q ∈ L3, β q) * (∏ q ∈ LM, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hL3_card : L3.card ≤ 1 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hLP)).trans h3card
  have hL3_bound : ∏ q ∈ L3, β q ≤ 8 / 7 := by
    refine prod_le_of_card_le_one hL3_card (by norm_num) fun q hq => ?_
    obtain ⟨hqL, hq3d⟩ := Finset.mem_filter.mp hq
    have hqP := hLP hqL
    have hq3 : q ≠ 3 := fun h => h3P (h ▸ hqP)
    have hq5 : q ≠ 5 := fun h => h5P (h ▸ hqP)
    rcases three_leaf_cases (hP q hqP).1 (hP q hqP).2 hq3 hq5 hq3d with rfl | h17
    · rw [b11]
    · exact ((hB q hqP).2.trans (B_anti (by norm_num) h17)).trans (by norm_num)
  have hLM_mers : ∀ q ∈ LM, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    obtain ⟨hqL, hqnot3⟩ := Finset.mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hcd
    have hcN := hLleaf q hqL c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
    rcases hcN with rfl | rfl
    · exact hqnot3 hcd
    · exact h19 q (hLP hqL) hcd
  have hLM_bound : ∏ q ∈ LM, β q ≤ (64 / 51 : ℚ) * (64 / 63) * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun q => if q = 3 ∨ q = 31 then 1 else β q
    have h3LM : 3 ∉ LM := fun h => h3P (hLP (Finset.mem_filter.mp h).1)
    have h31LM : 31 ∉ LM := fun h => h31P (hLP (Finset.mem_filter.mp h).1)
    have hEqLM : ∏ q ∈ LM, β q = ∏ q ∈ LM, β' q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq3 : q ≠ 3 := fun h => h3LM (h ▸ hq)
      have hq31 : q ≠ 31 := fun h => h31LM (h ▸ hq)
      simp [β', hq3, hq31]
    have hMb := mersenne_bound β' LM
      (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      hLM_mers
      (fun q hq => by
        have hq3 : q ≠ 3 := fun h => h3LM (h ▸ hq)
        have hq31 : q ≠ 31 := fun h => h31LM (h ▸ hq)
        have hβeq : β' q = β q := by simp [β', hq3, hq31]
        rw [hβeq]
        exact ⟨by
          have hpos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
          linarith [(hB q (hLP (Finset.mem_filter.mp hq).1)).1],
          (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    have hβ'3 : β' 3 = 1 := by simp [β']
    have hβ'31 : β' 31 = 1 := by simp [β']
    have hβ'7 : β' 7 = 64 / 51 := by simp [β', b7]
    have hβ'127 : β' 127 = 64 / 63 := by
      have : β 127 = 64 / 63 := by rw [bB 127 (by norm_num) (by norm_num) (by norm_num)]; norm_num
      simp [β', this]
    rw [hEqLM]
    have hle := hMb ⟨by rw [hβ'3], by rw [hβ'7]; norm_num, by rw [hβ'31], by rw [hβ'127]; norm_num⟩
    rw [hβ'3, hβ'7, hβ'31, hβ'127] at hle
    linarith
  have hL3_nn : (0 : ℚ) ≤ ∏ q ∈ L3, β q := Finset.prod_nonneg fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP (Finset.mem_filter.mp hq).1)).1]
  have hLM_nn : (0 : ℚ) ≤ ∏ q ∈ LM, β q := Finset.prod_nonneg fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP (Finset.mem_filter.mp hq).1)).1]
  have hL_bound : ∏ q ∈ L, β q ≤ (8 / 7 : ℚ) * ((64 / 51) * (64 / 63) * (2048 / 2047)) := by
    rw [hsplit]
    exact mul_le_mul hL3_bound hLM_bound hLM_nn (by norm_num)
  have h2m : (1 : ℚ) + 1 / (2 : ℚ) ^ m ≤ 513 / 512 := by
    have hpow : (512 : ℚ) ≤ (2 : ℚ) ^ m := by
      have : (2 : ℕ) ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have : (512 : ℕ) ≤ 2 ^ m := by simpa using this
      exact_mod_cast this
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / 512 := one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hfac_bound : (1 + 1 / (2 : ℚ) ^ m) * ((2048 : ℚ) / 1539) ≤ 4 / 3 := by
    have h1 := mul_le_mul_of_nonneg_right h2m (by norm_num : (0 : ℚ) ≤ 2048 / 1539)
    linarith
  have hL_nn : (0 : ℚ) ≤ ∏ q ∈ L, β q := by rw [hsplit]; exact mul_nonneg hL3_nn hLM_nn
  have htot : (1 + 1 / (2 : ℚ) ^ m) * ((2048 : ℚ) / 1539) * ∏ q ∈ L, β q ≤
      (4 / 3) * ((8 / 7) * ((64 / 51) * (64 / 63) * (2048 / 2047))) :=
    mul_le_mul hfac_bound hL_bound hL_nn (by norm_num)
  norm_num at htot hmain ⊢
  linarith

end Proof42479H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3.H1 := Proof42479H1.h1
