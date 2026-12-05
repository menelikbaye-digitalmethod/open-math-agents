import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2 (the a = 16 mod 32
layer with 223, 991, 1783 | n and 65537^2 | n) into r = 65537 (H1) versus r != 65537 (H2).

Unconditionally proved in main:
1. Non-divisibility 3 ∤ a and 7 ∤ a, hence 80 <= a:
   - If 3 | a with a = 16 mod 32, then a is an odd multiple of 48, so 193 | 2^48 + 1 divides 2^a + 1
     and hence n, contradicting hl below 1899 (and eliminating a = 48, forcing 80 <= a).
   - If 7 | a with a = 16 mod 32, then a is an odd multiple of 112, so 449 | 2^112 + 1 divides 2^a + 1
     and hence n, again contradicting hl below 1899.
2. Kernel cardinality 2 <= S.card and lower bound 2626 <= z for all z in S:
   If S.card <= 1, then 65537 in S forces S = {65537}, giving Y = 1 + 5/65537 <= 2501/2500 and
   contradicting Y > 2501/2500. Substituting 2 <= S.card into 2101 * S.card + 6299 <= 4 * z
   yields 2626 <= z.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 hiding H1 H2 H3 main

theorem square_residue {a b r z j : ℕ} (h : 2 ^ j ≡ a [MOD z])
    (hj : j + j = b) (hr : a * a ≡ r [MOD z]) : 2 ^ b ≡ r [MOD z] := by
  subst b
  rw [pow_add]
  exact (h.mul h).trans hr

theorem dvd_193_pow48 : 193 ∣ 2 ^ 48 + 1 := by
  have h12 : 2 ^ 12 ≡ 43 [MOD 193] := by norm_num [Nat.ModEq]
  have h24 : 2 ^ 24 ≡ 112 [MOD 193] := square_residue h12 rfl (by norm_num [Nat.ModEq])
  have h48 : 2 ^ 48 ≡ 192 [MOD 193] := square_residue h24 rfl (by norm_num [Nat.ModEq])
  rw [Nat.ModEq] at h48
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h48])

theorem dvd_449_pow112 : 449 ∣ 2 ^ 112 + 1 := by
  have h14 : 2 ^ 14 ≡ 220 [MOD 449] := by norm_num [Nat.ModEq]
  have h28 : 2 ^ 28 ≡ 357 [MOD 449] := square_residue h14 rfl (by norm_num [Nat.ModEq])
  have h56 : 2 ^ 56 ≡ 382 [MOD 449] := square_residue h28 rfl (by norm_num [Nat.ModEq])
  have h112 : 2 ^ 112 ≡ 448 [MOD 449] := square_residue h56 rfl (by norm_num [Nat.ModEq])
  rw [Nat.ModEq] at h112
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h112])

theorem ge_80_of_not_three_dvd {a : ℕ} (h48 : 48 ≤ a) (hm32 : a % 32 = 16) (hn3 : ¬ 3 ∣ a) :
    80 ≤ a := by
  omega

theorem not_three_and_not_seven_dvd_a {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h48 : 48 ≤ padicValNat 2 n) (hm32 : padicValNat 2 n % 32 = 16) :
    ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ 80 ≤ padicValNat 2 n := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS h2
  obtain ⟨_, S5, _, _, _, _, _, _⟩ := facts hP hK E
  have hnot3 : ¬ 3 ∣ padicValNat 2 n := by
    intro h3a
    have h193_pow : 193 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 48 * (2 * (padicValNat 2 n / 96) + 1) := by omega
      have hodd := odd_mult (c := 48) (m := 2 * (padicValNat 2 n / 96) + 1)
        ⟨padicValNat 2 n / 96, rfl⟩
      rw [← e] at hodd
      exact dvd_193_pow48.trans hodd
    have hp193 : 193 ∈ P := S5 193 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h193_pow
    have h193_n : 193 ∣ n := ((hmem 193).mp hp193).2.2.1
    rcases hl 193 (by norm_num) h193_n (by norm_num) with e | e | e | e | e | e | e | e | e <;>
      exact absurd e (by norm_num)
  have hnot7 : ¬ 7 ∣ padicValNat 2 n := by
    intro h7a
    have h449_pow : 449 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 112 * (2 * (padicValNat 2 n / 224) + 1) := by omega
      have hodd := odd_mult (c := 112) (m := 2 * (padicValNat 2 n / 224) + 1)
        ⟨padicValNat 2 n / 224, rfl⟩
      rw [← e] at hodd
      exact dvd_449_pow112.trans hodd
    have hp449 : 449 ∈ P := S5 449 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h449_pow
    have h449_n : 449 ∣ n := ((hmem 449).mp hp449).2.2.1
    rcases hl 449 (by norm_num) h449_n (by norm_num) with e | e | e | e | e | e | e | e | e <;>
      exact absurd e (by norm_num)
  exact ⟨hnot3, hnot7, ge_80_of_not_three_dvd h48 hm32 hnot3⟩

theorem card_ge_two_and_min_2626 {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hlb : ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z)
    (h65 : 65537 ^ 2 ∣ n) :
    2 ≤ S.card ∧ ∀ z ∈ S, 2626 ≤ z := by
  have h65S : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by norm_num, h65⟩
  have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨65537, h65S⟩
  have hcard2 : 2 ≤ S.card := by
    by_contra hlt2
    have hsub : S ⊆ ({65537} : Finset ℕ) := by
      have hcard_le : S.card ≤ ({65537} : Finset ℕ).card := by simp; omega
      have hsup : ({65537} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h65S
      have hSeq := (Finset.eq_of_subset_of_card_le hsup hcard_le).symm
      rw [hSeq]
    have hSeq : S = {65537} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h65S) (by simp; omega)).symm
    rw [hSeq, Finset.prod_singleton] at hthick
    norm_num at hthick
  refine ⟨hcard2, fun z hz => ?_⟩
  have hzw := hlb z hz
  omega

/-- Case r = 65537 of the a = 16 mod 32 layer with 3 ∤ a, 7 ∤ a, 80 <= a, and 2 <= S.card. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ padicValNat 2 n + 1 → r % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    2 ≤ S.card → (∀ z ∈ S, 2626 ≤ z) → r = 65537 →
    padicValNat 2 n ≤ A

/-- Case r != 65537 of the a = 16 mod 32 layer with 3 ∤ a, 7 ∤ a, 80 <= a, and 2 <= S.card. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ padicValNat 2 n + 1 → r % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    2 ≤ S.card → (∀ z ∈ S, 2626 ≤ z) → r ≠ 65537 →
    padicValNat 2 n ≤ A

/-- Combines the r = 65537 and r != 65537 branches into parent H1. -/
theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.H1 := by
  intro h1 h2 r hrlt
  obtain ⟨A1, hA1⟩ := h1 r hrlt
  obtain ⟨A2, hA2⟩ := h2 r hrlt
  refine ⟨max A1 A2, fun n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl
    h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb hm32 h65 => ?_⟩
  obtain ⟨hnot3, hnot7, ha80⟩ := not_three_and_not_seven_dvd_a hn hS hadm1 hadm2 hl h48 hm32
  obtain ⟨hcard2, hz2626⟩ := card_ge_two_and_min_2626 hS hthick hlb h65
  by_cases hr65 : r = 65537
  · have hle : padicValNat 2 n ≤ A1 := hA1 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres
      h16 h64 h31 hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb hm32 h65
      hnot3 hnot7 ha80 hcard2 hz2626 hr65
    exact hle.trans (le_max_left _ _)
  · have hle : padicValNat 2 n ≤ A2 := hA2 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres
      h16 h64 h31 hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb hm32 h65
      hnot3 hnot7 ha80 hcard2 hz2626 hr65
    exact hle.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1
