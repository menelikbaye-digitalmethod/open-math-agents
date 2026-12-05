import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H2.R1

Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2 (the a = 64 mod 128
layer with 223, 991, 1783 | n, 274177^2 | n or 137089^2 | n, and 67280421310721^2 | n) into
274177^2 | n (H1) versus not 274177^2 | n and 137089^2 | n (H2).

Unconditionally proved in main:
1. Non-divisibility 3 ∤ a: if 3 | a with a = 64 mod 128, then a is an odd multiple of 192, so the
   prime 769 | 2^192 + 1 divides 2^a + 1 and hence n, contradicting hl below 1899.
2. Kernel cardinality 3 <= S.card and lower bound 3151 <= z for all z in S: if S.card = 2, then
   S = {r, 67280421310721}, which rules out 274177 in S (since r < 250100 < 274177) and forces
   r = 137089; then (1 + 5/137089) * (1 + 5/67280421310721) <= 2501/2500 contradicts Y > 2501/2500.
   Substituting 3 <= S.card into 2101 * S.card + 6299 <= 4 * z yields 3151 <= z.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R1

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

theorem dvd_769_pow192 : 769 ∣ 2 ^ 192 + 1 := by
  have h12 : 2 ^ 12 ≡ 251 [MOD 769] := by norm_num [Nat.ModEq]
  have h24 : 2 ^ 24 ≡ 712 [MOD 769] := square_residue h12 rfl (by norm_num [Nat.ModEq])
  have h48 : 2 ^ 48 ≡ 173 [MOD 769] := square_residue h24 rfl (by norm_num [Nat.ModEq])
  have h96 : 2 ^ 96 ≡ 707 [MOD 769] := square_residue h48 rfl (by norm_num [Nat.ModEq])
  have h192 : 2 ^ 192 ≡ 768 [MOD 769] := square_residue h96 rfl (by norm_num [Nat.ModEq])
  rw [Nat.ModEq] at h192
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h192])

theorem not_three_dvd_a {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h48 : 48 ≤ padicValNat 2 n) (hm128 : padicValNat 2 n % 128 = 64) :
    ¬ 3 ∣ padicValNat 2 n := by
  intro h3a
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS h2
  obtain ⟨_, S5, _, _, _, _, _, _⟩ := facts hP hK E
  have h769_pow : 769 ∣ 2 ^ padicValNat 2 n + 1 := by
    have e : padicValNat 2 n = 192 * (2 * (padicValNat 2 n / 384) + 1) := by omega
    have hodd := odd_mult (c := 192) (m := 2 * (padicValNat 2 n / 384) + 1)
      ⟨padicValNat 2 n / 384, rfl⟩
    rw [← e] at hodd
    exact dvd_769_pow192.trans hodd
  have h769_nS : 769 ∉ S := big_notMem hNb (by norm_num)
  have hp769 : 769 ∈ P := S5 769 (by norm_num) (by norm_num) h769_nS h769_pow
  have h769_n : 769 ∣ n := ((hmem 769).mp hp769).2.2.1
  rcases hl 769 (by norm_num) h769_n (by norm_num) with e | e | e | e | e | e | e | e | e <;>
    exact absurd e (by norm_num)

theorem card_ge_three_and_min_3151 {n r : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hrlt : r < 250100) (hr : r ∈ S)
    (hlb : ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z)
    (hsq1 : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n)
    (hsq2 : 67280421310721 ^ 2 ∣ n) :
    3 ≤ S.card ∧ ∀ z ∈ S, 3151 ≤ z := by
  have h67S : 67280421310721 ∈ S :=
    (hS 67280421310721).mpr ⟨prime_67280421310721, by norm_num, hsq2⟩
  have hne : r ≠ 67280421310721 := by omega
  have hsub2 : ({r, 67280421310721} : Finset ℕ) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr h67S⟩
  have hcard2 : 2 ≤ S.card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub2
  have hcard3 : 3 ≤ S.card := by
    by_contra hlt3
    have hcard_eq : S.card ≤ ({r, 67280421310721} : Finset ℕ).card := by
      rw [Finset.card_pair hne]
      omega
    have hSeq : S = {r, 67280421310721} := (Finset.eq_of_subset_of_card_le hsub2 hcard_eq).symm
    rcases hsq1 with h274 | h137
    · have h274S : 274177 ∈ S := (hS 274177).mpr ⟨by norm_num, by norm_num, h274⟩
      rw [hSeq] at h274S
      rcases Finset.mem_insert.mp h274S with heq | hmem
      · omega
      · rw [Finset.mem_singleton] at hmem
        omega
    · have h137S : 137089 ∈ S := (hS 137089).mpr ⟨by norm_num, by norm_num, h137⟩
      rw [hSeq] at h137S
      have hr137 : r = 137089 := by
        rcases Finset.mem_insert.mp h137S with heq | hmem
        · exact heq.symm
        · rw [Finset.mem_singleton] at hmem
          omega
      subst hr137
      rw [hSeq, Finset.prod_pair (by norm_num : (137089 : ℕ) ≠ 67280421310721)] at hthick
      norm_num at hthick
  refine ⟨hcard3, fun z hz => ?_⟩
  have hzw := hlb z hz
  omega

/-- Case 274177^2 | n of the a = 64 mod 128 Fermat-6 layer with 3 ∤ a and 3 <= S.card. -/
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
    padicValNat 2 n % 128 = 64 → 128 ∣ r - 1 →
    274177 ∣ n → (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) → 67280421310721 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → 3 ≤ S.card → (∀ z ∈ S, 3151 ≤ z) → 274177 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

/-- Case not 274177^2 | n and 137089^2 | n of the a = 64 mod 128 layer with 3 ∤ a and 3 <= S.card. -/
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
    padicValNat 2 n % 128 = 64 → 128 ∣ r - 1 →
    274177 ∣ n → (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) → 67280421310721 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → 3 ≤ S.card → (∀ z ∈ S, 3151 ≤ z) →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

/-- Combines the 274177^2 | n and 137089^2 | n branches into parent H2. -/
theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.H2 := by
  intro h1 h2 r hrlt
  obtain ⟨A1, hA1⟩ := h1 r hrlt
  obtain ⟨A2, hA2⟩ := h2 r hrlt
  refine ⟨max A1 A2, fun n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl
    h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb hm128 hr128 hdvd1 hsq1 hsq2 => ?_⟩
  have hnot3 : ¬ 3 ∣ padicValNat 2 n := not_three_dvd_a hn hS hadm1 hadm2 hl h48 hm128
  obtain ⟨hcard3, hz3151⟩ := card_ge_three_and_min_3151 hS hthick hrlt hr hlb hsq1 hsq2
  by_cases h274 : 274177 ^ 2 ∣ n
  · have hle : padicValNat 2 n ≤ A1 := hA1 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres
      h16 h64 h31 hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb hm128 hr128
      hdvd1 hsq1 hsq2 hnot3 hcard3 hz3151 h274
    exact hle.trans (le_max_left _ _)
  · have h137 : 137089 ^ 2 ∣ n := hsq1.resolve_left h274
    have hle : padicValNat 2 n ≤ A2 := hA2 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres
      h16 h64 h31 hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb hm128 hr128
      hdvd1 hsq1 hsq2 hnot3 hcard3 hz3151 h274 h137
    exact hle.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R1
