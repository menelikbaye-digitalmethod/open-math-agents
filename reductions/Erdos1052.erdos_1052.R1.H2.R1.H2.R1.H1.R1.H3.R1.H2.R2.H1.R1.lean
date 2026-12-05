import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2 (the a = 16 mod 32
layer with 607 and 223 dividing n, 3967 not dividing n, 5001 / 5000 < Y, and 65537^2 | n)
into base-2 supplier witness below 2000000 (H1) versus non-base-2 witness below 2000000 (H2).

Unconditionally proved here:
1. Non-divisibility 3 ∤ a and 7 ∤ a, hence 80 <= a:
   - If 3 | a with a = 16 mod 32, then 193 | 2^48 + 1 divides 2^a + 1 and hence n,
     contradicting the small-prime list below 2100.
   - If 7 | a with a = 16 mod 32, then 449 | 2^112 + 1 divides 2^a + 1 and hence n,
     again contradicting the small-prime list below 2100.
2. Small second kernel prime existence: 65537 in S and S.card <= 44 together with
   5001 / 5000 < prod_{z in S} (1 + 5 / z) force some r in S with r != 65537 and r < 2000000,
   since otherwise the product would be at most (1 + 5 / 65537) * (1 + 43 / 390000) <= 5001 / 5000.
3. Order-of-2 modulus: if r in S divides 2^a + 1 and a = 16 mod 32, then 32 | r - 1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2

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
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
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
    rcases hl 193 (by norm_num) h193_n (by norm_num) with e | e | e | e | e | e | e | e <;>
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
    rcases hl 449 (by norm_num) h449_n (by norm_num) with e | e | e | e | e | e | e | e <;>
      exact absurd e (by norm_num)
  exact ⟨hnot3, hnot7, ge_80_of_not_three_dvd h48 hm32 hnot3⟩

theorem pow_one_add_le : ∀ m : ℕ, m ≤ 10000 →
    (1 + 1 / (400000 : ℚ)) ^ m ≤ 1 + (m : ℚ) / 390000
  | 0, _ => by norm_num
  | m + 1, hm => by
    have ih := pow_one_add_le m (by omega)
    have hq : (m : ℚ) ≤ 9999 := by exact_mod_cast (by omega : m ≤ 9999)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

theorem exists_small_other_kernel_prime {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc44 : S.card ≤ 44) (h65 : 65537 ^ 2 ∣ n) :
    ∃ r ∈ S, r ≠ 65537 ∧ r < 2000000 := by
  have h65S : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by norm_num, h65⟩
  by_contra hnone
  push Not at hnone
  have hge : ∀ z ∈ S.erase 65537, (1 + 5 / (z : ℚ)) ≤ 1 + 1 / (400000 : ℚ) := by
    intro z hz
    have hzm : z ∈ S := Finset.mem_of_mem_erase hz
    have hzne : z ≠ 65537 := Finset.ne_of_mem_erase hz
    have hz2m : (2000000 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hnone z hzm hzne
    have hdiv : (5 : ℚ) / (z : ℚ) ≤ 5 / 2000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz2m
    linarith
  have hprod_le :
      ∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ)) ≤
        (1 + 1 / (400000 : ℚ)) ^ (S.erase 65537).card := by
    have hle := Finset.prod_le_prod
      (fun z _ => add_nonneg zero_le_one (div_nonneg (by norm_num) (Nat.cast_nonneg z)))
      hge
    simpa [Finset.prod_const] using hle
  have hcard_le : (S.erase 65537).card ≤ 43 := by
    rw [Finset.card_erase_of_mem h65S]
    omega
  have hpow_le : (1 + 1 / (400000 : ℚ)) ^ (S.erase 65537).card ≤ 1 + (43 : ℚ) / 390000 := by
    have h1 := pow_one_add_le (S.erase 65537).card (by omega)
    have h2 : ((S.erase 65537).card : ℚ) ≤ 43 := by exact_mod_cast hcard_le
    linarith
  have hfull : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ (1 + 5 / (65537 : ℚ)) * (1 + (43 : ℚ) / 390000) := by
    rw [← Finset.mul_prod_erase S (fun z => (1 + 5 / (z : ℚ))) h65S]
    exact mul_le_mul_of_nonneg_left (hprod_le.trans hpow_le) (by norm_num)
  have hnum : (1 + 5 / (65537 : ℚ)) * (1 + (43 : ℚ) / 390000) ≤ 5001 / 5000 := by norm_num
  linarith

theorem orderOf_two_mod_odd_prime_dvd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) (ha1 : 1 ≤ a) :
    2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := by omega
  have hcast : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow_a : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by have := hp.two_le; omega)
  have hpow_2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_a]
    norm_num
  have hdvd_2a : orderOf (2 : ZMod p) ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hpow_2a
  have hndvd_a : ¬ orderOf (2 : ZMod p) ∣ a := by
    intro hda
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    exact hneg_ne (hpow_a.symm.trans h1)
  have ho0 : orderOf (2 : ZMod p) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd_2a
  have h2k_dvd : 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod p) := by
    by_contra hnot
    have hlt : (orderOf (2 : ZMod p)).factorization 2 < a.factorization 2 + 1 :=
      Nat.lt_of_not_le fun hge =>
        hnot ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr hge)
    have hfac_le : ∀ q : ℕ, (orderOf (2 : ZMod p)).factorization q ≤ a.factorization q := by
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        omega
      · have hle_2a_q : (orderOf (2 : ZMod p)).factorization q ≤ (2 * a).factorization q :=
          (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd_2a q
        rw [Nat.factorization_mul (by norm_num) ha0, Finsupp.add_apply,
          Nat.prime_two.factorization] at hle_2a_q
        simp only [Finsupp.single_apply, Ne.symm hq2, ↓reduceIte, zero_add] at hle_2a_q
        exact hle_2a_q
    exact hndvd_a ((Nat.factorization_le_iff_dvd ho0 ha0).mp hfac_le)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by have := hp.two_le; omega)
  exact h2k_dvd.trans (ZMod.orderOf_dvd_card_sub_one h2ne0)

theorem mod_32_of_base2 {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ 2 ^ a + 1) (hm32 : a % 32 = 16) : 32 ∣ r - 1 := by
  have ha0 : a ≠ 0 := by omega
  have h16a : 2 ^ 4 ∣ a := ⟨a / 16, by omega⟩
  have h4le : 4 ≤ a.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0).mp h16a
  have h2k : 2 ^ (a.factorization 2 + 1) ∣ r - 1 :=
    orderOf_two_mod_odd_prime_dvd hr hr2 hd (by omega)
  have h32 : 2 ^ 5 ∣ 2 ^ (a.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
  exact dvd_trans (by norm_num : 32 ∣ 2 ^ 5) (h32.trans h2k)

/-- Base-2 supplier witness r in S below 2000000 with r != 65537 and 32 | r - 1. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∃ r ∈ S, r ≠ 65537 ∧ r < 2000000 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧ 32 ∣ r - 1) →
    padicValNat 2 n ≤ A

/-- Non-base-2 witness r in S below 2000000 with r != 65537. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∃ r ∈ S, r ≠ 65537 ∧ r < 2000000) →
    (∀ r ∈ S, r ≠ 65537 → r < 2000000 → ¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31
      hl h607 h223 hn3967 h48 hthick hc2 hc44 hm32 h65 => ?_⟩
  obtain ⟨hnot3, hnot7, h80⟩ := not_three_and_not_seven_dvd_a h hS hadm1 hadm2 hl h48 hm32
  have hex := exists_small_other_kernel_prime hS hthick hc44 h65
  by_cases hbase2 : ∃ r ∈ S, r ≠ 65537 ∧ r < 2000000 ∧ r ∣ 2 ^ padicValNat 2 n + 1
  · obtain ⟨r, hrS, hne, hlt, hdvd⟩ := hbase2
    obtain ⟨hrp, hr2, _⟩ := (hS r).mp hrS
    have h32 := mod_32_of_base2 hrp hr2 hdvd hm32
    exact le_trans (hA1 n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31
      hl h607 h223 hn3967 h48 hthick hc2 hc44 hm32 h65 hnot3 hnot7 h80
      ⟨r, hrS, hne, hlt, hdvd, h32⟩) (le_max_left A1 A2)
  · push Not at hbase2
    exact le_trans (hA2 n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31
      hl h607 h223 hn3967 h48 hthick hc2 hc44 hm32 h65 hnot3 hnot7 h80 hex hbase2)
      (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1
