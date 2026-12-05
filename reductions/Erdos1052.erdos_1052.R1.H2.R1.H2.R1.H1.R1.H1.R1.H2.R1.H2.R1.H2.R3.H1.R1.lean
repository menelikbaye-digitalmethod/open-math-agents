import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R3.H1.R1

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R3 (the
63463-131071-524287 branch with thin kernel threshold 25000 <= z and 6001/6000 < Y <= 5001/5000)
into simple 524287 (H1) versus kernel 524287 (H2).

Unconditionally proved here:
1. Three-divisibility implies 128 | padicValNat 2 n: from 16 | a and a % 64 != 32, if 128 ∤ a
   then either a % 32 = 16 (so 193 | 2^48 + 1 | 2^a + 1 puts 193 in P and hence 193 | n) or
   a % 128 = 64 (so 769 | 2^192 + 1 | 2^a + 1 puts 769 in P and hence 769 | n), both
   contradicting the prime-exclusion gap below 20699.
2. When 524287 is simple (¬ 524287^2 | n), all 12 primes in
   {3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287} enter P, forcing every
   additional prime divisor q | n below 25000 to satisfy q >= 21549 by integer abundancy.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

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

theorem dvd_769_pow192 : 769 ∣ 2 ^ 192 + 1 := by
  have h12 : 2 ^ 12 ≡ 251 [MOD 769] := by norm_num [Nat.ModEq]
  have h24 : 2 ^ 24 ≡ 712 [MOD 769] := square_residue h12 rfl (by norm_num [Nat.ModEq])
  have h48 : 2 ^ 48 ≡ 173 [MOD 769] := square_residue h24 rfl (by norm_num [Nat.ModEq])
  have h96 : 2 ^ 96 ≡ 707 [MOD 769] := square_residue h48 rfl (by norm_num [Nat.ModEq])
  have h192 : 2 ^ 192 ≡ 768 [MOD 769] := square_residue h96 rfl (by norm_num [Nat.ModEq])
  rw [Nat.ModEq] at h192
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h192])

theorem split_mod_of_not_128 {a : ℕ} (h16 : 16 ∣ a) (hn64 : a % 64 ≠ 32) (hn128 : ¬ 128 ∣ a) :
    a % 32 = 16 ∨ a % 128 = 64 := by
  omega

theorem eq_48_odd {a : ℕ} (hm32 : a % 32 = 16) (h3 : 3 ∣ a) :
    a = 48 * (2 * (a / 96) + 1) := by
  omega

theorem eq_192_odd {a : ℕ} (hm128 : a % 128 = 64) (h3 : 3 ∣ a) :
    a = 192 * (2 * (a / 384) + 1) := by
  omega

theorem odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul, ← Int.natCast_dvd_natCast]
  push_cast
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : ((2 : ℤ) ^ c) ^ (2 * (k + 1) + 1) + 1 =
        ((2 : ℤ) ^ c) ^ 2 * (((2 : ℤ) ^ c) ^ (2 * k + 1) + 1) -
          ((2 : ℤ) ^ c - 1) * ((2 : ℤ) ^ c + 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)

theorem three_dvd_imp_128_dvd {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h16 : 16 ∣ padicValNat 2 n) (hn64 : padicValNat 2 n % 64 ≠ 32)
    (h64 : 64 ≤ padicValNat 2 n) (hge : ∀ z ∈ S, 25000 ≤ z)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
        q = 3967 ∨ q = 7933) :
    3 ∣ padicValNat 2 n → 128 ∣ padicValNat 2 n := by
  intro h3a
  by_contra hn128
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h64)
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS h2
  obtain ⟨_, S5, _, _, _, _, _, _⟩ := facts hP hK E
  rcases split_mod_of_not_128 h16 hn64 hn128 with hm32 | hm128
  · have h193_pow : 193 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e := eq_48_odd hm32 h3a
      have hodd := odd_mult (c := 48) (m := 2 * (padicValNat 2 n / 96) + 1)
        ⟨padicValNat 2 n / 96, rfl⟩
      rw [← e] at hodd
      exact dvd_193_pow48.trans hodd
    have h193N : 193 ∉ S := fun hx => absurd (hge 193 hx) (by norm_num)
    have hp193 : 193 ∈ P := S5 193 (by norm_num) (by norm_num) h193N h193_pow
    have h193_n : 193 ∣ n := ((hmem 193).mp hp193).2.2.1
    rcases hgap 193 (by norm_num) h193_n (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  · have h769_pow : 769 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e := eq_192_odd hm128 h3a
      have hodd := odd_mult (c := 192) (m := 2 * (padicValNat 2 n / 384) + 1)
        ⟨padicValNat 2 n / 384, rfl⟩
      rw [← e] at hodd
      exact dvd_769_pow192.trans hodd
    have h769N : 769 ∉ S := fun hx => absurd (hge 769 hx) (by norm_num)
    have hp769 : 769 ∈ P := S5 769 (by norm_num) (by norm_num) h769N h769_pow
    have h769_n : 769 ∣ n := ((hmem 769).mp hp769).2.2.1
    rcases hgap 769 (by norm_num) h769_n (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e

theorem prod_B_succ :
    ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287} : Finset ℕ), (p + 1) =
      2297756191897786735448031315886080 := by
  repeat rw [Finset.prod_insert (by norm_num)]
  rw [Finset.prod_singleton]
  norm_num

theorem prod_B_self :
    ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287} : Finset ℕ), p =
      1148931411058315376693068404302745 := by
  repeat rw [Finset.prod_insert (by norm_num)]
  rw [Finset.prod_singleton]
  norm_num

theorem abund_contradict_21549 {q : ℕ} (hq : q < 21549)
    (h : (q + 1) * 2297756191897786735448031315886080 <
      2 * (q * 1148931411058315376693068404302745)) : False := by
  omega

theorem full_gap_21549 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n)
    (h64 : 64 ≤ padicValNat 2 n) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h7933 : 7933 ∣ n) (h63463 : 63463 ∣ n) (hn63463 : ¬ 63463 ^ 2 ∣ n)
    (h131071 : 131071 ∣ n) (hn131071 : ¬ 131071 ^ 2 ∣ n)
    (h524287 : 524287 ∣ n) (hn524287 : ¬ 524287 ^ 2 ∣ n) :
    ∀ q : ℕ, q.Prime → q ∣ n → q < 21549 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
        q = 3967 ∨ q = 7933 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h64)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  obtain ⟨K, K', P, hP, hK, hKK1, _, E, hmem⟩ := setup7 hn hS h2
  have hmem_simp : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → ¬ p ^ 2 ∣ n → p ∈ P :=
    fun p hp hp2 hpn hpsq =>
      (hmem p).mpr ⟨hp, hp2, hpn, fun hpS => hpsq ((hS p).mp hpS).2.2⟩
  have hmem_lt : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p < 25000 → p ∈ P :=
    fun p hp hp2 hpn hlt =>
      (hmem p).mpr ⟨hp, hp2, hpn, fun hpS => absurd (hge p hpS) (not_le.mpr hlt)⟩
  have m3 : 3 ∈ P := hmem_lt 3 (by norm_num) (by norm_num) h3 (by norm_num)
  have m5 : 5 ∈ P := hmem_lt 5 (by norm_num) (by norm_num) h5 (by norm_num)
  have m7 : 7 ∈ P := hmem_lt 7 (by norm_num) (by norm_num) h7 (by norm_num)
  have m19 : 19 ∈ P := hmem_lt 19 (by norm_num) (by norm_num) h19 (by norm_num)
  have m31 : 31 ∈ P := hmem_lt 31 (by norm_num) (by norm_num) h31 (by norm_num)
  have m223 : 223 ∈ P := hmem_lt 223 (by norm_num) (by norm_num) h223 (by norm_num)
  have m607 : 607 ∈ P := hmem_lt 607 (by norm_num) (by norm_num) h607 (by norm_num)
  have m3967 : 3967 ∈ P := hmem_lt 3967 (by norm_num) (by norm_num) h3967 (by norm_num)
  have m7933 : 7933 ∈ P := hmem_lt 7933 (by norm_num) (by norm_num) h7933 (by norm_num)
  have m63463 : 63463 ∈ P := hmem_simp 63463 (by norm_num) (by norm_num) h63463 hn63463
  have m131071 : 131071 ∈ P := hmem_simp 131071 (by norm_num) (by norm_num) h131071 hn131071
  have m524287 : 524287 ∈ P := hmem_simp 524287 (by norm_num) (by norm_num) h524287 hn524287
  intro q hqp hqn hqlt
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hq3 : q = 3
  · exact Or.inr (Or.inl hq3)
  by_cases hq5 : q = 5
  · exact Or.inr (Or.inr (Or.inl hq5))
  by_cases hq7 : q = 7
  · exact Or.inr (Or.inr (Or.inr (Or.inl hq7)))
  by_cases hq19 : q = 19
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq19))))
  by_cases hq31 : q = 31
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq31)))))
  by_cases hq223 : q = 223
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq223))))))
  by_cases hq607 : q = 607
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq607)))))))
  by_cases hq3967 : q = 3967
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq3967))))))))
  by_cases hq7933 : q = 7933
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq7933))))))))
  exfalso
  have mq : q ∈ P := hmem_lt q hqp hq2 hqn (lt_trans hqlt (by norm_num))
  let B : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071, 524287}
  have hqB : q ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    intro hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h
    · exact hq3 h
    · exact hq5 h
    · exact hq7 h
    · exact hq19 h
    · exact hq31 h
    · exact hq223 h
    · exact hq607 h
    · exact hq3967 h
    · exact hq7933 h
    · subst h; norm_num at hqlt
    · subst h; norm_num at hqlt
    · subst h; norm_num at hqlt
  have hsub : insert q B ⊆ P := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mq
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact m223
    · exact m607
    · exact m3967
    · exact m7933
    · exact m63463
    · exact m131071
    · exact m524287
  have hab := S_abund hP (K_pos hNS hK) hKK1 E hsub
  rw [Finset.prod_insert hqB, Finset.prod_insert hqB] at hab
  dsimp only [B] at hab
  rw [prod_B_succ, prod_B_self] at hab
  exact abund_contradict_21549 hqlt hab

/-- Simple 524287 branch with 3 | a -> 128 | a and extended prime-exclusion bound q < 21549. -/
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    6001 / 6000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    524287 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    (3 ∣ padicValNat 2 n → 128 ∣ padicValNat 2 n) →
    ¬ 524287 ^ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 21549 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    padicValNat 2 n ≤ A

/-- Kernel 524287 branch with 3 | a -> 128 | a, 524287^2 | n, and 524287 in S. -/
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    6001 / 6000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    524287 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    (3 ∣ padicValNat 2 n → 128 ∣ padicValNat 2 n) →
    524287 ^ 2 ∣ n →
    524287 ∈ S →
    padicValNat 2 n ≤ A

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223
      h607 h3967 h64 hlow hup hge hn8191 h7933 hn19423 h63463 hn63463 h131071 hn131071 hmod1
      h524287 hgap => ?_⟩
  have h3_128 := three_dvd_imp_128_dvd h hS h16 hn64 h64 hge hgap
  by_cases h524sq : 524287 ^ 2 ∣ n
  · have hm524S : 524287 ∈ S := (hS 524287).mpr ⟨by norm_num, by norm_num, h524sq⟩
    exact le_trans (hA2 n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223
      h607 h3967 h64 hlow hup hge hn8191 h7933 hn19423 h63463 hn63463 h131071 hn131071
      hmod1 h524287 hgap h3_128 h524sq hm524S) (le_max_right A1 A2)
  · have hgap2 := full_gap_21549 h hS hadm1 h3 h5 h7 h19 h31 h223 h607 h3967 h64 hge
      h7933 h63463 hn63463 h131071 hn131071 h524287 h524sq
    exact le_trans (hA1 n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223
      h607 h3967 h64 hlow hup hge hn8191 h7933 hn19423 h63463 hn63463 h131071 hn131071
      hmod1 h524287 hgap h3_128 h524sq hgap2) (le_max_left A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3_H1_R1
