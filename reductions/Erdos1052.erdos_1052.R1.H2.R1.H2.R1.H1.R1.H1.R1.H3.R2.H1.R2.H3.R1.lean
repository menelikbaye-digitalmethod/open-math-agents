import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H3.R1

Splits step H3 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2 (the 128 | a
high-valuation layer with 223, 991, 1783 | n and r | 2^a + 1 below 250100) into three
2-adic valuation sub-layers: a = 128 mod 256 (H1), a = 256 mod 512 (H2), and 512 | a (H3).

Unconditionally proved in main:
1. Formal Lucas primality certificates for the F_7 factor 59649589127497217 and the F_8
   factor 1238926361552897, together with 59649589127497217 | 2^128 + 1 and
   1238926361552897 | 2^256 + 1.
2. When a = 128 mod 256, 59649589127497217 divides 2^a + 1 and is forced into the kernel S
   (since 3 | 59649589127497217 + 1 collides with simple 5), giving 59649589127497217^2 | n.
3. When a = 256 mod 512, 1238926361552897 divides 2^a + 1 and is forced into the kernel S
   (since 3 | 1238926361552897 + 1 collides with simple 5), giving 1238926361552897^2 | n,
   and 2^8 | a yields 512 | r - 1.
4. When 512 | a, 2^9 | a yields 1024 | r - 1 and 48 <= a forces 512 <= a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 hiding H1 H2 H3 main

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]
    reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 =
          ((18533742246 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 =
          ((17436423204 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 =
          ((4318986892 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 =
          ((16378712013 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]
    reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 =
          ((116503103764642 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 =
          ((10593569056013 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 =
          ((12829831376547 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 =
          ((65489195555553 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]
    reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 =
          ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 =
          ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]
    reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]
    reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 =
          ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 =
          ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 =
          ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem square_residue {a b r z j : ℕ} (h : 2 ^ j ≡ a [MOD z])
    (hj : j + j = b) (hr : a * a ≡ r [MOD z]) : 2 ^ b ≡ r [MOD z] := by
  subst b
  rw [pow_add]
  exact (h.mul h).trans hr

theorem dvd_F7 : 59649589127497217 ∣ 2 ^ 128 + 1 :=
  Dvd.intro 5704689200685129054721 (by norm_num)

theorem dvd_F8 : 1238926361552897 ∣ 2 ^ 256 + 1 := by
  have h16 : 2 ^ 16 ≡ 65536 [MOD 1238926361552897] := by norm_num [Nat.ModEq]
  have h32 : 2 ^ 32 ≡ 4294967296 [MOD 1238926361552897] :=
    square_residue h16 rfl (by norm_num [Nat.ModEq])
  have h64 : 2 ^ 64 ≡ 369476548468183 [MOD 1238926361552897] :=
    square_residue h32 rfl (by norm_num [Nat.ModEq])
  have h128 : 2 ^ 128 ≡ 536649842807837 [MOD 1238926361552897] :=
    square_residue h64 rfl (by norm_num [Nat.ModEq])
  have h256 : 2 ^ 256 ≡ 1238926361552896 [MOD 1238926361552897] :=
    square_residue h128 rfl (by norm_num [Nat.ModEq])
  rw [Nat.ModEq] at h256
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h256])

theorem f7_f8_kernel {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h48 : 48 ≤ padicValNat 2 n) :
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 512 = 256 → 1238926361552897 ^ 2 ∣ n) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS h2
  obtain ⟨_, S5, S2, _, _, _, _, _⟩ := facts hP hK E
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by norm_num, h5, big_notMem hNb (by norm_num)⟩
  constructor
  · intro hm
    have hf7 : 59649589127497217 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 128 * (2 * (padicValNat 2 n / 256) + 1) := by omega
      have hodd := odd_mult (c := 128) (m := 2 * (padicValNat 2 n / 256) + 1)
        ⟨padicValNat 2 n / 256, rfl⟩
      rw [← e] at hodd
      exact dvd_F7.trans hodd
    have hs : 59649589127497217 ∈ S := by
      by_contra hN
      have hp := S5 59649589127497217 prime_59649589127497217 (by norm_num) hN hf7
      have heq := S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
        59649589127497217 hp 5 m5 (by norm_num) (by norm_num)
      exact absurd heq (by norm_num)
    exact ((hS 59649589127497217).mp hs).2.2
  · intro hm
    have hf8 : 1238926361552897 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 256 * (2 * (padicValNat 2 n / 512) + 1) := by omega
      have hodd := odd_mult (c := 256) (m := 2 * (padicValNat 2 n / 512) + 1)
        ⟨padicValNat 2 n / 512, rfl⟩
      rw [← e] at hodd
      exact dvd_F8.trans hodd
    have hs : 1238926361552897 ∈ S := by
      by_contra hN
      have hp := S5 1238926361552897 prime_1238926361552897 (by norm_num) hN hf8
      have heq := S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
        1238926361552897 hp 5 m5 (by norm_num) (by norm_num)
      exact absurd heq (by norm_num)
    exact ((hS 1238926361552897).mp hs).2.2

/-- Sub-layer a = 128 mod 256 forcing the certified F_7 prime 59649589127497217 into S. -/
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
    128 ∣ padicValNat 2 n →
    2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1 → 256 ∣ r - 1 →
    padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

/-- Sub-layer a = 256 mod 512 forcing 512 | r - 1 and the certified F_8 prime 1238926361552897 into S. -/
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
    128 ∣ padicValNat 2 n →
    2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1 → 256 ∣ r - 1 →
    padicValNat 2 n % 512 = 256 → 512 ∣ r - 1 → 1238926361552897 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

/-- Sub-layer 512 | a forcing 1024 | r - 1 and 512 <= a. -/
def H3 : Prop :=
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
    128 ∣ padicValNat 2 n →
    2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1 → 256 ∣ r - 1 →
    512 ∣ padicValNat 2 n → 1024 ∣ r - 1 → 512 ≤ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem dvd_256_of_dvd_128 {a : ℕ} (h128 : 128 ∣ a) (hm : a % 256 ≠ 128) : 256 ∣ a := by
  omega

theorem dvd_512_of_dvd_256 {a : ℕ} (h128 : 128 ∣ a) (hm1 : a % 256 ≠ 128) (hm2 : a % 512 ≠ 256) :
    512 ∣ a := by
  omega

theorem ge_512_of_dvd_512 {a : ℕ} (ha : 48 ≤ a) (h512 : 512 ∣ a) : 512 ≤ a := by
  obtain ⟨k, hk⟩ := h512
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  · have : 512 * 1 ≤ 512 * k := Nat.mul_le_mul_left 512 hkpos
    omega

/-- Combines the three valuation sub-layers into parent H3. -/
theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.H3 := by
  intro h1 h2 h3 r hrlt
  obtain ⟨A1, hA1⟩ := h1 r hrlt
  obtain ⟨A2, hA2⟩ := h2 r hrlt
  obtain ⟨A3, hA3⟩ := h3 r hrlt
  refine ⟨max A1 (max A2 A3), fun n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31
    hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256 => ?_⟩
  have hrp : r.Prime := ((hS r).mp hr).1
  have hrgt : 2 < r := lt_of_lt_of_le (by decide : 2 < 128) (hadm1 r hr).1
  obtain ⟨hF7, hF8⟩ := f7_f8_kernel hn hS hadm1 hadm2 h5 h48
  by_cases hm256 : padicValNat 2 n % 256 = 128
  · have hle : padicValNat 2 n ≤ A1 := hA1 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres
      h16 h64 h31 hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256
      hm256 (hF7 hm256)
    exact hle.trans (le_max_left _ _)
  · by_cases hm512 : padicValNat 2 n % 512 = 256
    · have h256 : 256 ∣ padicValNat 2 n := dvd_256_of_dvd_128 h128 hm256
      have hpow8 : 2 ^ 8 ∣ padicValNat 2 n := by
        simpa [show (2 : ℕ) ^ 8 = 256 from by norm_num] using h256
      have hr512 : 512 ∣ r - 1 := by
        have hord := direct_order_dvd hrp hrgt hpow8 hbase
        simpa [show (2 : ℕ) ^ (8 + 1) = 512 from by norm_num] using hord
      have hle : padicValNat 2 n ≤ A2 := hA2 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres
        h16 h64 h31 hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256
        hm512 hr512 (hF8 hm512)
      exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h512 : 512 ∣ padicValNat 2 n := dvd_512_of_dvd_256 h128 hm256 hm512
      have hpow9 : 2 ^ 9 ∣ padicValNat 2 n := by
        simpa [show (2 : ℕ) ^ 9 = 512 from by norm_num] using h512
      have hr1024 : 1024 ∣ r - 1 := by
        have hord := direct_order_dvd hrp hrgt hpow9 hbase
        simpa [show (2 : ℕ) ^ (9 + 1) = 1024 from by norm_num] using hord
      have ha512 : 512 ≤ padicValNat 2 n := ge_512_of_dvd_512 h48 h512
      have hle : padicValNat 2 n ≤ A3 := hA3 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres
        h16 h64 h31 hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256
        h512 hr1024 ha512
      exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1
