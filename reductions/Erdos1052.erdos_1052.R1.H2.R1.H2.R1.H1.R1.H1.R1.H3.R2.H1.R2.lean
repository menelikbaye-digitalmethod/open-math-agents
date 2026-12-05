import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2 (the base-two supplier
branch r | 2^a + 1 of the 223, 991, 1783 thick-kernel family with r in S below 250100 and
not 16384 | a) into three Fermat valuation layers: a = 16 mod 32 (H1), a = 64 mod 128 (H2),
and 128 | a (H3).

Unconditionally proved in main:
1. General Fermat-order 2-adic divisibility: for any odd prime r dividing 2^a + 1,
   2^(a.factorization 2 + 1) divides r - 1 (forcing 128 | r - 1 when a = 64 mod 128 and
   256 | r - 1 when 128 | a).
2. Singleton admissibility lower bound: every kernel prime z in S satisfies
   2101 * S.card + 6299 <= 4 * z.
3. Fermat factor kernel forcing:
   - When a = 16 mod 32, F_4 = 65537 divides 2^a + 1 and cannot be simple (11 | 65538 while
     11 does not divide n), forcing 65537^2 | n.
   - When a = 64 mod 128, F_6 = 274177 * 67280421310721 divides 2^a + 1, yielding 274177 | n,
     274177^2 | n or 137089^2 | n (since 5 | 137090 collides with simple 19), and
     67280421310721^2 | n (certified prime via Lucas primality, with 3 | 67280421310722
     colliding with simple 5).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main

-- H1: the a = 16 mod 32 Fermat-4 layer, forcing 65537^2 | n and 2101 * S.card + 6299 <= 4 * z.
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
    padicValNat 2 n ≤ A

-- H2: the a = 64 mod 128 Fermat-6 layer, forcing 128 | r - 1, 274177 | n,
-- 274177^2 | n or 137089^2 | n, and 67280421310721^2 | n.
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
    padicValNat 2 n ≤ A

-- H3: the 128 | a high-valuation layer, forcing 2^(v_2(a) + 1) | r - 1 and 256 | r - 1.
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
    padicValNat 2 n ≤ A

theorem fermat_order_dvd {r a : ℕ} (hrp : r.Prime) (hr2 : 2 < r) (hrd : r ∣ 2 ^ a + 1) :
    2 ^ (a.factorization 2 + 1) ∣ r - 1 :=
  direct_order_dvd hrp hr2 (Nat.ordProj_dvd a 2) hrd

theorem odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 =
          ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 =
          ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 =
          ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 =
          ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 =
          ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem kernel_lower_bound {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  intro z hz
  have h1le : ∀ w ∈ S, w ∉ ({z} : Finset ℕ) →
      (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw _
    have hwq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have h0le : ∀ w ∈ ({z} : Finset ℕ),
      (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    exact div_nonneg (by positivity) (by linarith)
  have hsub : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz) h0le h1le
  rw [Finset.prod_singleton] at hsub
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsub.trans hadm2
  have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ))).mp hle
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin

theorem fermat_layers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h48 : 48 ≤ padicValNat 2 n) :
    (padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 128 = 64 →
      274177 ∣ n ∧ (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) ∧ 67280421310721 ^ 2 ∣ n) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS h2
  obtain ⟨S1, S5, S2, _, _, _, _, _⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have h11 : ¬ 11 ∣ n := fun hd => by
    rcases hl 11 (by norm_num) hd (by norm_num) with e | e | e | e | e | e | e | e | e <;>
      exact absurd e (by norm_num)
  have h11P : 11 ∉ P := fun hx => h11 ((hmem 11).mp hx).2.2.1
  constructor
  · intro hm
    have hd : 65537 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 16 * (2 * (padicValNat 2 n / 32) + 1) := by omega
      have hodd := odd_mult (c := 16) (m := 2 * (padicValNat 2 n / 32) + 1)
        ⟨padicValNat 2 n / 32, rfl⟩
      rw [← e] at hodd
      have hf4 : (2 : ℕ) ^ 16 + 1 = 65537 := by norm_num
      rwa [hf4] at hodd
    have hs : 65537 ∈ S := by
      by_contra hN
      have hp := S5 65537 (by norm_num) (by norm_num) hN hd
      exact h11P (S1 11 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
        65537 hp (by norm_num))
    exact ((hS 65537).mp hs).2.2
  · intro hm
    have hf6_dvd : 2 ^ 64 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 64 * (2 * (padicValNat 2 n / 128) + 1) := by omega
      have hodd := odd_mult (c := 64) (m := 2 * (padicValNat 2 n / 128) + 1)
        ⟨padicValNat 2 n / 128, rfl⟩
      rwa [← e] at hodd
    have hf6_fac : (2 : ℕ) ^ 64 + 1 = 274177 * 67280421310721 := by norm_num
    have hd1 : 274177 ∣ 2 ^ padicValNat 2 n + 1 :=
      (Dvd.intro 67280421310721 hf6_fac.symm).trans hf6_dvd
    have hd2 : 67280421310721 ∣ 2 ^ padicValNat 2 n + 1 :=
      (Dvd.intro_left 274177 hf6_fac.symm).trans hf6_dvd
    have hdvd1 : 274177 ∣ n := by
      by_cases hs : 274177 ∈ S
      · exact (dvd_pow_self 274177 (by decide : 2 ≠ 0)).trans ((hS 274177).mp hs).2.2
      · exact ((hmem 274177).mp (S5 274177 (by norm_num) (by norm_num) hs hd1)).2.2.1
    have hsq1 : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n := by
      suffices hmem_or : 274177 ∈ S ∨ 137089 ∈ S from
        hmem_or.imp (fun hx => ((hS 274177).mp hx).2.2) (fun hx => ((hS 137089).mp hx).2.2)
      by_contra hN
      rw [not_or] at hN
      have hp1 := S5 274177 (by norm_num) (by norm_num) hN.1 hd1
      have hp2 := S1 137089 (by norm_num) (by norm_num) hN.2 274177 hp1 (by norm_num)
      have heq := S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
        137089 hp2 19 m19 (by norm_num) (by norm_num)
      exact absurd heq (by norm_num)
    have hsq2 : 67280421310721 ^ 2 ∣ n := by
      have hs2 : 67280421310721 ∈ S := by
        by_contra hN2
        have hp2 := S5 67280421310721 prime_67280421310721 (by norm_num) hN2 hd2
        have heq := S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
          67280421310721 hp2 5 m5 (by norm_num) (by norm_num)
        exact absurd heq (by norm_num)
      exact ((hS 67280421310721).mp hs2).2.2
    exact ⟨hdvd1, hsq1, hsq2⟩

theorem split_cases_16 {a : ℕ} (h16 : 16 ∣ a) (h64 : a % 64 ≠ 32) :
    a % 32 = 16 ∨ (a % 128 = 64 ∧ 2 ^ 6 ∣ a) ∨ 128 ∣ a := by
  have h1 : a % 32 = 16 ∨ (a % 128 = 64 ∧ 64 ∣ a) ∨ 128 ∣ a := by omega
  simpa [show (2 : ℕ) ^ 6 = 64 from by norm_num] using h1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.H1 := by
  intro h1 h2 h3 r hrlt
  obtain ⟨A1, hA1⟩ := h1 r hrlt
  obtain ⟨A2, hA2⟩ := h2 r hrlt
  obtain ⟨A3, hA3⟩ := h3 r hrlt
  refine ⟨max A1 (max A2 A3), fun n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31
    hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 => ?_⟩
  have hlb : ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := kernel_lower_bound hadm1 hadm2
  have hrp : r.Prime := ((hS r).mp hr).1
  have hrgt : 2 < r := lt_of_lt_of_le (by decide : 2 < 128) (hadm1 r hr).1
  obtain ⟨hF4, hF6⟩ := fermat_layers hn hS hadm1 hadm2 h5 h19 hl h48
  rcases split_cases_16 h16 h64 with hm32 | ⟨hm128, hpow6⟩ | h128
  · exact (hA1 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb hm32 (hF4 hm32)).trans
      (le_max_left _ _)
  · obtain ⟨hdvd1, hsq1, hsq2⟩ := hF6 hm128
    have hr128 : 128 ∣ r - 1 := by
      have hord := direct_order_dvd hrp hrgt hpow6 hbase
      simpa [show (2 : ℕ) ^ (6 + 1) = 128 from by norm_num] using hord
    exact (hA2 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb hm128 hr128 hdvd1 hsq1 hsq2).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hpow7 : 2 ^ 7 ∣ padicValNat 2 n := by
      simpa [show (2 : ℕ) ^ 7 = 128 from by norm_num] using h128
    have hr256 : 256 ∣ r - 1 := by
      have hord := direct_order_dvd hrp hrgt hpow7 hbase
      simpa [show (2 : ℕ) ^ (7 + 1) = 256 from by norm_num] using hord
    have hford : 2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1 :=
      fermat_order_dvd hrp hrgt hbase
    exact (hA3 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2
