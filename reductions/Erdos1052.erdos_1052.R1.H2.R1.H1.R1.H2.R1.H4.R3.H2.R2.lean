import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R2
-- Strengthens and splits H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3
-- (7 <= z < 2100, 5 | n, not (3 | 1 + z^e), a % 4 = 2 or (a % 8 = 4 and z = 17) or (a % 16 = 8 and z = 257)).
--
-- Proved unconditionally in main:
-- 1. z % 3 = 2 implies Even (n.factorization z) (from not (3 | 1 + z^e)).
-- 2. 3 | n (forced by 5 | n and 3 | 5 + 1).
-- 3. z != 7 (so 11 <= z): for z = 7 and a % 4 = 2, 5 is closed in P, and peeling
--    small 7-leaves with sharpened 13 -> 103 -> >= 823 and {31, 61, 127} gives <= 1.9959 < 2.
-- 4. 7 | n unconditionally across ALL three branches:
--    - a % 4 = 2: 5 is closed so beta(3) = 8/5; 7 not in P gives <= 1.9003 < 2 for all z >= 29
--      and <= 1.8643 < 2 for z in {11, 13, 17, 19, 23}.
--    - (a % 8 = 4 and z = 17) or (a % 16 = 8 and z = 257): sharpening 5 -> 19 -> 37 -> 73 -> >= 1459
--      gives 7 not in P => <= 1.9799 < 2 (z = 17) and <= 1.8895 < 2 (z = 257).
-- 5. In the a % 4 = 2 branch, if not (13 | n) then z < 211 (killing all 211 <= z < 2100
--    uniformly via 7 -> >= 223 and the rational telescoping z-leaf bound, <= 1.9906 < 2).
-- Splits into 3 disjoint subcases:
--   H1: a % 4 = 2, 11 <= z < 2100, {3, 5, 7, 13} | n
--   H2: a % 4 = 2, 11 <= z < 211, not (13 | n), {3, 5, 7} | n
--   H3: (a % 8 = 4 and z = 17) or (a % 16 = 8 and z = 257), Even (n.factorization z), {3, 5, 7} | n

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- H1: a % 4 = 2, 11 <= z < 2100, {3, 5, 7, 13} | n, z % 3 = 2 -> Even e.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1 + z ^ n.factorization z →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n ≤ A

-- H2: a % 4 = 2, 11 <= z < 211, not (13 | n), {3, 5, 7} | n, z % 3 = 2 -> Even e.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 211 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1 + z ^ n.factorization z →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    padicValNat 2 n ≤ A

-- H3: (a % 8 = 4 and z = 17) or (a % 16 = 8 and z = 257), Even e, {3, 5, 7} | n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    ((padicValNat 2 n % 8 = 4 ∧ z = 17) ∨ (padicValNat 2 n % 16 = 8 ∧ z = 257)) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    Even (n.factorization z) → ¬ 3 ∣ 1 + z ^ n.factorization z →
    3 ∣ n → 5 ∣ n → 7 ∣ n →
    padicValNat 2 n ≤ A

-- Section 1. Basic helpers and pure-rational telescoping z-leaf bounds.

theorem one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_subset_one_le {α : Type*} [DecidableEq α] {S T : Finset α} {f : α → ℚ}
    (hST : S ⊆ T) (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have hsd : 1 ≤ ∏ x ∈ T \ S, f x :=
    one_le_prod_rat (T \ S) f fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg h0
  nlinarith

theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

theorem close_17 {m : ℕ} {KK R : ℚ} (hm : 17 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 17) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 17 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 17) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

theorem even_of_mod3_two_not_dvd {z e : ℕ} (hz3 : z % 3 = 2) (hnd : ¬ 3 ∣ 1 + z ^ e) :
    Even e := by
  by_contra ho
  have hodd : Odd e := Nat.not_even_iff_odd.mp ho
  have h1 : z + 1 ∣ z ^ e + 1 := by simpa using hodd.nat_add_dvd_pow_add_pow z 1
  have h1' : z + 1 ∣ 1 + z ^ e := by rwa [add_comm (z ^ e) 1] at h1
  have h2 : 3 ∣ z + 1 := by omega
  exact hnd (h2.trans h1')

theorem prod_range_two_pow (K : ℕ) : ∀ (M : ℚ), 3 ≤ M →
    ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * M) / ((2 : ℚ) ^ k * M - 1) ≤ M / (M - 2) := by
  induction K with
  | zero =>
    intro M hM
    simp only [Finset.prod_range_zero]
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ K ih =>
    intro M hM
    rw [Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    have hstep : ∏ k ∈ Finset.range K, ((2 : ℚ) ^ (k + 1) * M) / ((2 : ℚ) ^ (k + 1) * M - 1) =
        ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1) := by
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [hstep]
    have hih := ih (2 * M) (by linarith)
    have h1 : (2 * M) / (2 * M - 2) = M / (M - 1) := by field_simp
    rw [h1] at hih
    have hmul : (∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1)) *
        (M / (M - 1)) ≤ (M / (M - 1)) * (M / (M - 1)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hsq : (M / (M - 1)) * (M / (M - 1)) ≤ M / (M - 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    exact hmul.trans hsq

theorem prod_range_pow_bound (J : ℕ) {z : ℚ} (hz : 7 ≤ z) : ∀ (M : ℚ), 7 ≤ M →
    ∏ j ∈ Finset.range J, (z ^ j * M) / (z ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM
    simp only [Finset.prod_range_zero]
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    have hstep : ∏ j ∈ Finset.range J, (z ^ (j + 1) * M) / (z ^ (j + 1) * M - 2) =
        ∏ j ∈ Finset.range J, (z ^ j * (z * M)) / (z ^ j * (z * M) - 2) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hstep]
    have hih := ih (z * M) (by nlinarith)
    have hmul : (∏ j ∈ Finset.range J, (z ^ j * (z * M)) / (z ^ j * (z * M) - 2)) *
        (M / (M - 2)) ≤ ((z * M) / (z * M - 3)) * (M / (M - 2)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hstep2 : ((z * M) / (z * M - 3)) * (M / (M - 2)) ≤ M / (M - 3) := by
      have hzM : 49 ≤ z * M := by nlinarith
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      have hdiff : M * ((z * M - 3) * (M - 2)) - z * M * M * (M - 3) =
          (z - 3) * M * M + 6 * M := by ring
      have hpos : 0 ≤ (z - 3) * M * M + 6 * M := by
        nlinarith [mul_nonneg (show 0 ≤ z - 3 by linarith) (sq_nonneg M)]
      linarith
    exact hmul.trans hstep2

theorem one_le_div_sub_one {X : ℚ} (hX : 2 ≤ X) : 1 ≤ X / (X - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem B_eq_half_ratio {q X : ℕ} (hX : 2 ≤ X) (heq : q + 1 = 2 * X) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) = (X : ℚ) / ((X : ℚ) - 1) := by
  have hq : (q : ℚ) = 2 * (X : ℚ) - 1 := by
    have : (q : ℚ) + 1 = 2 * (X : ℚ) := by exact_mod_cast heq
    linarith
  have hX2 : (2 : ℚ) ≤ X := by exact_mod_cast hX
  rw [hq]
  field_simp [show (2 * (X : ℚ) - 1 - 1) ≠ 0 by linarith, show ((X : ℚ) - 1) ≠ 0 by linarith]
  ring

theorem zleaf_box_bound {z k0 j0 : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hk0 : 1 ≤ k0) (hj0 : 1 ≤ j0)
    (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, k0 ≤ k ∧ j0 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) / ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 - 3) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact z.Prime := ⟨hz⟩
  let key : ℕ → ℕ × ℕ := fun q => (padicValNat 2 (q + 1) - k0, padicValNat z (q + 1) - j0)
  have hkey_prop : ∀ q ∈ S,
      q + 1 = 2 ^ (key q).1 * 2 ^ k0 * ((z ^ (key q).2) * z ^ j0) := by
    intro q hq
    obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    have hvz : padicValNat z (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
          omega), zero_add, padicValNat.prime_pow]
    simp only [key, hv2, hvz]
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hk, Nat.sub_add_cancel hj, hkj]
  let f : ℕ × ℕ → ℚ := fun ab =>
    ((2 : ℚ) ^ ab.1 * ((z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0))) /
      ((2 : ℚ) ^ ab.1 * ((z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0)) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q).1 * (z ^ (key q).2 * (2 ^ (k0 - 1) * z ^ j0))
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q).1 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ z ^ (key q).2 := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h4 : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      have h34 : 7 ≤ 2 ^ (k0 - 1) * z ^ j0 := by nlinarith
      have h234 : 7 ≤ z ^ (key q).2 * (2 ^ (k0 - 1) * z ^ j0) := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]
    simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1
    have h2 := hkey_prop q2 hq2
    rw [heq] at h1; omega
  set K : ℕ := S.sup (fun q => (key q).1) + 1
  set J : ℕ := S.sup (fun q => (key q).2) + 1
  have himg_sub : S.image key ⊆ Finset.range K ×ˢ Finset.range J := by
    intro ab hab
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hab
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).1) hqS)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).2) hqS)
  have hf_ge1 : ∀ ab ∈ Finset.range K ×ˢ Finset.range J, 1 ≤ f ab := by
    intro ab _
    refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ ab.1 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (z : ℚ) ^ ab.2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
    have h3 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h4 : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
      have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    have h34 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by nlinarith
    have h234 : (7 : ℚ) ≤ (z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ ab ∈ S.image key, f ab := (Finset.prod_image hinj).symm
  have h2 : ∏ ab ∈ S.image key, f ab ≤ ∏ ab ∈ Finset.range K ×ˢ Finset.range J, f ab :=
    prod_subset_one_le himg_sub (fun ab hab => zero_le_one.trans (hf_ge1 ab (himg_sub hab))) hf_ge1
  rw [Finset.prod_product_right] at h2
  have h3 : ∏ b ∈ Finset.range J, ∏ a ∈ Finset.range K, f (a, b) ≤
      ∏ b ∈ Finset.range J,
        ((z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0)) /
          ((z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) - 2) := by
    refine Finset.prod_le_prod (fun b hb => Finset.prod_nonneg fun a ha => ?_) fun b _ => ?_
    · exact zero_le_one.trans (hf_ge1 (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
    · have hM3 : (3 : ℚ) ≤ (z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) := by
        have hb : (1 : ℚ) ≤ (z : ℚ) ^ b := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
        have hk : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
        have hj : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
          have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
          exact_mod_cast this
        have hkj : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by nlinarith
        nlinarith
      exact prod_range_two_pow K _ hM3
  have hM7 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by
    have hk : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have hj : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
      have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    nlinarith
  have h4 := prod_range_pow_bound J (z := (z : ℚ)) (by exact_mod_cast hz7) _ hM7
  exact hle_f.trans (h1.le.trans (h2.trans (h3.trans h4)))

theorem zleaf_fixed_j_bound {z k0 j : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hk0 : 1 ≤ k0) (hj : 1 ≤ j)
    (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k, k0 ≤ k ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j) / ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j - 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - k0
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q) * 2 ^ k0 * z ^ j := by
    intro q hq
    obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    simp only [key, hv2]
    rw [← pow_add, Nat.sub_add_cancel hk, hkj]
  let f : ℕ → ℚ := fun a =>
    ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j)) /
      ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q) * (2 ^ (k0 - 1) * z ^ j)
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      have h23 : 7 ≤ 2 ^ (k0 - 1) * z ^ j := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]
    simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1
    have h2 := hkey_prop q2 hq2
    rw [heq] at h1; omega
  set K : ℕ := S.sup key + 1
  have himg_sub : S.image key ⊆ Finset.range K := by
    intro a ha
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hqS))
  have hf_ge1 : ∀ a ∈ Finset.range K, 1 ≤ f a := by
    intro a _
    refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
      have : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    have h23 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ a ∈ S.image key, f a := (Finset.prod_image hinj).symm
  have h2 : ∏ a ∈ S.image key, f a ≤ ∏ a ∈ Finset.range K, f a :=
    prod_subset_one_le himg_sub (fun a ha => zero_le_one.trans (hf_ge1 a (himg_sub ha))) hf_ge1
  have hM3 : (3 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j := by
    have h2' : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
      have : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    nlinarith
  exact hle_f.trans (h1.le.trans (h2.trans (prod_range_two_pow K _ hM3)))

theorem zleaf_peel_bound {z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (S : Finset ℕ) (β : ℕ → ℚ) (M_small : ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hsmall : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤ M_small)
    (hM_nonneg : 0 ≤ M_small) :
    ∏ q ∈ S, β q ≤ M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3))) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact z.Prime := ⟨hz⟩
  have hv_pair : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat z (q + 1) ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * z ^ padicValNat z (q + 1) := by
    intro q hq
    obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    have hvz : padicValNat z (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
          omega), zero_add, padicValNat.prime_pow]
    exact ⟨hv2 ▸ hk, hvz ▸ hj, by rwa [hv2, hvz]⟩
  set S_j1 := S.filter (fun q => padicValNat z (q + 1) = 1)
  set S_j2 := S.filter (fun q => ¬ padicValNat z (q + 1) = 1)
  have hsplit1 : ∏ q ∈ S, β q = (∏ q ∈ S_j1, β q) * (∏ q ∈ S_j2, β q) :=
    (Finset.prod_filter_mul_prod_filter_not S _ β).symm
  set S_lo := S_j1.filter (fun q => padicValNat 2 (q + 1) ≤ 4)
  set S_hi := S_j1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 4)
  have hsplit2 : ∏ q ∈ S_j1, β q = (∏ q ∈ S_lo, β q) * (∏ q ∈ S_hi, β q) :=
    (Finset.prod_filter_mul_prod_filter_not S_j1 _ β).symm
  have hlo_eq : S_lo = S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) := by
    ext q; simp only [S_lo, S_j1, Finset.mem_filter]; tauto
  have hlo : ∏ q ∈ S_lo, β q ≤ M_small := hlo_eq ▸ hsmall
  have hhi : ∏ q ∈ S_hi, β q ≤ (16 * (z : ℚ)) / (16 * (z : ℚ) - 2) := by
    have h := zleaf_fixed_j_bound hz hz7 (k0 := 5) (j := 1) (by norm_num) (by norm_num) S_hi β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_filter.mp h1.1
        obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
        refine ⟨padicValNat 2 (q + 1), by omega, ?_⟩
        rw [h2.2] at hkj; exact hkj)
    simpa [show ((2 : ℚ) ^ (5 - 1)) = 16 by norm_num] using h
  have hj2 : ∏ q ∈ S_j2, β q ≤ ((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3) := by
    have h := zleaf_box_bound hz hz7 (k0 := 1) (j0 := 2) (by norm_num) (by norm_num) S_j2 β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq
        obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h1.1
        exact ⟨padicValNat 2 (q + 1), padicValNat z (q + 1), hk1, by omega, hkj⟩)
    simpa using h
  have hz7q : (7 : ℚ) ≤ z := by exact_mod_cast hz7
  have h2_nn : 0 ≤ ∏ q ∈ S_hi, β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have h3_nn : 0 ≤ ∏ q ∈ S_j2, β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1
  have hhi_nn : 0 ≤ (16 * (z : ℚ)) / (16 * (z : ℚ) - 2) := div_nonneg (by linarith) (by linarith)
  have hprod1 : (∏ q ∈ S_lo, β q) * (∏ q ∈ S_hi, β q) ≤ M_small * ((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) :=
    mul_le_mul hlo hhi h2_nn hM_nonneg
  have hprod2 := mul_le_mul hprod1 hj2 h3_nn (mul_nonneg hM_nonneg hhi_nn)
  rw [hsplit1, hsplit2]
  linarith

-- Section 2. Kept-parent lemmas.

theorem nx5_no3 {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 19 ∨ 79 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx19_no3 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx37_no3 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 73 ∨ 739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx73_no37 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    1459 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx13_z7 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 103 ∨ 181 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx103_no35 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    823 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx31_no35 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 61 ∨ 433 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx61_no35 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    487 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx127_no35 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    1777 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx7_no13 {p : ℕ} (hp : p.Prime) (h13p : p ≠ 13) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 49 ∣ p + 1) : 223 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 32 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h13 (by decide)) | (exact h49 (by decide))

-- Section 3. Core elimination theorems.

-- Helper: derive z-leaf factorization form q + 1 = 2^k * z^j (k >= 1, j >= 1).
theorem zleaf_form {z : ℕ} {P L : Finset ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hLP : L ⊆ P)
    (hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z) :
    ∀ q ∈ L.filter (fun x => z ∣ x + 1), ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
  intro q hq
  obtain ⟨hqL, hqz⟩ := Finset.mem_filter.mp hq
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := z) (by omega)
    (hleafz q hqL)
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hodd : Odd q := (hP q (hLP hqL)).1.odd_of_ne_two (hP q (hLP hqL)).2
    have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
    rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at hzo
    rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    have hzd : z ∣ 2 ^ k := hkj ▸ hqz
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hzd)
    omega
  exact ⟨k, j, hk1, hj1, hkj⟩

-- Kill z = 7 in the a % 4 = 2 branch (5 is closed in P).
theorem kill_z7_amod4 {m e : ℕ} {P : Finset ℕ} (he : 2 ≤ e) (hm : 17 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h7P : 7 ∉ P)
    (E : (2 ^ m + 1) * (1 + 7 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 7 ^ e * ∏ p ∈ P, p)
    (h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1) : False := by
  have hz : Nat.Prime 7 := by norm_num
  have hK0 : 0 < 7 ^ e := by positivity
  have hKK : (((1 + 7 ^ e : ℕ) : ℚ) / ((7 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (7 : ℚ) ^ 2 := by
    have hle : (7 : ℚ) ^ 2 ≤ (7 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    have hdiv : 1 / (7 : ℚ) ^ e ≤ 1 / (7 : ℚ) ^ 2 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 7 ^ e : ℕ) : ℚ) / ((7 ^ e : ℕ) : ℚ)) = 1 + 1 / (7 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  let b103 : ℚ := (104 / 103) * (824 / 822)
  let b13 : ℚ := (14 / 13) * b103
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5
    else if x = 5 then 6 / 5
    else if x = 13 then b13
    else if x = 103 then b103
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 127 then b127
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp only [β]; norm_num
    by_cases e13 : p = 13; · subst e13; simp only [β]; norm_num [b13, b103]
    by_cases e103 : p = 103; · subst e103; simp only [β]; norm_num [b103]
    by_cases e31 : p = 31; · subst e31; simp only [β]; norm_num [b31, b61]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    simp only [β, if_neg e3, if_neg e5, if_neg e13, if_neg e103, if_neg e31, if_neg e61, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({7} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    have h5p := h5cl p hp
    have hcases : c = 3 ∨ c = 5 ∨ c = 13 ∨ c = 103 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 3 = 8 / 5 by simp [β], h3u p hp hd, show β 5 = 6 / 5 by simp [β]]; norm_num
    · exact absurd hd h5p
    · rw [show β 13 = b13 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      rcases nx13_z7 hpp hd h3p h5p with rfl | hfar
      · rw [show β 103 = b103 by simp [β]]; norm_num [b13, b103]
      · exact far_step (c := 13) (N := 181) (by norm_num) hfar hwp (by norm_num [b13, b103])
    · rw [show β 103 = b103 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      exact far_step (c := 103) (N := 823) (by norm_num) (nx103_no35 hpp hd h3p h5p) hwp (by norm_num [b103])
    · rw [show β 31 = b31 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_no35 hpp hd h3p h5p) hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleaf7 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 7 := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  let β' : ℕ → ℚ := fun x => if x = 7 then 1 else β x
  have hM : ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β x ≤ ((8 / 5) * b31 * b127) * (2048 / 2047) := by
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx7 : x ≠ 7 := fun he => h7P (he ▸ hLP (Finset.mem_filter.mp hx).1)
      simp [β', hx7]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 7 ∣ x + 1))
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn7⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn7 (hleaf7 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1
        have hx7 : x ≠ 7 := fun he => h7P (he ▸ hLP hxL)
        simp only [β', if_neg hx7]
        exact ⟨hpos x hxL, (hBd x (hLP hxL)).2⟩)
      (by simp only [β', β]; norm_num [b31, b61, b127])
    rw [show β' 3 = 8 / 5 by simp [β', β], show β' 7 = 1 by simp [β'],
      show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]] at h
    linarith
  set S := L.filter (fun x => 7 ∣ x + 1)
  have hSform := zleaf_form hz (by norm_num) hP hLP hleaf7
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 7) := ⟨hz⟩
  have hv_pair : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat 7 (q + 1) ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * 7 ^ padicValNat 7 (q + 1) := by
    intro q hq
    obtain ⟨k, j, hk, hj, hkj⟩ := hSform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega),
        add_zero]
    have hv7 : padicValNat 7 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
        zero_add, padicValNat.prime_pow]
    exact ⟨hv2 ▸ hk, hv7 ▸ hj, by rwa [hv2, hv7]⟩
  -- Split S into j = 1, j = 2, and j >= 3.
  set S1 := S.filter (fun q => padicValNat 7 (q + 1) = 1)
  set S23 := S.filter (fun q => ¬ padicValNat 7 (q + 1) = 1)
  set S2 := S23.filter (fun q => padicValNat 7 (q + 1) = 2)
  set S3 := S23.filter (fun q => ¬ padicValNat 7 (q + 1) = 2)
  have hS1 : ∏ q ∈ S1, β q ≤ (b13 * (224 / 222)) * (448 / 446) := by
    set S1_lo := S1.filter (fun q => padicValNat 2 (q + 1) ≤ 6)
    set S1_hi := S1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 6)
    have hlo_sub : S1_lo ⊆ {13, 223} := by
      intro q hq
      have h1 := Finset.mem_filter.mp hq
      have h2 := Finset.mem_filter.mp h1.1
      have hqP := hLP (Finset.mem_filter.mp h2.1).1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h2.1
      rw [h2.2, pow_one] at hkj
      set k := padicValNat 2 (q + 1)
      have hk6 : k ≤ 6 := h1.2
      have hqp := (hP q hqP).1
      have hq_val : q = 2 ^ k * 7 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
    have hlo : ∏ q ∈ S1_lo, β q ≤ b13 * (224 / 222) := by
      have h1 := prod_subset_one_le hlo_sub
        (fun q hq => (hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
        (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                        rcases hq with rfl | rfl <;> (simp only [β]; norm_num [b13, b103]))
      have h2 : ∏ q ∈ ({13, 223} : Finset ℕ), β q = b13 * (224 / 222) := by
        rw [Finset.prod_pair (by norm_num)]; simp only [β]; norm_num [b13, b103]
      linarith
    have hhi : ∏ q ∈ S1_hi, β q ≤ 448 / 446 := by
      have h := zleaf_fixed_j_bound hz (by norm_num) (k0 := 7) (j := 1) (by norm_num) (by norm_num) S1_hi β
        (fun q hq => hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq
          have h2 := Finset.mem_filter.mp h1.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun q => padicValNat 2 (q + 1) ≤ 6) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
      (by norm_num [b13, b103])
  have hS2 : ∏ q ∈ S2, β q ≤ (98 / 96) * (196 / 194) := by
    set S2_lo := S2.filter (fun q => padicValNat 2 (q + 1) ≤ 2)
    set S2_hi := S2.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 2)
    have hlo_sub : S2_lo ⊆ {97} := by
      intro q hq
      have h1 := Finset.mem_filter.mp hq
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1
      have hqP := hLP (Finset.mem_filter.mp h3.1).1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h3.1
      rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1)
      have hk2 : k ≤ 2 := h1.2
      have hqp := (hP q hqP).1
      have hq_val : q = 2 ^ k * 49 - 1 := by omega
      simp only [Finset.mem_singleton]
      rw [hq_val] at hqp ⊢
      interval_cases k <;> first | rfl | (norm_num at hqp; done)
    have hlo : ∏ q ∈ S2_lo, β q ≤ 98 / 96 := by
      have h1 := prod_subset_one_le hlo_sub
        (fun q hq => (hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)
        (fun q hq => by simp at hq; subst hq; simp only [β]; norm_num)
      have h2 : ∏ q ∈ ({97} : Finset ℕ), β q = 98 / 96 := by simp only [Finset.prod_singleton, β]; norm_num
      linarith
    have hhi : ∏ q ∈ S2_hi, β q ≤ 196 / 194 := by
      have h := zleaf_fixed_j_bound hz (by norm_num) (k0 := 3) (j := 2) (by norm_num) (by norm_num) S2_hi β
        (fun q hq => hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h3.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S2 (fun q => padicValNat 2 (q + 1) ≤ 2) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)
      (by norm_num)
  have hS3 : ∏ q ∈ S3, β q ≤ 343 / 340 := by
    have h := zleaf_box_bound hz (by norm_num) (k0 := 1) (j0 := 3) (by norm_num) (by norm_num) S3 β
      (fun q hq => hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_filter.mp h1.1
        obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h2.1
        exact ⟨padicValNat 2 (q + 1), padicValNat 7 (q + 1), hk1, by omega, hkj⟩)
    exact h.trans (by norm_num)
  have hS23 : ∏ q ∈ S23, β q ≤ ((98 / 96) * (196 / 194)) * (343 / 340) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S23 (fun q => padicValNat 7 (q + 1) = 2) β]
    exact mul_le_mul hS2 hS3
      (Finset.prod_nonneg fun q hq => (hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
      (by norm_num)
  have hZ : ∏ q ∈ S, β q ≤ ((b13 * (224 / 222)) * (448 / 446)) * (((98 / 96) * (196 / 194)) * (343 / 340)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat 7 (q + 1) = 1) β]
    exact mul_le_mul hS1 hS23
      (Finset.prod_nonneg fun q hq => (hβS q (Finset.mem_filter.mp hq).1).1)
      (by norm_num [b13, b103])
  have hX : ∏ x ∈ L, β x ≤ (((8 / 5) * b31 * b127) * (2048 / 2047)) *
      (((b13 * (224 / 222)) * (448 / 446)) * (((98 / 96) * (196 / 194)) * (343 / 340))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 7 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1) (by norm_num [b31, b61, b127])
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (7 : ℚ) ^ 2) * ∏ x ∈ L, β x := by
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    exact hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
  exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by norm_num) (by norm_num [b13, b103, b31, b61, b127]) (by norm_num [b13, b103, b31, b61, b127])

-- Kill 7 not in P in the a % 4 = 2 branch (11 <= z, 5 closed).
theorem kill_no7_amod4 {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz11 : 11 ≤ z) (he : 2 ≤ e)
    (hm : 17 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h7P : 7 ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1) : False := by
  have hz7 : 7 ≤ z := by omega
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  have hKK : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (z : ℚ) ^ 2 := by
    have hle : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) he
    have hdiv : 1 / (z : ℚ) ^ e ≤ 1 / (z : ℚ) ^ 2 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) = 1 + 1 / (z : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5
    else if x = 5 then 6 / 5
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 127 then b127
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp only [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp only [β]; norm_num [b31, b61]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    simp only [β, if_neg e3, if_neg e5, if_neg e31, if_neg e61, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h5p := h5cl p hp
    have hcases : c = 3 ∨ c = 5 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5])
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [show β 3 = 8 / 5 by simp [β], h3u p hp hd, show β 5 = 6 / 5 by simp [β]]; norm_num
    · exact absurd hd h5p
    · rw [show β 31 = b31 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_no35 hpp hd h3p h5p) hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  let β' : ℕ → ℚ := fun x => if x = 7 then 1 else β x
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤ ((8 / 5) * b31 * b127) * (2048 / 2047) := by
    have hEq : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx7 : x ≠ 7 := fun he => h7P (he ▸ hLP (Finset.mem_filter.mp hx).1)
      simp [β', hx7]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ z ∣ x + 1))
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hnz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnz (hleafz x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1
        have hx7 : x ≠ 7 := fun he => h7P (he ▸ hLP hxL)
        simp only [β', if_neg hx7]
        exact ⟨hpos x hxL, (hBd x (hLP hxL)).2⟩)
      (by simp only [β', β]; norm_num [b31, b61, b127])
    rw [show β' 3 = 8 / 5 by simp [β', β], show β' 7 = 1 by simp [β'],
      show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]] at h
    linarith
  set S := L.filter (fun x => z ∣ x + 1)
  have hSform := zleaf_form hz hz7 hP hLP hleafz
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (z : ℚ) ^ 2) * ∏ x ∈ L, β x := by
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    exact hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
  by_cases hz29 : 29 ≤ z
  · have hZ0 := zleaf_box_bound hz hz7 (k0 := 1) (j0 := 1) (by norm_num) (by norm_num) S β hβS hSform
    have hZ : ∏ q ∈ S, β q ≤ 29 / 26 := by
      have h1 : ((2 : ℚ) ^ (1 - 1) * (z : ℚ) ^ 1) / ((2 : ℚ) ^ (1 - 1) * (z : ℚ) ^ 1 - 3) =
          (z : ℚ) / ((z : ℚ) - 3) := by simp
      rw [h1] at hZ0
      have hz29q : (29 : ℚ) ≤ z := by exact_mod_cast hz29
      exact hZ0.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have hK29 : 1 + 1 / (z : ℚ) ^ 2 ≤ 1 + 1 / (29 : ℚ) ^ 2 := by
      have hz29q : (29 : ℚ) ≤ z := by exact_mod_cast hz29
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 29 ^ 2) (show (29 : ℚ) ^ 2 ≤ z ^ 2 by nlinarith)
      linarith
    have hX : ∏ x ∈ L, β x ≤ (((8 / 5) * b31 * b127) * (2048 / 2047)) * (29 / 26) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1) (by norm_num [b31, b61, b127])
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    have ha := mul_le_mul_of_nonneg_left hK29 (by positivity : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m)
    have hmain2 := (hmain1.trans (mul_le_mul_of_nonneg_right ha hprod_nn)).trans
      (mul_le_mul_of_nonneg_left hX (by positivity))
    exact close_17 hm hmain2 (by norm_num) (by norm_num [b31, b61, b127]) (by norm_num [b31, b61, b127])
  · have hz_small : z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 := by
      have hzlt : z < 29 := by omega
      interval_cases z <;> first | (norm_num at hz; done) | omega
    have close_small : ∀ (A : Finset ℕ) (M_small : ℚ),
        (∀ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), q ∈ A) →
        (∀ q ∈ A, 1 ≤ β q) → ∏ q ∈ A, β q ≤ M_small → 0 ≤ M_small →
        (1 + 1 / (2 : ℚ) ^ 17) * (1 + 1 / (z : ℚ) ^ 2) *
          ((((8 / 5) * b31 * b127) * (2048 / 2047)) *
            (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3))))) < 2 →
        False := by
      intro A M_small hsub hA1 hprodA hMnn hnum
      have hZ := zleaf_peel_bound hz hz7 S β M_small hβS hSform
        ((prod_subset_one_le hsub (fun q hq => (hβS q (Finset.mem_filter.mp hq).1).1) hA1).trans hprodA) hMnn
      have hX : ∏ x ∈ L, β x ≤ (((8 / 5) * b31 * b127) * (2048 / 2047)) *
          (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
        exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1) (by norm_num [b31, b61, b127])
      have hz7q : (7 : ℚ) ≤ z := by exact_mod_cast hz7
      have hRnn : 0 ≤ (((8 / 5) * b31 * b127) * (2048 / 2047)) *
          (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)))) :=
        mul_nonneg (by norm_num [b31, b61, b127])
          (mul_nonneg hMnn (mul_nonneg (div_nonneg (by linarith) (by linarith))
            (div_nonneg (by positivity) (by nlinarith))))
      exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
        (by positivity) hRnn hnum
    have hsmall_k : ∀ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4),
        ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ q = 2 ^ k * z - 1 := by
      intro q hq
      obtain ⟨hqS, hvz, hv2⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hqS
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI : Fact z.Prime := ⟨hz⟩
      have hk_eq : k = padicValNat 2 (q + 1) := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega),
          add_zero]
      have hj_eq : j = padicValNat z (q + 1) := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity),
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
          zero_add, padicValNat.prime_pow]
      have hj1' : j = 1 := by omega
      rw [hj1', pow_one] at hkj
      exact ⟨k, hk1, by omega, by omega⟩
    have hq_no35 : ∀ q ∈ S, ¬ 3 ∣ q + 1 ∧ ¬ 5 ∣ q + 1 := by
      intro q hq
      have hqL := (Finset.mem_filter.mp hq).1
      exact ⟨fun hd => by have := hleafz q hqL 3 Nat.prime_three (by norm_num) hd; omega,
        fun hd => by have := hleafz q hqL 5 Nat.prime_five (by norm_num) hd; omega⟩
    rcases hz_small with rfl | rfl | rfl | rfl | rfl
    · refine close_small {43} (44 / 42) ?_ ?_ ?_ (by norm_num) (by norm_num [b31, b61, b127])
      · intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
        obtain ⟨h3q, h5q⟩ := hq_no35 q hqS
        obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
        simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
        interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
      · intro q hq; simp at hq; subst hq; simp only [β]; norm_num
      · simp only [Finset.prod_singleton, β]; norm_num
    · refine close_small {103} (104 / 102) ?_ ?_ ?_ (by norm_num) (by norm_num [b31, b61, b127])
      · intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
        obtain ⟨h3q, h5q⟩ := hq_no35 q hqS
        obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
        simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
        interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
      · intro q hq; simp at hq; subst hq; simp only [β]; norm_num
      · simp only [Finset.prod_singleton, β]; norm_num
    · refine close_small {67, 271} ((68 / 66) * (272 / 270)) ?_ ?_ ?_ (by norm_num) (by norm_num [b31, b61, b127])
      · intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
        obtain ⟨h3q, h5q⟩ := hq_no35 q hqS
        obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
        simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
        interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> (simp only [β]; norm_num)
      · rw [Finset.prod_pair (by norm_num)]; simp only [β]; norm_num
    · refine close_small {37, 151} ((38 / 36) * (152 / 150)) ?_ ?_ ?_ (by norm_num) (by norm_num [b31, b61, b127])
      · intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
        obtain ⟨h3q, h5q⟩ := hq_no35 q hqS
        obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
        simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
        interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> (simp only [β]; norm_num)
      · rw [Finset.prod_pair (by norm_num)]; simp only [β]; norm_num
    · refine close_small {367} (368 / 366) ?_ ?_ ?_ (by norm_num) (by norm_num [b31, b61, b127])
      · intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
        obtain ⟨h3q, h5q⟩ := hq_no35 q hqS
        obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
        simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
        interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
      · intro q hq; simp at hq; subst hq; simp only [β]; norm_num
      · simp only [Finset.prod_singleton, β]; norm_num

-- Kill 7 not in P when z in {17, 257} (5 open, unique source of 3).
theorem kill_no7_5open_17_257 {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz_pair : z = 17 ∨ z = 257)
    (he : 2 ≤ e) (hm : 17 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h7P : 7 ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (h7cl : ∀ p ∈ P, ¬ 7 ∣ p + 1) : False := by
  have hz7 : 7 ≤ z := by omega
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  have hKK : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (z : ℚ) ^ 2 := by
    have hle : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) he
    have hdiv : 1 / (z : ℚ) ^ e ≤ 1 / (z : ℚ) ^ 2 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) = 1 + 1 / (z : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  let b73 : ℚ := (74 / 73) * (1460 / 1458)
  let b37 : ℚ := (38 / 37) * b73
  let b19 : ℚ := (20 / 19) * b37
  let b5 : ℚ := (6 / 5) * b19
  let b3 : ℚ := (4 / 3) * b5
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then b3
    else if x = 5 then b5
    else if x = 19 then b19
    else if x = 37 then b37
    else if x = 73 then b73
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 127 then b127
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num [b3, b5, b19, b37, b73]
    by_cases e5 : p = 5; · subst e5; simp only [β]; norm_num [b5, b19, b37, b73]
    by_cases e19 : p = 19; · subst e19; simp only [β]; norm_num [b19, b37, b73]
    by_cases e37 : p = 37; · subst e37; simp only [β]; norm_num [b37, b73]
    by_cases e73 : p = 73; · subst e73; simp only [β]; norm_num [b73]
    by_cases e31 : p = 31; · subst e31; simp only [β]; norm_num [b31, b61]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    simp only [β, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e31, if_neg e61, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h7p := h7cl p hp
    have hcases : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 3 = b3 by simp [β], h3u p hp hd, show β 5 = b5 by simp [β]]; norm_num [b3, b5, b19, b37, b73]
    · rw [show β 5 = b5 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx5_no3 hpp hd h3p with rfl | hfar
      · rw [show β 19 = b19 by simp [β]]; norm_num [b5, b19, b37, b73]
      · exact far_step (c := 5) (N := 79) (by norm_num) hfar hwp (by norm_num [b5, b19, b37, b73])
    · rw [show β 19 = b19 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx19_no3 hpp hd h3p with rfl | hfar
      · rw [show β 37 = b37 by simp [β]]; norm_num [b19, b37, b73]
      · exact far_step (c := 19) (N := 151) (by norm_num) hfar hwp (by norm_num [b19, b37, b73])
    · rw [show β 37 = b37 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx37_no3 hpp hd h3p with rfl | hfar
      · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73]
      · exact far_step (c := 37) (N := 739) (by norm_num) hfar hwp (by norm_num [b37, b73])
    · rw [show β 73 = b73 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 73) (N := 1459) (by norm_num) (nx73_no37 hpp hd h3p h7p) hwp (by norm_num [b73])
    · rw [show β 31 = b31 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h5p : ¬ 5 ∣ p + 1 := fun h5d => by
        have := hmin 5 Nat.prime_five (by norm_num) (by simp; omega) h5d; omega
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h5p : ¬ 5 ∣ p + 1 := fun h5d => by
        have := hmin 5 Nat.prime_five (by norm_num) (by simp; omega) h5d; omega
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_no35 hpp hd h3p h5p) hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h5p : ¬ 5 ∣ p + 1 := fun h5d => by
        have := hmin 5 Nat.prime_five (by norm_num) (by simp; omega) h5d; omega
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  let β' : ℕ → ℚ := fun x => if x = 7 then 1 else β x
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤ (b3 * b31 * b127) * (2048 / 2047) := by
    have hEq : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx7 : x ≠ 7 := fun he => h7P (he ▸ hLP (Finset.mem_filter.mp hx).1)
      simp [β', hx7]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ z ∣ x + 1))
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hnz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnz (hleafz x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1
        have hx7 : x ≠ 7 := fun he => h7P (he ▸ hLP hxL)
        simp only [β', if_neg hx7]
        exact ⟨hpos x hxL, (hBd x (hLP hxL)).2⟩)
      (by simp only [β', β]; norm_num [b3, b5, b19, b37, b73, b31, b61, b127])
    rw [show β' 3 = b3 by simp [β', β], show β' 7 = 1 by simp [β'],
      show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]] at h
    linarith
  set S := L.filter (fun x => z ∣ x + 1)
  have hSform := zleaf_form hz hz7 hP hLP hleafz
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (z : ℚ) ^ 2) * ∏ x ∈ L, β x := by
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    exact hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
  rcases hz_pair with rfl | rfl
  · -- z = 17: peel j = 1, k <= 4 ({67, 271})
    have hsub : S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) ⊆ {67, 271} := by
      intro q hq
      obtain ⟨hqS, hv17, hv2⟩ := Finset.mem_filter.mp hq
      have hqL := (Finset.mem_filter.mp hqS).1
      have hqp := (hP q (hLP hqL)).1
      obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hqS
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI : Fact (Nat.Prime 17) := ⟨hz⟩
      have hk_eq : k = padicValNat 2 (q + 1) := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega),
          add_zero]
      have hj_eq : j = padicValNat 17 (q + 1) := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity),
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
          zero_add, padicValNat.prime_pow]
      have hk4 : k ≤ 4 := by omega
      have hj1' : j = 1 := by omega
      rw [hj1', pow_one] at hkj
      have hq_val : q = 2 ^ k * 17 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
    have hlo : ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤
        (68 / 66) * (272 / 270) := by
      have h1 := prod_subset_one_le hsub
        (fun q hq => (hβS q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                        rcases hq with rfl | rfl <;> (simp only [β]; norm_num))
      have h2 : ∏ q ∈ ({67, 271} : Finset ℕ), β q = (68 / 66) * (272 / 270) := by
        rw [Finset.prod_pair (by norm_num)]; simp only [β]; norm_num
      linarith
    have hZ := zleaf_peel_bound hz hz7 S β ((68 / 66) * (272 / 270)) hβS hSform hlo (by norm_num)
    have hX : ∏ x ∈ L, β x ≤ ((b3 * b31 * b127) * (2048 / 2047)) *
        (((68 / 66) * (272 / 270)) * (((16 * 17 : ℚ) / (16 * 17 - 2)) * ((17 ^ 2 : ℚ) / (17 ^ 2 - 3)))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 17 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1)
        (by norm_num [b3, b5, b19, b37, b73, b31, b61, b127])
    exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
      (by norm_num)
      (by norm_num [b3, b5, b19, b37, b73, b31, b61, b127])
      (by norm_num [b3, b5, b19, b37, b73, b31, b61, b127])
  · -- z = 257: direct box bound 257 / 254
    have hZ0 := zleaf_box_bound hz hz7 (k0 := 1) (j0 := 1) (by norm_num) (by norm_num) S β hβS hSform
    have hZ : ∏ q ∈ S, β q ≤ 257 / 254 := hZ0.trans (by norm_num)
    have hX : ∏ x ∈ L, β x ≤ ((b3 * b31 * b127) * (2048 / 2047)) * (257 / 254) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1)
        (by norm_num [b3, b5, b19, b37, b73, b31, b61, b127])
    exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
      (by norm_num)
      (by norm_num [b3, b5, b19, b37, b73, b31, b61, b127])
      (by norm_num [b3, b5, b19, b37, b73, b31, b61, b127])

-- Kill 211 <= z in the a % 4 = 2 branch when not (13 | n).
theorem kill_no13_amod4_ge211 {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz211 : 211 ≤ z)
    (he : 2 ≤ e) (hm : 17 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h13P : 13 ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1)
    (h13cl : ∀ p ∈ P, ¬ 13 ∣ p + 1) (h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1) : False := by
  have hz7 : 7 ≤ z := by omega
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  have hKK : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (211 : ℚ) ^ 2 := by
    have hz211q : (211 : ℚ) ≤ z := by exact_mod_cast hz211
    have hle1 : (211 : ℚ) ^ 2 ≤ (z : ℚ) ^ 2 := by nlinarith
    have hle2 : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he
    have hdiv : 1 / (z : ℚ) ^ e ≤ 1 / (211 : ℚ) ^ 2 := one_div_le_one_div_of_le (by norm_num) (hle1.trans hle2)
    have hsplit : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) = 1 + 1 / (z : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  let b7 : ℚ := (8 / 7) * (224 / 222)
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5
    else if x = 5 then 6 / 5
    else if x = 7 then b7
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 127 then b127
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp only [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp only [β]; norm_num [b7]
    by_cases e31 : p = 31; · subst e31; simp only [β]; norm_num [b31, b61]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h5p := h5cl p hp
    have hcases : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 3 = 8 / 5 by simp [β], h3u p hp hd, show β 5 = 6 / 5 by simp [β]]; norm_num
    · exact absurd hd h5p
    · rw [show β 7 = b7 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 7) (N := 223) (by norm_num)
        (nx7_no13 hpp (fun he => h13P (he ▸ hp)) hd h3p h5p (h13cl p hp) (h49cl p hp)) hwp (by norm_num [b7])
    · rw [show β 31 = b31 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_no35 hpp hd h3p h5p) hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤ ((8 / 5) * b7 * b31 * b127) * (2048 / 2047) := by
    have h := mersenne_bound β (L.filter (fun x => ¬ z ∣ x + 1))
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hnz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnz (hleafz x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩)
      (by simp only [β]; norm_num [b7, b31, b61, b127])
    rw [show β 3 = 8 / 5 by simp [β], show β 7 = b7 by simp [β],
      show β 31 = b31 by simp [β], show β 127 = b127 by simp [β]] at h
    linarith
  set S := L.filter (fun x => z ∣ x + 1)
  have hSform := zleaf_form hz hz7 hP hLP hleafz
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
  have hZ0 := zleaf_box_bound hz hz7 (k0 := 1) (j0 := 1) (by norm_num) (by norm_num) S β hβS hSform
  have hZ : ∏ q ∈ S, β q ≤ 211 / 208 := by
    have h1 : ((2 : ℚ) ^ (1 - 1) * (z : ℚ) ^ 1) / ((2 : ℚ) ^ (1 - 1) * (z : ℚ) ^ 1 - 3) =
        (z : ℚ) / ((z : ℚ) - 3) := by simp
    rw [h1] at hZ0
    have hz211q : (211 : ℚ) ≤ z := by exact_mod_cast hz211
    exact hZ0.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hX : ∏ x ∈ L, β x ≤ (((8 / 5) * b7 * b31 * b127) * (2048 / 2047)) * (211 / 208) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1) (by norm_num [b7, b31, b61, b127])
  have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
  exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by norm_num) (by norm_num [b7, b31, b61, b127]) (by norm_num [b7, b31, b61, b127])

-- Section 4. The step.

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max 16 (max A1 (max A2 A3)), fun n hn z hz hz7 hz2100 hs _ _ _ _ _ _ h20 h28 _ _ _ _ h5n h3z hcases => ?_⟩
  by_cases hm16 : padicValNat 2 n ≤ 16
  · exact hm16.trans (le_max_left _ _)
  have hm17 : 17 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs z).mpr rfl).2.2
  have hmem_P : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → (q ∈ P ↔ q ∣ n) := by
    intro q hq hq2 hqz
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun h => h.1.2.2.1, fun hd => ⟨⟨hq2, hq, hd, hn.2.ne'⟩, hqz⟩⟩
  have h5P : 5 ∈ P := (hmem_P 5 Nat.prime_five (by norm_num) (by omega)).mpr h5n
  obtain ⟨F1, _, F3, F4, _, F6, _, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) (by simp; omega) 5 h5P (by decide)
  have h3n : 3 ∣ n := (hmem_P 3 Nat.prime_three (by norm_num) (by omega)).mp h3P
  have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    F3 3 Nat.prime_three (by norm_num) (by simp; omega) p hp 5 h5P hd (by decide)
  have heven : z % 3 = 2 → Even (n.factorization z) := fun hz3 => even_of_mod3_two_not_dvd hz3 h3z
  rcases hcases with hmod4 | h17_257
  · -- Branch 1: a % 4 = 2 (so 5 | 2^a + 1 and 5 is closed in P).
    have h5dvd : 5 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h := one_add_pow_dvd_of_odd_mul (z := 2) (show padicValNat 2 n % (2 * 2) = 2 by omega)
      rwa [show 1 + 2 ^ 2 = 5 by norm_num, add_comm] at h
    have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := F4 5 Nat.prime_five (by norm_num) (by simp; omega) h5dvd
    have hzne7 : z ≠ 7 := by
      rintro rfl
      have h7P : 7 ∉ P := by simp [P]
      exact kill_z7_amod4 he2 hm17 hP h7P E h3u h5cl
    have hz11 : 11 ≤ z := by
      have : z ≠ 8 ∧ z ≠ 9 ∧ z ≠ 10 := by
        refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; norm_num at hz)
      omega
    have h7P : 7 ∈ P := by
      by_contra h7n
      exact kill_no7_amod4 hz hz11 he2 hm17 hP h7n E h3u h5cl
    have h7n : 7 ∣ n := (hmem_P 7 (by norm_num) (by norm_num) (by omega)).mp h7P
    by_cases h13n : 13 ∣ n
    · exact (h1 n hn z hz hz11 hz2100 hs heven h20 h28 hmod4 h3z h3n h5n h7n h13n).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hz211 : z < 211 := by
        by_contra hge
        have h13cl : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp hd =>
          h13n ((hmem_P 13 (by norm_num) (by norm_num) (by omega)).mp
            (F1 13 (by norm_num) (by norm_num) (by simp; omega) p hp hd))
        have h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1 := F6 7 (by norm_num) (by norm_num) (by simp; omega)
        have h13P : 13 ∉ P := fun h => h13n ((hmem_P 13 (by norm_num) (by norm_num) (by omega)).mp h)
        exact kill_no13_amod4_ge211 hz (by omega) he2 hm17 hP h13P E h3u h5cl h13cl h49cl
      exact (h2 n hn z hz hz11 hz211 hs heven h20 h28 hmod4 h3z h3n h5n h7n h13n).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · -- Branch 2: (a % 8 = 4 and z = 17) or (a % 16 = 8 and z = 257).
    have hz_pair : z = 17 ∨ z = 257 := by rcases h17_257 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    have heven' : Even (n.factorization z) := heven (by rcases hz_pair with rfl | rfl <;> decide)
    have h7P : 7 ∈ P := by
      by_contra h7n
      have h7cl : ∀ p ∈ P, ¬ 7 ∣ p + 1 := fun p hp hd =>
        h7n (F1 7 (by norm_num) (by norm_num) (by simp; omega) p hp hd)
      exact kill_no7_5open_17_257 hz hz_pair he2 hm17 hP h7n E h3u h7cl
    have h7n : 7 ∣ n := (hmem_P 7 (by norm_num) (by norm_num) (by omega)).mp h7P
    exact (h3 n hn z hz h17_257 hs heven' h3z h3n h5n h7n).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
