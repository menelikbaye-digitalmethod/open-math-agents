import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2
-- Substantive depth-5 reduction of H4 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1
-- (unique repeated odd prime z with 7 <= z < 2100 and 8 | e = n.factorization z).
--
-- Proved unconditionally in main:
-- 1. Eliminates ALL Odd a across all 314 primes 7 <= z < 2100 (for 5 | n directly via 3 | 5 + 1;
--    for not (5 | n) via pure-rational telescoping z-leaf bounds with 3 closed and 5 closed).
-- 2. In the not (5 | n) branch, eliminates a % 4 = 2 (5 | 2^a + 1), eliminates ALL 313 primes
--    z != 17 (including z = 257 and all 4 | a Fermat witnesses via orderOf lower bound 2^(t+1) + 1 <= q),
--    forces z = 17, a % 8 = 4, 64 | e (killing e % 16 = 8 via 18913, e % 32 = 16 via 257 -> 43 -> 11 -> 3,
--    e % 64 = 32 via 1409 -> 5 -> 3), forces {3, 7, 11, 13, 31} | n, and forces at least two of {43, 61, 67} | n.
-- 3. In the 5 | n branch, eliminates all 4 | a except (a % 8 = 4 and z = 17) and (a % 16 = 8 and z = 257)
--    via Fermat prime mod 3 + orderOf lower bound; proves 64 | e for both z = 17 and z = 257 (killing
--    8, 16, 32 via 1601, 97, 65537 for z = 257); eliminates z = 7; forces {3, 7} | n across all cases;
--    and forces z < 211 whenever a % 4 = 2 and not (13 | n).
-- Splits cleanly into 4 disjoint subcases H1..H4.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1 (tpd)

-- H1: 5 | n, a % 4 = 2, 11 <= z < 2100, 8 | e, {3, 5, 7, 13} | n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 5 | n, a % 4 = 2, 11 <= z < 211, 8 | e, {3, 5, 7} | n, not (13 | n).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 211 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 5 | n, (a % 8 = 4 and z = 17) or (a % 16 = 8 and z = 257), 64 | e, {3, 5, 7} | n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    ((padicValNat 2 n % 8 = 4 ∧ z = 17) ∨ (padicValNat 2 n % 16 = 8 ∧ z = 257)) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 64 = 0 →
    3 ∣ n → 5 ∣ n → 7 ∣ n →
    padicValNat 2 n ≤ A

-- H4: not (5 | n), z = 17, a % 8 = 4, 64 | e, {3, 7, 11, 13, 31} | n, >= 2 of {43, 61, 67}.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    ((43 ∣ n ∧ 61 ∣ n) ∨ (43 ∣ n ∧ 67 ∣ n) ∨ (61 ∣ n ∧ 67 ∣ n)) →
    padicValNat 2 n ≤ A

-- Section 1. Shared rational telescoping z-leaf bounds and Fermat mod-3/order helpers.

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

theorem prod_range_two_pow (K : ℕ) : ∀ (M : ℚ), 3 ≤ M →
    ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * M) / ((2 : ℚ) ^ k * M - 1) ≤ M / (M - 2) := by
  induction K with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ K ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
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
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
    exact hmul.trans hsq

theorem prod_range_pow_bound (J : ℕ) {z : ℚ} (hz : 7 ≤ z) : ∀ (M : ℚ), 7 ≤ M →
    ∏ j ∈ Finset.range J, (z ^ j * M) / (z ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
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
    have h1 := hkey_prop q1 hq1; have h2 := hkey_prop q2 hq2; rw [heq] at h1; omega
  set K : ℕ := S.sup (fun q => (key q).1) + 1
  set J : ℕ := S.sup (fun q => (key q).2) + 1
  have himg_sub : S.image key ⊆ Finset.range K ×ˢ Finset.range J := by
    intro ab hab; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hab
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).1) hqS)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).2) hqS)
  have hf_ge1 : ∀ ab ∈ Finset.range K ×ˢ Finset.range J, 1 ≤ f ab := by
    intro ab _; refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ ab.1 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (z : ℚ) ^ ab.2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
    have h3 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h4 : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
      have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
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
          have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
        have hkj : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by nlinarith
        nlinarith
      exact prod_range_two_pow K _ hM3
  have hM7 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by
    have hk : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have hj : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
      have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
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
    intro q hq; obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    simp only [key, hv2]; rw [← pow_add, Nat.sub_add_cancel hk, hkj]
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
    rw [B_eq_half_ratio hX2 hq2X]; simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1; have h2 := hkey_prop q2 hq2; rw [heq] at h1; omega
  set K : ℕ := S.sup key + 1
  have himg_sub : S.image key ⊆ Finset.range K := by
    intro a ha; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hqS))
  have hf_ge1 : ∀ a ∈ Finset.range K, 1 ≤ f a := by
    intro a _; refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
      have : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
    have h23 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ a ∈ S.image key, f a := (Finset.prod_image hinj).symm
  have h2 : ∏ a ∈ S.image key, f a ≤ ∏ a ∈ Finset.range K, f a :=
    prod_subset_one_le himg_sub (fun a ha => zero_le_one.trans (hf_ge1 a (himg_sub ha))) hf_ge1
  have hM3 : (3 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j := by
    have h2' : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
      have : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z); exact_mod_cast this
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
    intro q hq; obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega),
        add_zero]
    have hvz : padicValNat z (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
        zero_add, padicValNat.prime_pow]
    exact ⟨hv2 ▸ hk, hvz ▸ hj, by rwa [hv2, hvz]⟩
  set S_j1 := S.filter (fun q => padicValNat z (q + 1) = 1)
  set S_j2 := S.filter (fun q => ¬ padicValNat z (q + 1) = 1)
  set S_lo := S_j1.filter (fun q => padicValNat 2 (q + 1) ≤ 4)
  set S_hi := S_j1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 4)
  have hlo_eq : S_lo = S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) := by
    ext q; simp only [S_lo, S_j1, Finset.mem_filter]; tauto
  have hlo : ∏ q ∈ S_lo, β q ≤ M_small := hlo_eq ▸ hsmall
  have hhi : ∏ q ∈ S_hi, β q ≤ (16 * (z : ℚ)) / (16 * (z : ℚ) - 2) := by
    have h := zleaf_fixed_j_bound hz hz7 (k0 := 5) (j := 1) (by norm_num) (by norm_num) S_hi β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
        obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
        exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
    simpa [show ((2 : ℚ) ^ (5 - 1)) = 16 by norm_num] using h
  have hj2 : ∏ q ∈ S_j2, β q ≤ ((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3) := by
    have h := zleaf_box_bound hz hz7 (k0 := 1) (j0 := 2) (by norm_num) (by norm_num) S_j2 β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq; obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h1.1
        exact ⟨padicValNat 2 (q + 1), padicValNat z (q + 1), hk1, by omega, hkj⟩)
    simpa using h
  have hz7q : (7 : ℚ) ≤ z := by exact_mod_cast hz7
  have h2_nn : 0 ≤ ∏ q ∈ S_hi, β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have h3_nn : 0 ≤ ∏ q ∈ S_j2, β q :=
    Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1
  have hhi_nn : 0 ≤ (16 * (z : ℚ)) / (16 * (z : ℚ) - 2) := div_nonneg (by linarith) (by linarith)
  have hprod1 := mul_le_mul hlo hhi h2_nn hM_nonneg
  have hprod2 := mul_le_mul hprod1 hj2 h3_nn (mul_nonneg hM_nonneg hhi_nn)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat z (q + 1) = 1) β,
    ← Finset.prod_filter_mul_prod_filter_not S_j1 (fun q => padicValNat 2 (q + 1) ≤ 4) β]
  linarith

theorem zleaf_form {z : ℕ} {P L : Finset ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hLP : L ⊆ P)
    (hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z) :
    ∀ q ∈ L.filter (fun x => z ∣ x + 1), ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
  intro q hq; obtain ⟨hqL, hqz⟩ := Finset.mem_filter.mp hq
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := z) (by omega)
    (hleafz q hqL)
  have hk1 : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    have hodd : Odd q := (hP q (hLP hqL)).1.odd_of_ne_two (hP q (hLP hqL)).2
    have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
    rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at hzo
    rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
  have hj1 : 1 ≤ j := by
    by_contra h0; have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    have hzd : z ∣ 2 ^ k := hkj ▸ hqz
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hzd); omega
  exact ⟨k, j, hk1, hj1, hkj⟩

-- Section 2. Kept-parent lemmas (using not (5 | p + 1)).

theorem exists_prime_dvd_mod3_two : ∀ M : ℕ, M % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 3 = 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    have hM2 : 2 ≤ M := by omega
    by_cases hp : M.Prime
    · exact ⟨M, hp, dvd_refl M, hM⟩
    · obtain ⟨a, ha, ha2, haM⟩ := Nat.exists_dvd_of_not_prime2 hM2 hp
      obtain ⟨b, rfl⟩ := ha
      have hb1 : 1 < b := by nlinarith
      have hbM : b < a * b := by nlinarith
      have hmul : (a % 3 * (b % 3)) % 3 = 2 := by rw [← Nat.mul_mod]; exact hM
      have ha3 : a % 3 = 2 ∨ b % 3 = 2 := by
        have htab : ∀ x y : Fin 3, (x.val * y.val) % 3 = 2 → x.val = 2 ∨ y.val = 2 := by decide
        exact htab ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 3, Nat.mod_lt _ (by norm_num)⟩ hmul
      rcases ha3 with ha2 | hb2
      · obtain ⟨q, hqp, hqa, hq2⟩ := ih a haM ha2
        exact ⟨q, hqp, hqa.trans (dvd_mul_right a b), hq2⟩
      · obtain ⟨q, hqp, hqb, hq2⟩ := ih b hbM hb2
        exact ⟨q, hqp, hqb.trans (dvd_mul_left b a), hq2⟩

theorem exists_fermat_prime_ge9 {k : ℕ} (hk : 2 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ (2 ^ k) + 1 := by
  have hmod : (2 ^ (2 ^ k) + 1) % 3 = 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hpow := h4.pow (2 ^ s)
    rw [pow_succ', pow_mul]
    change (4 ^ (2 ^ s) + 1) % 3 = 2
    change 4 ^ (2 ^ s) + 1 ≡ 2 [MOD 3]
    simpa using hpow.add_right 1
  obtain ⟨q, hqp, hqd, hq2⟩ := exists_prime_dvd_mod3_two _ hmod
  have hqne2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    have := (Nat.dvd_add_right h2).mp hqd; omega
  have hqne5 : q ≠ 5 := by
    rintro rfl
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    have h16 : (16 : ℕ) ≡ 1 [MOD 5] := by decide
    have hpow : 16 ^ (2 ^ t) ≡ 1 [MOD 5] := by simpa using h16.pow (2 ^ t)
    have heq : 2 ^ (2 ^ (t + 2)) = 16 ^ (2 ^ t) := by
      rw [show 2 ^ (t + 2) = 4 * 2 ^ t by ring, pow_mul]; norm_num
    rw [heq] at hqd
    have h5mod : (16 ^ (2 ^ t) + 1) % 5 = 2 := by
      change 16 ^ (2 ^ t) + 1 ≡ 2 [MOD 5]; simpa using hpow.add_right 1
    omega
  exact ⟨q, hqp, hqne2, hqne5, by omega, hqd⟩



theorem fermat_prime_ge_pow {t q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ (2 ^ t) + 1) : 2 ^ (t + 1) + 1 ≤ q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h20
  have hpow_neg : (2 : ZMod q) ^ (2 ^ t) = -1 := by
    have h0 : ((2 ^ (2 ^ t) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at h0
    linear_combination h0
  have hu_sq : u ^ (2 ^ (t + 1)) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    rw [pow_succ, pow_mul, hpow_neg]
    norm_num
  have hu_half : u ^ (2 ^ t) ≠ 1 := by
    intro h1
    have hval : (2 : ZMod q) ^ (2 ^ t) = 1 := by
      have := congrArg Units.val h1
      simpa [u] using this
    rw [hpow_neg] at hval
    have h2z : (2 : ZMod q) = 0 := by linear_combination -hval
    exact h20 h2z
  have hord : orderOf u = 2 ^ (t + 1) := by
    have hdvd : orderOf u ∣ 2 ^ (t + 1) := orderOf_dvd_of_pow_eq_one hu_sq
    obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    by_cases hlt : j ≤ t
    · exfalso
      have hjd : orderOf u ∣ 2 ^ t := by rw [hj]; exact pow_dvd_pow 2 hlt
      exact hu_half (orderOf_dvd_iff_pow_eq_one.mp hjd)
    · have : j = t + 1 := by omega
      rw [hj, this]
  have hq_pow : u ^ (q - 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    exact ZMod.pow_card_sub_one_eq_one h20
  have hcard : orderOf u ∣ q - 1 := orderOf_dvd_of_pow_eq_one hq_pow
  rw [hord] at hcard
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have := Nat.le_of_dvd hq1 hcard
  omega

theorem e_mod64_of_z17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (he8 : e % 8 = 0) : e % 64 = 0 := by
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨F1, -, F3, -, -, F6, F7, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h16 : e % 16 = 0 := by
    by_contra hne
    have hmod : e % (2 * 8) = 8 := by omega
    have hqK : 18913 ∣ 1 + 17 ^ e :=
      ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char) : 18913 ∣ 1 + 17 ^ 8).trans
        (one_add_pow_dvd_of_odd_mul (z := 17) hmod)
    have hqP : 18913 ∈ P := F7 18913 (by norm_num) (by norm_num) (by decide) hqK
    exact F6 7 (by norm_num) (by norm_num) (by decide) 18913 hqP (by norm_num)
  have h32 : e % 32 = 0 := by
    by_contra hne
    have hmod : e % (2 * 16) = 16 := by omega
    have hqK : 257 ∣ 1 + 17 ^ e :=
      ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char) : 257 ∣ 1 + 17 ^ 16).trans
        (one_add_pow_dvd_of_odd_mul (z := 17) hmod)
    have h257P : 257 ∈ P := F7 257 (by norm_num) (by norm_num) (by decide) hqK
    have h43P : 43 ∈ P := F1 43 (by norm_num) (by norm_num) (by decide) 257 h257P (by norm_num)
    have h11P : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 43 h43P (by norm_num)
    have := F3 3 Nat.prime_three (by norm_num) (by decide) 257 h257P 11 h11P (by norm_num) (by norm_num)
    omega
  by_contra hne
  have hmod : e % (2 * 32) = 32 := by omega
  have hqK : 1409 ∣ 1 + 17 ^ e :=
    ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char) : 1409 ∣ 1 + 17 ^ 32).trans
      (one_add_pow_dvd_of_odd_mul (z := 17) hmod)
  have h1409P : 1409 ∈ P := F7 1409 (by norm_num) (by norm_num) (by decide) hqK
  have h5P : 5 ∈ P := F1 5 Nat.prime_five (by norm_num) (by decide) 1409 h1409P (by norm_num)
  have := F3 3 Nat.prime_three (by norm_num) (by decide) 1409 h1409P 5 h5P (by norm_num) (by norm_num)
  omega

theorem e_mod64_of_z257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (he8 : e % 8 = 0) : e % 64 = 0 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨-, -, -, -, -, F6, F7, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h16 : e % 16 = 0 := by
    by_contra hne
    have hmod : e % (2 * 8) = 8 := by omega
    have hqK : 1601 ∣ 1 + 257 ^ e :=
      ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char) : 1601 ∣ 1 + 257 ^ 8).trans
        (one_add_pow_dvd_of_odd_mul (z := 257) hmod)
    have hqP : 1601 ∈ P := F7 1601 (by norm_num) (by norm_num) (by decide) hqK
    exact F6 3 Nat.prime_three (by norm_num) (by decide) 1601 hqP (by norm_num)
  have h32 : e % 32 = 0 := by
    by_contra hne
    have hmod : e % (2 * 16) = 16 := by omega
    have hqK : 97 ∣ 1 + 257 ^ e :=
      ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char) : 97 ∣ 1 + 257 ^ 16).trans
        (one_add_pow_dvd_of_odd_mul (z := 257) hmod)
    have hqP : 97 ∈ P := F7 97 (by norm_num) (by norm_num) (by decide) hqK
    exact F6 7 (by norm_num) (by norm_num) (by decide) 97 hqP (by norm_num)
  by_contra hne
  have hmod : e % (2 * 32) = 32 := by omega
  have hqK : 65537 ∣ 1 + 257 ^ e :=
    ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char) : 65537 ∣ 1 + 257 ^ 32).trans
      (one_add_pow_dvd_of_odd_mul (z := 257) hmod)
  have hqP : 65537 ∈ P := F7 65537 (by norm_num) (by norm_num) (by decide) hqK
  exact F6 3 Nat.prime_three (by norm_num) (by decide) 65537 hqP (by norm_num)

-- Section 2. Next-child lemmas (combined from 5 | n and not (5 | n) branches).

theorem nx3_no5 {p : ℕ} (hp : p.Prime) (h2p : p ≠ 2) (h5p : p ≠ 5) (hd : 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h9 : ¬ 9 ∣ p + 1) : p = 11 ∨ 23 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 3 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h5 (by decide)) | (exact h9 (by decide))

theorem nx3_no5_no11 {p : ℕ} (hp : p.Prime) (h2p : p ≠ 2) (h5p : p ≠ 5) (h11p : p ≠ 11) (hd : 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h9 : ¬ 9 ∣ p + 1) : p = 23 ∨ 41 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 3 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h5 (by decide)) | (exact h9 (by decide))

theorem nx11_no357 {p : ℕ} (hp : p.Prime) (hd : 11 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : p = 43 ∨ 241 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 22 := by omega
  obtain rfl : p = 11 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

theorem nx11_no43 {p : ℕ} (hp : p.Prime) (h43 : p ≠ 43) (hd : 11 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h121 : ¬ 121 ∣ p + 1) : 373 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 34 := by omega
  obtain rfl : p = 11 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide)) | (exact h121 (by decide))

theorem nx23_no35 {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    367 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 23 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx43_no357 {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 1031 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 24 := by omega
  obtain rfl : p = 43 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

theorem nx67_no357 {p : ℕ} (hp : p.Prime) (hd : 67 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 1071 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 67 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

theorem nx7_no35 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 13 ∨ 97 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx7_no13 {p : ℕ} (hp : p.Prime) (h13 : p ≠ 13) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 49 ∣ p + 1) : 181 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h49 (by decide))

theorem nx13_no357 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : p = 103 ∨ 337 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

theorem nx103_no35 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 823 ∨ 2059 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx823_no35 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    21397 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 823 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx31_no35 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 61 ∨ 433 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx61_487 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    487 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx61_deep {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) : p = 487 ∨ 1219 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

theorem nx487_no35 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    9739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 487 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

theorem nx127_no35 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    1777 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))

-- Section 3. Uniform elimination of (3 closed) and (p != z, 257 <= p closed unique child of 3).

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


theorem nx61_no35 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    487 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide))


theorem nx7_no13_cl {p : ℕ} (hp : p.Prime) (h13p : p ≠ 13) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 49 ∣ p + 1) : 223 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 32 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h13 (by decide)) | (exact h49 (by decide))

-- Section 3. Core elimination theorems.

-- Helper: derive z-leaf factorization form q + 1 = 2^k * z^j (k >= 1, j >= 1).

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
      exact far_step (c := 103) (N := 823) (by norm_num) (by rcases nx103_no35 hpp hd h3p h5p with rfl | h <;> omega) hwp (by norm_num [b103])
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
        (nx7_no13_cl hpp (fun he => h13P (he ▸ hp)) hd h3p h5p (h13cl p hp) (h49cl p hp)) hwp (by norm_num [b7])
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


theorem kill_small_b3 {m z e : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (he : 2 ≤ e)
    (hm : 17 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1)
    (h3src : (∀ q ∈ P, ¬ 3 ∣ q + 1) ∨
      ∃ pf ∈ P, 257 ≤ pf ∧ (∀ q ∈ P, 3 ∣ q + 1 → q = pf) ∧ (∀ q ∈ P, ¬ pf ∣ q + 1)) : False := by
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  have hKK : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (z : ℚ) ^ 2 := by
    have hle : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) he
    have hdiv : 1 / (z : ℚ) ^ e ≤ 1 / (z : ℚ) ^ 2 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) = 1 + 1 / (z : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  -- Choose optional closed child pf (or 0 when 3 is closed).
  obtain ⟨pf, hpf_spec⟩ : ∃ pf : ℕ,
      (pf = 0 ∧ ∀ q ∈ P, ¬ 3 ∣ q + 1) ∨
      (257 ≤ pf ∧ (∀ q ∈ P, 3 ∣ q + 1 → q = pf) ∧ (∀ q ∈ P, ¬ pf ∣ q + 1)) := by
    rcases h3src with hcl | ⟨pf, _, hge, hu, hcl⟩
    · exact ⟨0, Or.inl ⟨rfl, hcl⟩⟩
    · exact ⟨pf, Or.inr ⟨hge, hu, hcl⟩⟩
  let b3 : ℚ := (4 / 3) * (258 / 257)
  let b103 : ℚ := (104 / 103) * (824 / 822)
  let b13 : ℚ := (14 / 13) * b103
  let b7 : ℚ := (8 / 7) * b13
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then b3
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 127 then b127
    else if z ≠ 7 ∧ x = 7 then b7
    else if z ≠ 7 ∧ x = 13 then b13
    else if z ≠ 7 ∧ x = 103 then b103
    else if pf ≠ 0 ∧ x = pf then 1 + 1 / (x : ℚ)
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hpf_ne_small : pf ≠ 0 → pf ≠ 3 ∧ pf ≠ 31 ∧ pf ≠ 61 ∧ pf ≠ 127 ∧ pf ≠ 7 ∧ pf ≠ 13 ∧ pf ≠ 103 := by
    intro hne
    rcases hpf_spec with ⟨h0, _⟩ | ⟨hge, _, _⟩
    · exact absurd h0 hne
    · omega
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num [b3]
    by_cases e31 : p = 31; · subst e31; simp only [β]; norm_num [b31, b61]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    by_cases e7 : z ≠ 7 ∧ p = 7
    · rcases e7 with ⟨ez7, rfl⟩; rw [show β 7 = b7 by simp [β, ez7]]; norm_num [b7, b13, b103]
    by_cases e13 : z ≠ 7 ∧ p = 13
    · rcases e13 with ⟨ez7, rfl⟩; rw [show β 13 = b13 by simp [β, ez7]]; norm_num [b13, b103]
    by_cases e103 : z ≠ 7 ∧ p = 103
    · rcases e103 with ⟨ez7, rfl⟩; rw [show β 103 = b103 by simp [β, ez7]]; norm_num [b103]
    by_cases epf : pf ≠ 0 ∧ p = pf
    · rcases epf with ⟨hpf0, hpeq⟩; subst p
      have hne := hpf_ne_small hpf0
      have hβpf : β pf = 1 + 1 / (pf : ℚ) := by simp [β, hpf0, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2]
      rw [hβpf]; exact ⟨le_refl _, one_add_le_B (hP pf hp).1.two_le⟩
    simp only [β, if_neg e3, if_neg e31, if_neg e61, if_neg e127, if_neg e7, if_neg e13, if_neg e103, if_neg epf]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h5p := h5cl p hp
    have hcases : c = 3 ∨ c = 31 ∨ c = 61 ∨ c = 127 ∨ (z ≠ 7 ∧ (c = 7 ∨ c = 13 ∨ c = 103)) ∨ (pf ≠ 0 ∧ c = pf) := by
      by_contra hcon; push Not at hcon
      obtain ⟨c3, c31, c61, c127, cz, cpf⟩ := hcon
      have h1 : ¬ (z ≠ 7 ∧ c = 7) := fun ⟨h, e⟩ => (cz h).1 e
      have h2 : ¬ (z ≠ 7 ∧ c = 13) := fun ⟨h, e⟩ => (cz h).2.1 e
      have h3 : ¬ (z ≠ 7 ∧ c = 103) := fun ⟨h, e⟩ => (cz h).2.2 e
      have h4 : ¬ (pf ≠ 0 ∧ c = pf) := fun ⟨h, e⟩ => cpf h e
      exact hne (by simp only [β, if_neg c3, if_neg c31, if_neg c61, if_neg c127, if_neg h1, if_neg h2, if_neg h3, if_neg h4])
    rcases hcases with rfl | rfl | rfl | rfl | ⟨hzne7, rfl | rfl | rfl⟩ | ⟨hpf0, hce⟩
    · rw [show β 3 = b3 by simp [β]]
      rcases hpf_spec with ⟨_, hcl⟩ | ⟨hge, hu, _⟩
      · exact absurd hd (hcl p hp)
      · have hpeq : p = pf := hu p hp hd
        subst p
        have hpf0' : pf ≠ 0 := by omega
        have hne := hpf_ne_small hpf0'
        have hβpf : β pf = 1 + 1 / (pf : ℚ) := by simp [β, hpf0', hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2]
        rw [hβpf]
        have hle : (1 : ℚ) / (pf : ℚ) ≤ 1 / 257 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
        have h1 : (1 + 1 / (3 : ℚ)) * (1 + 1 / (pf : ℚ)) ≤ (1 + 1 / (3 : ℚ)) * (1 + 1 / 257) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        exact h1.trans (by norm_num [b3])
    · rw [show β 31 = b31 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h487 : 487 ≤ p := nx61_487 hpp hd h3p h5p
      exact far_step (c := 61) (N := 487) (by norm_num) h487 hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
    · rw [show β 7 = b7 by simp [β, hzne7]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      rcases nx7_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 13 = b13 by simp [β, hzne7]]; norm_num [b7, b13, b103]
      · exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num [b7, b13, b103])
    · rw [show β 13 = b13 by simp [β, hzne7]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h7n : ¬ 7 ∣ p + 1 := fun h7d => by
        have := hmin 7 (by norm_num) (by norm_num) (by simp [hzne7.symm]) h7d; omega
      rcases nx13_no357 hpp hd h3p h5p h7n with rfl | hfar
      · rw [show β 103 = b103 by simp [β, hzne7]]; norm_num [b13, b103]
      · exact far_step (c := 13) (N := 337) (by norm_num) hfar hwp (by norm_num [b13, b103])
    · rw [show β 103 = b103 by simp [β, hzne7]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
        have := hmin 3 Nat.prime_three (by norm_num) (by simp; omega) h3d; omega
      have h823 : 823 ≤ p := by rcases nx103_no35 hpp hd h3p h5p with rfl | h <;> omega
      exact far_step (c := 103) (N := 823) (by norm_num) h823 hwp (by norm_num [b103])
    · subst c
      rcases hpf_spec with ⟨h0, _⟩ | ⟨_, _, hcl⟩
      · exact absurd h0 hpf0
      · exact absurd hd (hcl p hp)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  set S := L.filter (fun x => z ∣ x + 1)
  have hSform := zleaf_form hz hz7 hP hLP hleafz
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
  have hq_no35 : ∀ q ∈ S, ¬ 3 ∣ q + 1 ∧ ¬ 5 ∣ q + 1 := by
    intro q hq; have hqL := (Finset.mem_filter.mp hq).1
    exact ⟨fun hd => by have := hleafz q hqL 3 Nat.prime_three (by norm_num) hd; omega,
      fun hd => by have := hleafz q hqL 5 Nat.prime_five (by norm_num) hd; omega⟩
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (z : ℚ) ^ 2) * ∏ x ∈ L, β x := by
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    exact hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
  by_cases hz7eq : z = 7
  · subst hz7eq
    let β' : ℕ → ℚ := fun x => if x = 7 then 1 else β x
    have hM : ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β x ≤ (b3 * b31 * b127) * (2048 / 2047) := by
      have hEq : ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β x =
          ∏ x ∈ L.filter (fun x => ¬ 7 ∣ x + 1), β' x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hx7 : x ≠ 7 := fun he => hzP (he ▸ hLP (Finset.mem_filter.mp hx).1)
        simp [β', hx7]
      rw [hEq]
      have h := mersenne_bound β' (L.filter (fun x => ¬ 7 ∣ x + 1))
        (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, hn7⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn7 (hleafz x hxL c hc h2 hd ▸ hd)))
        (fun x hx => by
          have hxL := (Finset.mem_filter.mp hx).1
          have hx7 : x ≠ 7 := fun he => hzP (he ▸ hLP hxL)
          simp only [β', if_neg hx7]; exact ⟨hpos x hxL, (hBd x (hLP hxL)).2⟩)
        (by rw [show β' 3 = b3 by simp [β', β], show β' 7 = 1 by simp [β'],
              show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]]
            norm_num [b3, b31, b61, b127])
      rw [show β' 3 = b3 by simp [β', β], show β' 7 = 1 by simp [β'],
        show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]] at h
      linarith
    have hlo_sub : S.filter (fun q => padicValNat 7 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) ⊆ {13} := by
      intro q hq; obtain ⟨hqS, hv7, hv2⟩ := Finset.mem_filter.mp hq
      have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
      obtain ⟨h3q, h5q⟩ := hq_no35 q hqS
      obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hqS
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI : Fact (Nat.Prime 7) := ⟨hz⟩
      have hk_eq : k = padicValNat 2 (q + 1) := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega),
          add_zero]
      have hj_eq : j = padicValNat 7 (q + 1) := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity),
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
          zero_add, padicValNat.prime_pow]
      have hk4 : k ≤ 4 := by omega
      have hj1' : j = 1 := by omega
      rw [hj1', pow_one] at hkj
      have hq_val : q = 2 ^ k * 7 - 1 := by omega
      simp only [Finset.mem_singleton]; rw [hq_val] at hqp h3q h5q ⊢
      interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
    have hlo : ∏ q ∈ S.filter (fun q => padicValNat 7 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤ 14 / 12 := by
      have h13_ne : ¬ (pf ≠ 0 ∧ (13 : ℕ) = pf) := fun ⟨h0, he⟩ => (hpf_ne_small h0).2.2.2.2.2.1 he.symm
      have hβ13 : β 13 = 14 / 12 := by simp [β, h13_ne]; norm_num
      have h1 := prod_subset_one_le hlo_sub
        (fun q hq => (hβS q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => by simp at hq; subst hq; rw [hβ13]; norm_num)
      rw [Finset.prod_singleton, hβ13] at h1; exact h1
    have hZ := zleaf_peel_bound hz (by norm_num) S β (14 / 12) hβS hSform hlo (by norm_num)
    have hX : ∏ x ∈ L, β x ≤ ((b3 * b31 * b127) * (2048 / 2047)) *
        ((14 / 12) * (((16 * 7 : ℚ) / (16 * 7 - 2)) * ((7 ^ 2 : ℚ) / (7 ^ 2 - 3)))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 7 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1) (by norm_num [b3, b31, b61, b127])
    exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
      (by norm_num) (by norm_num [b3, b31, b61, b127]) (by norm_num [b3, b31, b61, b127])
  · have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤ (b3 * b7 * b31 * b127) * (2048 / 2047) := by
      have h := mersenne_bound β (L.filter (fun x => ¬ z ∣ x + 1))
        (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, hnz⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnz (hleafz x hxL c hc h2 hd ▸ hd)))
        (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩)
        (by rw [show β 3 = b3 by simp [β], show β 7 = b7 by simp [β, hz7eq],
              show β 31 = b31 by simp [β], show β 127 = b127 by simp [β]]
            norm_num [b3, b7, b13, b103, b31, b61, b127])
      rw [show β 3 = b3 by simp [β], show β 7 = b7 by simp [β, hz7eq],
        show β 31 = b31 by simp [β], show β 127 = b127 by simp [β]] at h
      linarith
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
      have hX : ∏ x ∈ L, β x ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) * (29 / 26) := by
        rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
        exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1)
          (by norm_num [b3, b7, b13, b103, b31, b61, b127])
      have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
      have ha := mul_le_mul_of_nonneg_left hK29 (by positivity : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m)
      have hmain2 := (hmain1.trans (mul_le_mul_of_nonneg_right ha hprod_nn)).trans
        (mul_le_mul_of_nonneg_left hX (by positivity))
      exact close_17 hm hmain2 (by norm_num)
        (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        (by norm_num [b3, b7, b13, b103, b31, b61, b127])
    · have hz_small : z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 := by
        have hzlt : z < 29 := by omega
        interval_cases z <;> first | (norm_num at hz; done) | omega
      have close_small : ∀ (A : Finset ℕ) (M_small : ℚ),
          (∀ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), q ∈ A) →
          (∀ q ∈ A, 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) →
          ∏ q ∈ A, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M_small → 0 ≤ M_small →
          (1 + 1 / (2 : ℚ) ^ 17) * (1 + 1 / (z : ℚ) ^ 2) *
            (((b3 * b7 * b31 * b127) * (2048 / 2047)) *
              (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3))))) < 2 →
          False := by
        intro A M_small hsub hA1 hprodA hMnn hnum
        have hlo : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤ M_small := by
          have h1 : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤
              ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4),
                (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
            Finset.prod_le_prod (fun q hq => (hβS q (Finset.mem_filter.mp hq).1).1)
              (fun q hq => (hβS q (Finset.mem_filter.mp hq).1).2)
          have hsub' : S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) ⊆ A :=
            fun q hq => hsub q hq
          have h2 := prod_subset_one_le (f := fun (q : ℕ) => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub'
            (fun q hq => zero_le_one.trans (hA1 q (hsub q hq))) hA1
          exact h1.trans (h2.trans hprodA)
        have hZ := zleaf_peel_bound hz hz7 S β M_small hβS hSform hlo hMnn
        have hX : ∏ x ∈ L, β x ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) *
            (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)))) := by
          rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
          exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1)
            (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        have hz7q : (7 : ℚ) ≤ z := by exact_mod_cast hz7
        have hRnn : 0 ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) *
            (M_small * (((16 * (z : ℚ)) / (16 * (z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)))) :=
          mul_nonneg (by norm_num [b3, b7, b13, b103, b31, b61, b127])
            (mul_nonneg hMnn (mul_nonneg (div_nonneg (by linarith) (by linarith))
              (div_nonneg (by positivity) (by nlinarith))))
        exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
          (by positivity) hRnn hnum
      have hsmall_k : ∀ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4),
          ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ q = 2 ^ k * z - 1 := by
        intro q hq; obtain ⟨hqS, hvz, hv2⟩ := Finset.mem_filter.mp hq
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
        rw [hj1', pow_one] at hkj; exact ⟨k, hk1, by omega, by omega⟩
      rcases hz_small with rfl | rfl | rfl | rfl | rfl
      · refine close_small {43} (44 / 42) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp at hq; subst hq; norm_num
        · simp; norm_num
      · refine close_small {103} (104 / 102) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp at hq; subst hq; norm_num
        · simp; norm_num
      · refine close_small {67, 271} ((68 / 66) * (272 / 270)) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> norm_num
        · rw [Finset.prod_pair (by norm_num)]; norm_num
      · refine close_small {37, 151} ((38 / 36) * (152 / 150)) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> norm_num
        · rw [Finset.prod_pair (by norm_num)]; norm_num
      · refine close_small {367} (368 / 366) ?_ ?_ ?_ (by norm_num) (by norm_num [b3, b7, b13, b103, b31, b61, b127])
        · intro q hq; have hqS := (Finset.mem_filter.mp hq).1
          have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
          obtain ⟨h3q, h5q⟩ := hq_no35 q hqS; obtain ⟨k, hk1, hk4, hqeq⟩ := hsmall_k q hq
          simp only [Finset.mem_singleton]; rw [hqeq] at hqp h3q h5q ⊢
          interval_cases k <;> first | rfl | (norm_num at hqp; done) | (exact absurd (by decide) h3q) | (exact absurd (by decide) h5q)
        · intro q hq; simp at hq; subst hq; norm_num
        · simp; norm_num

-- Section 4. Elimination of z = 257 (Even e, not 5 | n).

theorem kill_z257_even {m e : ℕ} {P : Finset ℕ} (he : 2 ≤ e) (hm : 17 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1) (h9cl : ∀ p ∈ P, ¬ 9 ∣ p + 1) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK0 : 0 < 257 ^ e := by positivity
  have hKK : (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (257 : ℚ) ^ 2 := by
    have hle : (257 : ℚ) ^ 2 ≤ (257 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    have hdiv : 1 / (257 : ℚ) ^ e ≤ 1 / (257 : ℚ) ^ 2 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) = 1 + 1 / (257 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  let b43 : ℚ := (44 / 43) * (1032 / 1030)
  let b11 : ℚ := (12 / 11) * b43
  let b3 : ℚ := (4 / 3) * b11
  let b823 : ℚ := (824 / 823) * (21398 / 21396)
  let b103 : ℚ := (104 / 103) * b823
  let b13 : ℚ := (14 / 13) * b103
  let b7 : ℚ := (8 / 7) * b13
  let b487 : ℚ := (488 / 487) * (9740 / 9738)
  let b61 : ℚ := (62 / 61) * b487
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then b3
    else if x = 11 then b11
    else if x = 43 then b43
    else if x = 7 then b7
    else if x = 13 then b13
    else if x = 103 then b103
    else if x = 823 then b823
    else if x = 31 then b31
    else if x = 61 then b61
    else if x = 487 then b487
    else if x = 127 then b127
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num [b3, b11, b43]
    by_cases e11 : p = 11; · subst e11; simp only [β]; norm_num [b11, b43]
    by_cases e43 : p = 43; · subst e43; simp only [β]; norm_num [b43]
    by_cases e7 : p = 7; · subst e7; simp only [β]; norm_num [b7, b13, b103, b823]
    by_cases e13 : p = 13; · subst e13; simp only [β]; norm_num [b13, b103, b823]
    by_cases e103 : p = 103; · subst e103; simp only [β]; norm_num [b103, b823]
    by_cases e823 : p = 823; · subst e823; simp only [β]; norm_num [b823]
    by_cases e31 : p = 31; · subst e31; simp only [β]; norm_num [b31, b61, b487]
    by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61, b487]
    by_cases e487 : p = 487; · subst e487; simp only [β]; norm_num [b487]
    by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
    simp only [β, if_neg e3, if_neg e11, if_neg e43, if_neg e7, if_neg e13, if_neg e103, if_neg e823,
      if_neg e31, if_neg e61, if_neg e487, if_neg e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h5p := h5cl p hp
    have hcases : c = 3 ∨ c = 11 ∨ c = 43 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨
        c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
        if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 3 = b3 by simp [β]]
      have hp5 : p ≠ 5 := fun he => h5P (he ▸ hp)
      rcases nx3_no5 hpp (hP p hp).2 hp5 hd h5p (h9cl p hp) with rfl | hfar
      · rw [show β 11 = b11 by simp [β]]; norm_num [b3, b11, b43]
      · exact far_step (c := 3) (N := 23) (by norm_num) hfar hwp (by norm_num [b3, b11, b43])
    · rw [show β 11 = b11 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
      rcases nx11_no357 hpp hd h3p h5p h7p with rfl | hfar
      · rw [show β 43 = b43 by simp [β]]; norm_num [b11, b43]
      · exact far_step (c := 11) (N := 241) (by norm_num) hfar hwp (by norm_num [b11, b43])
    · rw [show β 43 = b43 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
      exact far_step (c := 43) (N := 1031) (by norm_num) (nx43_no357 hpp hd h3p h5p h7p) hwp (by norm_num [b43])
    · rw [show β 7 = b7 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      rcases nx7_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 13 = b13 by simp [β]]; norm_num [b7, b13, b103, b823]
      · exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num [b7, b13, b103, b823])
    · rw [show β 13 = b13 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
      rcases nx13_no357 hpp hd h3p h5p h7p with rfl | hfar
      · rw [show β 103 = b103 by simp [β]]; norm_num [b13, b103, b823]
      · exact far_step (c := 13) (N := 337) (by norm_num) hfar hwp (by norm_num [b13, b103, b823])
    · rw [show β 103 = b103 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      rcases nx103_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 823 = b823 by simp [β]]; norm_num [b103, b823]
      · exact far_step (c := 103) (N := 2059) (by norm_num) hfar hwp (by norm_num [b103, b823])
    · rw [show β 823 = b823 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      exact far_step (c := 823) (N := 21397) (by norm_num) (nx823_no35 hpp hd h3p h5p) hwp (by norm_num [b823])
    · rw [show β 31 = b31 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61, b487]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61, b487])
    · rw [show β 61 = b61 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
      rcases nx61_deep hpp hd h3p h5p h7p with rfl | hfar
      · rw [show β 487 = b487 by simp [β]]; norm_num [b61, b487]
      · exact far_step (c := 61) (N := 1219) (by norm_num) hfar hwp (by norm_num [b61, b487])
    · rw [show β 487 = b487 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      exact far_step (c := 487) (N := 9739) (by norm_num) (nx487_no35 hpp hd h3p h5p) hwp (by norm_num [b487])
    · rw [show β 127 = b127 by simp [β]]
      have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
      exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 257 := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤ (b3 * b7 * b31 * b127) * (2048 / 2047) := by
    have h := mersenne_bound β (L.filter (fun x => ¬ 257 ∣ x + 1))
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hnz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnz (hleafz x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩)
      (by simp only [β]; norm_num [b3, b11, b43, b7, b13, b103, b823, b31, b61, b487, b127])
    rw [show β 3 = b3 by simp [β], show β 7 = b7 by simp [β],
      show β 31 = b31 by simp [β], show β 127 = b127 by simp [β]] at h
    linarith
  set S := L.filter (fun x => 257 ∣ x + 1)
  have hSform := zleaf_form hz (by norm_num) hP hLP hleafz
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
  have hZ : ∏ q ∈ S, β q ≤ 257 / 254 :=
    (zleaf_box_bound hz (by norm_num) (k0 := 1) (j0 := 1) (by norm_num) (by norm_num) S β hβS hSform).trans (by norm_num)
  have hX : ∏ x ∈ L, β x ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) * (257 / 254) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1)
      (by norm_num [b3, b11, b43, b7, b13, b103, b823, b31, b61, b487, b127])
  have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
  exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by norm_num)
    (by norm_num [b3, b11, b43, b7, b13, b103, b823, b31, b61, b487, b127])
    (by norm_num [b3, b11, b43, b7, b13, b103, b823, b31, b61, b487, b127])

-- Section 5. Forced primes for the sole remaining class z = 17, 4 | e, a % 8 = 4, not (5 | n).

theorem z17_forced_primes {m e : ℕ} {P : Finset ℕ} (he4 : 4 ≤ e) (hm : 17 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1) (h9cl : ∀ p ∈ P, ¬ 9 ∣ p + 1)
    (h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1) (h121cl : ∀ p ∈ P, ¬ 121 ∣ p + 1) :
    7 ∈ P ∧ 11 ∈ P ∧ 13 ∈ P ∧ 31 ∈ P ∧
      ((43 ∈ P ∧ 61 ∈ P) ∨ (43 ∈ P ∧ 67 ∈ P) ∨ (61 ∈ P ∧ 67 ∈ P)) := by
  have hz : Nat.Prime 17 := by norm_num
  have hK0 : 0 < 17 ^ e := by positivity
  have hKK : (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (17 : ℚ) ^ 4 := by
    have hle : (17 : ℚ) ^ 4 ≤ (17 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he4
    have hdiv : 1 / (17 : ℚ) ^ e ≤ 1 / (17 : ℚ) ^ 4 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) = 1 + 1 / (17 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  classical
  have run_kill : ∀ (no7 no11 no13 no31 no43 no61 no67 : Prop),
      (no7 → 7 ∉ P) → (no11 → 11 ∉ P) → (no13 → 13 ∉ P) → (no31 → 31 ∉ P) →
      (no43 → 43 ∉ P) → (no61 → 61 ∉ P) → (no67 → 67 ∉ P) →
      ∀ (w3 w7 w31 w67 : ℚ),
      w3 = (if no11 then 7 / 5
            else if no43 then (4 / 3) * ((12 / 11) * (374 / 372))
            else (4 / 3) * ((12 / 11) * ((44 / 43) * (1032 / 1030)))) →
      w7 = (if no7 then 1
            else if no13 then (8 / 7) * (182 / 180)
            else (8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396))))) →
      w31 = (if no31 then 1
             else if no61 then (32 / 31) * (434 / 432)
             else (32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738)))) →
      w67 = (if no67 then 1 else (68 / 67) * (1072 / 1070)) →
      (1 + 1 / (2 : ℚ) ^ 17) * (1 + 1 / (17 : ℚ) ^ 4) *
        (((w3 * w7 * w31 * ((128 / 127) * (1778 / 1776))) * (2048 / 2047)) *
          ((w67 * (272 / 270)) * (((16 * 17 : ℚ) / (16 * 17 - 2)) * ((17 ^ 2 : ℚ) / (17 ^ 2 - 3))))) < 2 →
      False := by
    intro no7 no11 no13 no31 no43 no61 no67 hno7 hno11 hno13 hno31 hno43 hno61 hno67
      w3 w7 w31 w67 hw3 hw7 hw31 hw67 hnum
    let b43 : ℚ := (44 / 43) * (1032 / 1030)
    let b11 : ℚ := if no43 then (12 / 11) * (374 / 372) else (12 / 11) * b43
    let b23 : ℚ := (24 / 23) * (368 / 366)
    let b3 : ℚ := if no11 then 7 / 5 else (4 / 3) * b11
    let b823 : ℚ := (824 / 823) * (21398 / 21396)
    let b103 : ℚ := (104 / 103) * b823
    let b13 : ℚ := (14 / 13) * b103
    let b7 : ℚ := if no13 then (8 / 7) * (182 / 180) else (8 / 7) * b13
    let b487 : ℚ := (488 / 487) * (9740 / 9738)
    let b61 : ℚ := (62 / 61) * b487
    let b31 : ℚ := if no61 then (32 / 31) * (434 / 432) else (32 / 31) * b61
    let b127 : ℚ := (128 / 127) * (1778 / 1776)
    let b67 : ℚ := (68 / 67) * (1072 / 1070)
    let β : ℕ → ℚ := fun x =>
      if x = 3 then b3
      else if x = 11 then b11
      else if x = 43 then b43
      else if x = 23 then b23
      else if x = 7 then b7
      else if x = 13 then b13
      else if x = 103 then b103
      else if x = 823 then b823
      else if x = 31 then b31
      else if x = 61 then b61
      else if x = 487 then b487
      else if x = 127 then b127
      else if x = 67 then b67
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3
      · subst e3; simp only [β, if_pos rfl]
        by_cases h11c : no11
        · simp only [b3, if_pos h11c]; norm_num
        · by_cases h43c : no43 <;> simp only [b3, b11, if_neg h11c, if_pos, if_neg, h43c] <;> norm_num [b43]
      by_cases e11 : p = 11
      · subst e11; simp only [β, if_neg e3, if_pos rfl]
        by_cases h43c : no43 <;> simp only [b11, if_pos, if_neg, h43c] <;> norm_num [b43]
      by_cases e43 : p = 43; · subst e43; simp only [β]; norm_num [b43]
      by_cases e23 : p = 23; · subst e23; simp only [β]; norm_num [b23]
      by_cases e7 : p = 7
      · subst e7; simp only [β, if_neg e3, if_neg e11, if_neg e43, if_neg e23, if_pos rfl]
        by_cases h13c : no13 <;> simp only [b7, if_pos, if_neg, h13c] <;> norm_num [b13, b103, b823]
      by_cases e13 : p = 13; · subst e13; simp only [β]; norm_num [b13, b103, b823]
      by_cases e103 : p = 103; · subst e103; simp only [β]; norm_num [b103, b823]
      by_cases e823 : p = 823; · subst e823; simp only [β]; norm_num [b823]
      by_cases e31 : p = 31
      · subst e31; simp only [β, if_neg e3, if_neg e11, if_neg e43, if_neg e23, if_neg e7, if_neg e13, if_neg e103, if_neg e823, if_pos rfl]
        by_cases h61c : no61 <;> simp only [b31, if_pos, if_neg, h61c] <;> norm_num [b61, b487]
      by_cases e61 : p = 61; · subst e61; simp only [β]; norm_num [b61, b487]
      by_cases e487 : p = 487; · subst e487; simp only [β]; norm_num [b487]
      by_cases e127 : p = 127; · subst e127; simp only [β]; norm_num [b127]
      by_cases e67 : p = 67; · subst e67; simp only [β]; norm_num [b67]
      simp only [β, if_neg e3, if_neg e11, if_neg e43, if_neg e23, if_neg e7, if_neg e13,
        if_neg e103, if_neg e823, if_neg e31, if_neg e61, if_neg e487, if_neg e127, if_neg e67]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd hmin hne
      have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h5p := h5cl p hp
      have hcases : c = 3 ∨ c = 11 ∨ c = 43 ∨ c = 23 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨
          c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 67 := by
        by_contra hcon; push Not at hcon
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hcon
        exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
          if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13])
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show β 3 = b3 by simp [β]]
        have hp5 : p ≠ 5 := fun he => h5P (he ▸ hp)
        by_cases h11c : no11
        · simp only [b3, if_pos h11c]
          have hp11 : p ≠ 11 := fun he => hno11 h11c (he ▸ hp)
          rcases nx3_no5_no11 hpp (hP p hp).2 hp5 hp11 hd h5p (h9cl p hp) with rfl | hfar
          · rw [show β 23 = b23 by simp [β]]; norm_num [b23]
          · exact far_step (c := 3) (N := 41) (by norm_num) hfar hwp (by norm_num)
        · simp only [b3, if_neg h11c]
          rcases nx3_no5 hpp (hP p hp).2 hp5 hd h5p (h9cl p hp) with rfl | hfar
          · rw [show β 11 = b11 by simp [β]]; norm_num
          · by_cases h43c : no43
            · simp only [b11, if_pos h43c]; exact far_step (c := 3) (N := 23) (by norm_num) hfar hwp (by norm_num)
            · simp only [b11, if_neg h43c]; exact far_step (c := 3) (N := 23) (by norm_num) hfar hwp (by norm_num [b43])
      · rw [show β 11 = b11 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        by_cases h43c : no43
        · simp only [b11, if_pos h43c]
          have hp43 : p ≠ 43 := fun he => hno43 h43c (he ▸ hp)
          exact far_step (c := 11) (N := 373) (by norm_num)
            (nx11_no43 hpp hp43 hd h3p h5p h7p (h121cl p hp)) hwp (by norm_num)
        · simp only [b11, if_neg h43c]
          rcases nx11_no357 hpp hd h3p h5p h7p with rfl | hfar
          · rw [show β 43 = b43 by simp [β]]; norm_num [b43]
          · exact far_step (c := 11) (N := 241) (by norm_num) hfar hwp (by norm_num [b43])
      · rw [show β 43 = b43 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        exact far_step (c := 43) (N := 1031) (by norm_num) (nx43_no357 hpp hd h3p h5p h7p) hwp (by norm_num [b43])
      · rw [show β 23 = b23 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        exact far_step (c := 23) (N := 367) (by norm_num) (nx23_no35 hpp hd h3p h5p) hwp (by norm_num [b23])
      · rw [show β 7 = b7 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        by_cases h13c : no13
        · simp only [b7, if_pos h13c]
          have hp13 : p ≠ 13 := fun he => hno13 h13c (he ▸ hp)
          exact far_step (c := 7) (N := 181) (by norm_num)
            (nx7_no13 hpp hp13 hd h3p h5p (h49cl p hp)) hwp (by norm_num)
        · simp only [b7, if_neg h13c]
          rcases nx7_no35 hpp hd h3p h5p with rfl | hfar
          · rw [show β 13 = b13 by simp [β]]; norm_num [b13, b103, b823]
          · exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num [b13, b103, b823])
      · rw [show β 13 = b13 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        rcases nx13_no357 hpp hd h3p h5p h7p with rfl | hfar
        · rw [show β 103 = b103 by simp [β]]; norm_num [b13, b103, b823]
        · exact far_step (c := 13) (N := 337) (by norm_num) hfar hwp (by norm_num [b13, b103, b823])
      · rw [show β 103 = b103 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        rcases nx103_no35 hpp hd h3p h5p with rfl | hfar
        · rw [show β 823 = b823 by simp [β]]; norm_num [b103, b823]
        · exact far_step (c := 103) (N := 2059) (by norm_num) hfar hwp (by norm_num [b103, b823])
      · rw [show β 823 = b823 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        exact far_step (c := 823) (N := 21397) (by norm_num) (nx823_no35 hpp hd h3p h5p) hwp (by norm_num [b823])
      · rw [show β 31 = b31 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        by_cases h61c : no61
        · simp only [b31, if_pos h61c]
          have hp61 : p ≠ 61 := fun he => hno61 h61c (he ▸ hp)
          have hfar : 433 ≤ p := (nx31_no35 hpp hd h3p h5p).resolve_left hp61
          exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num)
        · simp only [b31, if_neg h61c]
          rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
          · rw [show β 61 = b61 by simp [β]]; norm_num [b61, b487]
          · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b61, b487])
      · rw [show β 61 = b61 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        rcases nx61_deep hpp hd h3p h5p h7p with rfl | hfar
        · rw [show β 487 = b487 by simp [β]]; norm_num [b61, b487]
        · exact far_step (c := 61) (N := 1219) (by norm_num) hfar hwp (by norm_num [b61, b487])
      · rw [show β 487 = b487 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        exact far_step (c := 487) (N := 9739) (by norm_num) (nx487_no35 hpp hd h3p h5p) hwp (by norm_num [b487])
      · rw [show β 127 = b127 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no35 hpp hd h3p h5p) hwp (by norm_num [b127])
      · rw [show β 67 = b67 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        exact far_step (c := 67) (N := 1071) (by norm_num) (nx67_no357 hpp hd h3p h5p h7p) hwp (by norm_num [b67])
    obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
    have hleaf17 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 17 := fun q hq c hc h2 hd =>
      Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
    have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
    have hw3_eq : w3 = b3 := by rw [hw3]; by_cases h11c : no11 <;> by_cases h43c : no43 <;> simp [b3, b11, b43, h11c, h43c]
    have hw7_ge : 1 ≤ w7 ∧ w7 ≤ 8 / 6 := by
      rw [hw7]; by_cases h7c : no7 <;> by_cases h13c : no13 <;> simp only [if_pos, if_neg, h7c, h13c] <;> norm_num
    have hw31_ge : 1 ≤ w31 ∧ w31 ≤ 32 / 30 := by
      rw [hw31]; by_cases h31c : no31 <;> by_cases h61c : no61 <;> simp only [if_pos, if_neg, h31c, h61c] <;> norm_num
    have hw3_ge : 1 ≤ w3 := by
      rw [hw3]; by_cases h11c : no11 <;> by_cases h43c : no43 <;> simp only [if_pos, if_neg, h11c, h43c] <;> norm_num
    have hw67_ge : 1 ≤ w67 := by
      rw [hw67]; by_cases h67c : no67 <;> simp only [if_pos, if_neg, h67c] <;> norm_num
    let β' : ℕ → ℚ := fun x => if x = 7 then w7 else if x = 31 then w31 else β x
    have hM : ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x ≤ (w3 * w7 * w31 * b127) * (2048 / 2047) := by
      have hEq : ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x =
          ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β' x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxP := hLP (Finset.mem_filter.mp hx).1
        by_cases hx7 : x = 7
        · subst hx7; have hn7 : ¬ no7 := fun h => hno7 h hxP
          have h7eq : w7 = b7 := by rw [hw7]; by_cases h13c : no13 <;> simp [b7, b13, b103, b823, hn7, h13c]
          simp [β', β, h7eq]
        by_cases hx31 : x = 31
        · subst hx31; have hn31 : ¬ no31 := fun h => hno31 h hxP
          have h31eq : w31 = b31 := by rw [hw31]; by_cases h61c : no61 <;> simp [b31, b61, b487, hn31, h61c]
          simp [β', β, h31eq]
        simp [β', hx7, hx31]
      rw [hEq]
      have h := mersenne_bound β' (L.filter (fun x => ¬ 17 ∣ x + 1))
        (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, hn17⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn17 (hleaf17 x hxL c hc h2 hd ▸ hd)))
        (fun x hx => by
          have hxL := (Finset.mem_filter.mp hx).1
          by_cases hx7 : x = 7
          · subst hx7; rw [show β' 7 = w7 by simp [β']]; exact ⟨by linarith, by linarith⟩
          by_cases hx31 : x = 31
          · subst hx31; rw [show β' 31 = w31 by simp [β']]; exact ⟨by linarith, by linarith⟩
          simp only [β', if_neg hx7, if_neg hx31]; exact ⟨hpos x hxL, (hBd x (hLP hxL)).2⟩)
        (by rw [show β' 3 = w3 by simp [β', β, hw3_eq], show β' 7 = w7 by simp [β'],
              show β' 31 = w31 by simp [β'], show β' 127 = b127 by simp [β', β]]
            exact ⟨hw3_ge, hw7_ge.1, hw31_ge.1, by norm_num [b127]⟩)
      rw [show β' 3 = w3 by simp [β', β, hw3_eq], show β' 7 = w7 by simp [β'],
        show β' 31 = w31 by simp [β'], show β' 127 = b127 by simp [β', β]] at h
      linarith
    set S := L.filter (fun x => 17 ∣ x + 1)
    have hSform := zleaf_form hz (by norm_num) hP hLP hleaf17
    have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
      ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩
    have hlo_sub : S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4) ⊆ {67, 271} := by
      intro q hq; obtain ⟨hqS, hv17, hv2⟩ := Finset.mem_filter.mp hq
      have hqp := (hP q (hLP (Finset.mem_filter.mp hqS).1)).1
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
      rw [hj1', pow_one] at hkj; have hq_val : q = 2 ^ k * 17 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
    have hlo : ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q ≤
        w67 * (272 / 270) := by
      let βZ : ℕ → ℚ := fun x => if x = 67 then w67 else β x
      have hZeq : ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), β q =
          ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4), βZ q := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqP := hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        by_cases hq67 : q = 67
        · subst hq67; have hn67 : ¬ no67 := fun h => hno67 h hqP
          simp [βZ, β, hw67, hn67, b67]
        · simp [βZ, hq67]
      rw [hZeq]
      have h1 := prod_subset_one_le (f := βZ) hlo_sub
        (fun q hq => by
          by_cases hq67 : q = 67
          · subst hq67; rw [show βZ 67 = w67 by simp [βZ]]; linarith
          · simp only [βZ, if_neg hq67]; exact (hβS q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · rw [show βZ 67 = w67 by simp [βZ]]; exact hw67_ge
          · simp only [βZ, β]; norm_num)
      have h2 : ∏ q ∈ ({67, 271} : Finset ℕ), βZ q = w67 * (272 / 270) := by
        rw [Finset.prod_pair (by norm_num), show βZ 67 = w67 by simp [βZ]]
        simp only [βZ, β]; norm_num
      linarith
    have hZ := zleaf_peel_bound hz (by norm_num) S β (w67 * (272 / 270)) hβS hSform hlo (by linarith)
    have hM_nn : 0 ≤ (w3 * w7 * w31 * b127) * (2048 / 2047) := by
      have : 0 ≤ b127 := by norm_num [b127]
      have : 0 ≤ w3 := by linarith
      have : 0 ≤ w7 := by linarith
      have : 0 ≤ w31 := by linarith
      positivity
    have hX : ∏ x ∈ L, β x ≤ ((w3 * w7 * w31 * b127) * (2048 / 2047)) *
        ((w67 * (272 / 270)) * (((16 * 17 : ℚ) / (16 * 17 - 2)) * ((17 ^ 2 : ℚ) / (17 ^ 2 - 3)))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 17 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hβS q hq).1) hM_nn
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
    have hRnn : 0 ≤ ((w3 * w7 * w31 * b127) * (2048 / 2047)) *
        ((w67 * (272 / 270)) * (((16 * 17 : ℚ) / (16 * 17 - 2)) * ((17 ^ 2 : ℚ) / (17 ^ 2 - 3)))) :=
      mul_nonneg hM_nn (mul_nonneg (by linarith) (by norm_num))
    exact close_17 hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
      (by norm_num) hRnn hnum
  have h7P : 7 ∈ P := by
    by_contra h7n
    exact run_kill True False False False False False False (fun _ => h7n) False.elim False.elim False.elim False.elim False.elim False.elim
      ((4 / 3) * ((12 / 11) * ((44 / 43) * (1032 / 1030)))) 1
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738)))) ((68 / 67) * (1072 / 1070))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  have h11P : 11 ∈ P := by
    by_contra h11n
    exact run_kill False True False False False False False False.elim (fun _ => h11n) False.elim False.elim False.elim False.elim False.elim
      (7 / 5) ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738)))) ((68 / 67) * (1072 / 1070))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  have h13P : 13 ∈ P := by
    by_contra h13n
    exact run_kill False False True False False False False False.elim False.elim (fun _ => h13n) False.elim False.elim False.elim False.elim
      ((4 / 3) * ((12 / 11) * ((44 / 43) * (1032 / 1030)))) ((8 / 7) * (182 / 180))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738)))) ((68 / 67) * (1072 / 1070))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  have h31P : 31 ∈ P := by
    by_contra h31n
    exact run_kill False False False True False False False False.elim False.elim False.elim (fun _ => h31n) False.elim False.elim False.elim
      ((4 / 3) * ((12 / 11) * ((44 / 43) * (1032 / 1030))))
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396))))) 1 ((68 / 67) * (1072 / 1070))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  have h43_61 : 43 ∈ P ∨ 61 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h43n, h61n⟩ := h
    exact run_kill False False False False True True False False.elim False.elim False.elim False.elim (fun _ => h43n) (fun _ => h61n) False.elim
      ((4 / 3) * ((12 / 11) * (374 / 372)))
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * (434 / 432)) ((68 / 67) * (1072 / 1070))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  have h43_67 : 43 ∈ P ∨ 67 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h43n, h67n⟩ := h
    exact run_kill False False False False True False True False.elim False.elim False.elim False.elim (fun _ => h43n) False.elim (fun _ => h67n)
      ((4 / 3) * ((12 / 11) * (374 / 372)))
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738)))) 1
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  have h61_67 : 61 ∈ P ∨ 67 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h61n, h67n⟩ := h
    exact run_kill False False False False False True True False.elim False.elim False.elim False.elim False.elim (fun _ => h61n) (fun _ => h67n)
      ((4 / 3) * ((12 / 11) * ((44 / 43) * (1032 / 1030))))
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * (434 / 432)) 1
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  refine ⟨h7P, h11P, h13P, h31P, ?_⟩
  rcases h43_61 with h43P | h61P
  · by_cases h61P : 61 ∈ P
    · exact Or.inl ⟨h43P, h61P⟩
    · exact Or.inr (Or.inl ⟨h43P, h61_67.resolve_left h61P⟩)
  · by_cases h43P : 43 ∈ P
    · exact Or.inl ⟨h43P, h61P⟩
    · exact Or.inr (Or.inr ⟨h61P, h43_67.resolve_left h43P⟩)



-- Section 5. Main depth-5 reduction theorem.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max 16 (max A1 (max A2 (max A3 A4))),
    fun n hn z hz hz7 hz2100 hs he8 _ _ _ _ h20 h28 h8 _ _ _ hex => ?_⟩
  by_cases hm16 : padicValNat 2 n ≤ 16
  · exact hm16.trans (le_max_left _ _)
  have hm17 : 17 ≤ padicValNat 2 n := by omega
  set a := padicValNat 2 n
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hzP : z ∉ P := by simp [P]
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs z).mpr rfl).2.2
  have hmem_P : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → (q ∈ P ↔ q ∣ n) := by
    intro q hq hq2 hqz
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun h => h.1.2.2.1, fun hd => ⟨⟨hq2, hq, hd, hn.2.ne'⟩, hqz⟩⟩
  obtain ⟨F1, F2, F3, F4, -, F6, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  -- Step 1: Kill Odd a unconditionally.
  have ha_even : a % 2 = 0 := by
    by_contra hodd
    have h3a : 3 ∣ 2 ^ a + 1 :=
      (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (by omega : a % (2 * 1) = 1))
    have h3cl : ∀ q ∈ P, ¬ 3 ∣ q + 1 := F4 3 Nat.prime_three (by norm_num) (by simp; omega) h3a
    by_cases h5n : 5 ∣ n
    · have h5P : 5 ∈ P := (hmem_P 5 Nat.prime_five (by norm_num) (by omega)).mpr h5n
      exact h3cl 5 h5P (by decide)
    · have h5P : 5 ∉ P := fun h => h5n ((hmem_P 5 Nat.prime_five (by norm_num) (by omega)).mp h)
      have h5cl : ∀ q ∈ P, ¬ 5 ∣ q + 1 := fun q hq hd =>
        h5P (F1 5 Nat.prime_five (by norm_num) (by simp; omega) q hq hd)
      exact kill_small_b3 hz hz7 he2 hm17 hP hzP E h5cl (Or.inl h3cl)
  -- Helper: when 4 | a, extract t >= 2 with 2^(2^t) + 1 | 2^a + 1 and a % 2^(t+1) = 2^t.
  have fermat_decomp : a % 4 = 0 →
      ∃ t : ℕ, 2 ≤ t ∧ a % 2 ^ (t + 1) = 2 ^ t ∧ 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1 := by
    intro ha4
    have ha0 : a ≠ 0 := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set t := padicValNat 2 a
    have ht2 : 2 ≤ t := (padicValNat_dvd_iff_le ha0).mp (by norm_num; omega)
    obtain ⟨u, hu⟩ : 2 ^ t ∣ a := pow_padicValNat_dvd
    have hu_odd : u % 2 = 1 := by
      by_contra h2
      have h2u : 2 ∣ u := by omega
      have htp1 : 2 ^ (t + 1) ∣ a := by rw [hu, pow_succ]; exact mul_dvd_mul_left (2 ^ t) h2u
      have := (padicValNat_dvd_iff_le ha0).mp htp1
      omega
    have hmod_t : a % 2 ^ (t + 1) = 2 ^ t := by
      have hpos : 0 < 2 ^ t := by positivity
      set q0 := u / 2
      have ha_eq : a = 2 ^ t + 2 ^ (t + 1) * q0 := by
        have hu' : u = 2 * q0 + 1 := by omega
        calc a = 2 ^ t * u := hu
          _ = 2 ^ t * (2 * q0 + 1) := by rw [hu']
          _ = 2 ^ t + 2 ^ (t + 1) * q0 := by rw [pow_succ]; ring
      rw [ha_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
    have hmod_t' : a % (2 * 2 ^ t) = 2 ^ t := by rwa [pow_succ, mul_comm] at hmod_t
    exact ⟨t, ht2, hmod_t, tpd hmod_t'⟩
  -- Step 2: Case split on 5 | n.
  by_cases h5n : 5 ∣ n
  · have h5P : 5 ∈ P := (hmem_P 5 Nat.prime_five (by norm_num) (by omega)).mpr h5n
    have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) (by simp; omega) 5 h5P (by decide)
    have h3n : 3 ∣ n := (hmem_P 3 Nat.prime_three (by norm_num) (by omega)).mp h3P
    have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
      F3 3 Nat.prime_three (by norm_num) (by simp; omega) p hp 5 h5P hd (by decide)
    by_cases ha4 : a % 4 = 2
    · -- Branch 1: 5 | n, a % 4 = 2.
      have h5dvd : 5 ∣ 2 ^ a + 1 :=
        (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (by omega : a % (2 * 2) = 2))
      have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := F4 5 Nat.prime_five (by norm_num) (by simp; omega) h5dvd
      have hzne7 : z ≠ 7 := by
        rintro rfl
        exact kill_z7_amod4 he2 hm17 hP hzP E h3u h5cl
      have hz11 : 11 ≤ z := by
        have : z ≠ 8 ∧ z ≠ 9 ∧ z ≠ 10 := ⟨by rintro rfl; norm_num at hz, by rintro rfl; norm_num at hz, by rintro rfl; norm_num at hz⟩
        omega
      have h7P : 7 ∈ P := by
        by_contra h7n
        exact kill_no7_amod4 hz hz11 he2 hm17 hP h7n E h3u h5cl
      have h7n : 7 ∣ n := (hmem_P 7 (by norm_num) (by norm_num) (by omega)).mp h7P
      by_cases h13n : 13 ∣ n
      · exact (h1 n hn z hz hz11 hz2100 hs he8 ha4 h20 h28 h3n h5n h7n h13n).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · have hz211 : z < 211 := by
          by_contra hge
          have h13cl : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp hd =>
            h13n ((hmem_P 13 (by norm_num) (by norm_num) (by omega)).mp
              (F1 13 (by norm_num) (by norm_num) (by simp; omega) p hp hd))
          have h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1 := F6 7 (by norm_num) (by norm_num) (by simp; omega)
          have h13P : 13 ∉ P := fun h => h13n ((hmem_P 13 (by norm_num) (by norm_num) (by omega)).mp h)
          exact kill_no13_amod4_ge211 hz (by omega) he2 hm17 hP h13P E h3u h5cl h13cl h49cl
        exact (h2 n hn z hz hz11 hz211 hs he8 ha4 h20 h28 h3n h5n h7n h13n).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · -- Branch 2: 5 | n, 4 | a. Forces (a % 8 = 4 and z = 17) or (a % 16 = 8 and z = 257), 64 | e.
      obtain ⟨t, ht2, hmod_t, hFt⟩ := fermat_decomp (by omega)
      have ht_pair : t = 2 ∨ t = 3 := by
        by_contra hne
        by_cases ht10 : t ≤ 10
        · have hmem : t ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) := by
            interval_cases t <;> first | decide | omega
          exact hex t hmem hmod_t
        · obtain ⟨q, hqp, hq2, hq5, hq3, hqF⟩ := exists_fermat_prime_ge9 ht2
          have hqge := fermat_prime_ge_pow hqp hq2 hqF
          have hpow : 4096 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ t + 1))
          have hqz : q ≠ z := by omega
          have hqP : q ∈ P := F2 q hqp hq2 (by simp [hqz]) (hqF.trans hFt)
          exact hq5 (h3u q hqP hq3)
      have h17_257 : (a % 8 = 4 ∧ z = 17) ∨ (a % 16 = 8 ∧ z = 257) := by
        rcases ht_pair with rfl | rfl
        · have hz17 : z = 17 := by by_contra hne; exact h8 hne (by simpa using hmod_t)
          exact Or.inl ⟨by simpa using hmod_t, hz17⟩
        · have hz257 : z = 257 := by
            by_contra hne
            have h257P : 257 ∈ P := F2 257 (by norm_num) (by norm_num) (by simp [Ne.symm hne])
              ((by norm_num : 257 ∣ 2 ^ (2 ^ 3) + 1).trans hFt)
            have := h3u 257 h257P (by norm_num)
            omega
          exact Or.inr ⟨by simpa using hmod_t, hz257⟩
      have hz_pair : z = 17 ∨ z = 257 := by rcases h17_257 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      have he64 : n.factorization z % 64 = 0 := by
        rcases hz_pair with rfl | rfl
        · exact e_mod64_of_z17 hP E he8
        · exact e_mod64_of_z257 hP E he8
      have h7P : 7 ∈ P := by
        by_contra h7n
        have h7cl : ∀ p ∈ P, ¬ 7 ∣ p + 1 := fun p hp hd =>
          h7n (F1 7 (by norm_num) (by norm_num) (by simp; omega) p hp hd)
        exact kill_no7_5open_17_257 hz hz_pair he2 hm17 hP h7n E h3u h7cl
      have h7n : 7 ∣ n := (hmem_P 7 (by norm_num) (by norm_num) (by omega)).mp h7P
      exact (h3 n hn z hz h17_257 hs he64 h3n h5n h7n).trans
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  · -- Branch 3: not (5 | n).
    have h5P : 5 ∉ P := fun h => h5n ((hmem_P 5 Nat.prime_five (by norm_num) (by omega)).mp h)
    have h5cl : ∀ q ∈ P, ¬ 5 ∣ q + 1 := fun q hq hd =>
      h5P (F1 5 Nat.prime_five (by norm_num) (by simp; omega) q hq hd)
    have ha4 : a % 4 = 0 := by
      by_contra hne
      have h5dvd : 5 ∣ 2 ^ a + 1 :=
        (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (by omega : a % (2 * 2) = 2))
      exact h5P (F2 5 Nat.prime_five (by norm_num) (by simp; omega) h5dvd)
    obtain ⟨t, ht2, hmod_t, hFt⟩ := fermat_decomp ha4
    obtain ⟨q, hqp, hq2, hq5, hq3, hqF⟩ := exists_fermat_prime_ge9 ht2
    have hqge := fermat_prime_ge_pow hqp hq2 hqF
    by_cases hqz : q = z
    · rw [hqz] at hqF hqge
      have ht10 : t ≤ 10 := by
        by_contra hgt
        have hpow : 4096 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ t + 1))
        omega
      have ht_pair : t = 2 ∨ t = 3 := by
        by_contra hne
        have hmem : t ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) := by
          interval_cases t <;> first | decide | omega
        exact hex t hmem hmod_t
      rcases ht_pair with rfl | rfl
      · have hz17 : z = 17 := (Nat.prime_dvd_prime_iff_eq hz (by norm_num : Nat.Prime 17)).mp hqF
        subst hz17
        have he64 : n.factorization 17 % 64 = 0 := e_mod64_of_z17 hP E he8
        have he4 : 4 ≤ n.factorization 17 := by omega
        have h9cl : ∀ p ∈ P, ¬ 9 ∣ p + 1 := F6 3 Nat.prime_three (by norm_num) (by decide)
        have h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1 := F6 7 (by norm_num) (by norm_num) (by decide)
        have h121cl : ∀ p ∈ P, ¬ 121 ∣ p + 1 := F6 11 (by norm_num) (by norm_num) (by decide)
        obtain ⟨h7P, h11P, h13P, h31P, hpair⟩ :=
          z17_forced_primes he4 hm17 hP h5P E h5cl h9cl h49cl h121cl
        have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) (by decide) 11 h11P (by decide)
        have hdvd : ∀ p ∈ P, p ∣ n := fun p hp =>
          Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
        have hdiv : ∀ p ∈ ({3, 7, 11, 13, 31} : Finset ℕ), p ∣ n := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact hdvd 3 h3P
          · exact hdvd 7 h7P
          · exact hdvd 11 h11P
          · exact hdvd 13 h13P
          · exact hdvd 31 h31P
        have hpair_n : (43 ∣ n ∧ 61 ∣ n) ∨ (43 ∣ n ∧ 67 ∣ n) ∨ (61 ∣ n ∧ 67 ∣ n) := by
          rcases hpair with ⟨h43, h61⟩ | ⟨h43, h67⟩ | ⟨h61, h67⟩
          · exact Or.inl ⟨hdvd 43 h43, hdvd 61 h61⟩
          · exact Or.inr (Or.inl ⟨hdvd 43 h43, hdvd 67 h67⟩)
          · exact Or.inr (Or.inr ⟨hdvd 61 h61, hdvd 67 h67⟩)
        exact (h4 n hn hs he64 (by simpa using hmod_t) h5n hdiv hpair_n).trans
          ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
      · have hz257 : z = 257 := (Nat.prime_dvd_prime_iff_eq hz (by norm_num : Nat.Prime 257)).mp hqF
        subst hz257
        have h9cl : ∀ p ∈ P, ¬ 9 ∣ p + 1 := F6 3 Nat.prime_three (by norm_num) (by decide)
        exact (kill_z257_even he2 hm17 hP h5P E h5cl h9cl).elim
    · -- q != z: 257 <= q is closed unique child of 3 -> completely eliminated!
      have hq257 : 257 ≤ q := by
        by_cases ht2' : t = 2
        · subst ht2'
          have hz17 : z = 17 := by by_contra hne; exact h8 hne (by simpa using hmod_t)
          have hq17 : q = 17 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 17)).mp hqF
          omega
        by_cases ht3' : t = 3
        · subst ht3'
          have hq257' : q = 257 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 257)).mp hqF
          omega
        have ht11 : 11 ≤ t := by
          by_contra hlt
          have hmem : t ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) := by
            interval_cases t <;> first | decide | omega
          exact hex t hmem hmod_t
        have hpow : 4096 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ t + 1))
        omega
      have hqP : q ∈ P := F2 q hqp hq2 (by simp [hqz]) (hqF.trans hFt)
      have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = q := fun p hp hd =>
        F3 3 Nat.prime_three (by norm_num) (by simp; omega) p hp q hqP hd hq3
      have hqcl : ∀ p ∈ P, ¬ q ∣ p + 1 := F4 q hqp hq2 (by simp [hqz]) (hqF.trans hFt)
      exact (kill_small_b3 hz hz7 he2 hm17 hP hzP E h5cl (Or.inr ⟨q, hqP, hq257, h3u, hqcl⟩)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2
