import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2

/-!
# Depth-4 reduction of H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2

Unique repeated odd prime 5 <= z < 2100 with even exponent e = n.factorization z.

Proved unconditionally in `main`:
1. Verified Pratt/Lucas primality table certifying all 439 large primes (up to 9.16e12)
   occurring in the d = 2 and d = 4 successor-chain certificates via `lucas_primality`
   and `binary_power`.
2. Layer d = 2 (e % 4 = 2): eliminates 312 of 315 primes unconditionally (304 via
   verified `1 + z^2` successor-chain collisions, 5 via unitary abundance overflow
   `(31, 179, 349, 499, 1439)`, and 3 via consumed mod-3 supplier `(139, 199, 271)`),
   leaving ONLY `z in (5, 11, 181)` — with `(7, 13) | n` forced for `z = 5`, and
   `a % 4 = 2`, `(3, 5, 7) | n`, `a % 20 != 10`, `a % 28 != 14` plus `(31, 61) | n`
   (for `z = 11`) or `(8191, 16381) | n` (for `z = 181`) forced unconditionally!
3. Layer d = 4 (e % 8 = 4): eliminates 314 of 315 primes unconditionally (312 via
   verified `1 + z^4` successor-chain collisions, `z = 7` via parent exclusion, and
   `z = 11` via `1 + 11^4 -> 7321 -> 523 -> 131 -> 3` plus `4^5 = 1 mod 11`), leaving
   ONLY `z = 5` with `(79, 157, 313) | n` forced!
4. Layer 8 | e (e % 8 = 0):
   - For `z = 5`: proves `64 | e`, `41 <= e`, `e % 256 != 128` (via `257 -> 43 -> 11 -> 3^2`),
     and `e % 1024 != 512` (via `19457 -> 3^2`).
   - For `7 <= z < 2100`: unconditionally proves `a % 8 != 4` (for `z != 17`),
     `a % 20 != 10`, `a % 28 != 14` (for `z != 29`), `a % 32 != 16` (via `9 | 65537+1`),
     `a % 64 != 32` (via `6700417 -> 3350209 -> (5, 335021) -> 3`), and no prime
     `5 <= z < 2100` divides `2^(2^t) + 1` for `t >= 6`; eliminates ALL `Odd a`,
     eliminates `z = 7`, collapses `not (5 | n)` to `z = 17, a % 8 = 4, 64 | e` with
     `(3, 7, 11, 13, 31) | n` and at least two of `(43, 61, 67) | n`, collapses
     `5 | n, 4 | a` to `(a % 8 = 4, z = 17)` or `(a % 16 = 8, z = 257)` with `64 | e`
     and `(3, 5, 7) | n`, and forces `(3, 5, 7) | n` and `not (13 | n) -> z < 211`
     whenever `5 | n` and `a % 4 = 2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2 (binary_power binary_certificate)
open scoped BigOperators

-- H1: z = 5 even-exponent survivors (e % 4 = 2 with 7,13|n; or e % 8 = 4 with 79,157,313|n;
--     or 64 | e with 41 <= e, e % 256 != 128, e % 1024 != 512), plus z in (11, 181) at e % 4 = 2
--     with a % 4 = 2, (3, 5, 7)|n, a%20!=10, a%28!=14, and forced chain primes.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    ((z = 5 ∧ n.factorization 5 % 4 = 2 ∧ (n.factorization 5 = 2 ∨ 41 ≤ n.factorization 5) ∧ 7 ∣ n ∧ 13 ∣ n) ∨
     (z = 5 ∧ n.factorization 5 % 8 = 4 ∧ (n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧ 79 ∣ n ∧ 157 ∣ n ∧ 313 ∣ n) ∨
     (z = 5 ∧ n.factorization 5 % 64 = 0 ∧ 41 ≤ n.factorization 5 ∧
       n.factorization 5 % 256 ≠ 128 ∧ n.factorization 5 % 1024 ≠ 512) ∨
     (z = 11 ∧ n.factorization 11 % 4 = 2 ∧ padicValNat 2 n % 4 = 2 ∧
       padicValNat 2 n % 20 ≠ 10 ∧ padicValNat 2 n % 28 ≠ 14 ∧
       3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 31 ∣ n ∧ 61 ∣ n) ∨
     (z = 181 ∧ n.factorization 181 % 4 = 2 ∧ padicValNat 2 n % 4 = 2 ∧
       padicValNat 2 n % 20 ≠ 10 ∧ padicValNat 2 n % 28 ≠ 14 ∧
       3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 8191 ∣ n ∧ 16381 ∣ n)) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- H2: 11 <= z < 2100, 8 | e, a % 4 = 2, (3, 5, 7) | n, a%20!=10, (z!=29 -> a%28!=14), (not 13|n -> z < 211).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- H3: 5 | n, (a % 8 = 4 and z = 17) or (a % 16 = 8 and z = 257), 64 | e, (3, 5, 7) | n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    ((padicValNat 2 n % 8 = 4 ∧ z = 17) ∨ (padicValNat 2 n % 16 = 8 ∧ z = 257)) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 64 = 0 →
    3 ∣ n → 5 ∣ n → 7 ∣ n →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- H4: not (5 | n), z = 17, a % 8 = 4, 64 | e, (3, 7, 11, 13, 31) | n, >= 2 of (43, 61, 67).
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    ((43 ∣ n ∧ 61 ∣ n) ∨ (43 ∣ n ∧ 67 ∣ n) ∨ (61 ∣ n ∧ 67 ∣ n)) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- Section 0. Shared tpd helper and the verified 8 | e engine.

theorem tpd {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have := one_add_pow_dvd_of_odd_mul (z := 2) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at this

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


-- Section 4. Fast small-prime & Pratt/Lucas primality table (certifying all 439 large primes).

theorem prime_of_no_small_dvd {p : ℕ}
    (hok : (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) = true) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hp2, hplt⟩, hall⟩ := hok
  by_contra hnp
  have hmf_p : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_d : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun he => hnp (he ▸ hmf_p))
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    obtain ⟨m, hm⟩ := hmf_d
    have hm2 : 2 ≤ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | h2
      · omega
      · simp at hm; exact absurd (hm ▸ hmf_p) hnp
      · exact h2
    have hle : p.minFac ≤ m := Nat.minFac_le_of_dvd hm2 ⟨p.minFac, by linarith⟩
    nlinarith
  have hmf_47 : p.minFac < 47 := by nlinarith
  have hmem : p.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ) := by
    have hm2 : 2 ≤ p.minFac := hmf_p.two_le
    interval_cases h : p.minFac <;> first | decide | norm_num at hmf_p
  have hbad := List.all_eq_true.mp hall p.minFac hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hbad
  rcases hbad with hle | hnd
  · omega
  · exact hnd (Nat.mod_eq_zero_of_dvd hmf_d)

theorem not_small_dvd_of_prime {p : ℕ} (hp : p.Prime)
    (ds : List ℕ) (hds : ∀ d ∈ ds, 2 ≤ d) :
    ds.any (fun d => decide (d < p) && (p % d == 0)) = false := by
  rw [Bool.eq_false_iff]; intro h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨d, hdmem, hdlt, hdmod⟩ := h
  have hd2 := hds d hdmem
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | hself <;> omega

theorem prime_of_small_or_big {p : ℕ} {bigP : List ℕ} (hbigP : ∀ q ∈ bigP, q.Prime)
    (hok : ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) || bigP.contains p) = true) : p.Prime := by
  rcases (Bool.or_eq_true _ _).mp hok with hs | hb
  · exact prime_of_no_small_dvd hs
  · exact hbigP p (by simpa [List.contains_eq_mem] using hb)

theorem pow_mod_lsb_aux (p steps : ℕ) (hp : 1 < p) :
    ∀ (res base exp : ℕ), res < p →
      let out := (List.replicate steps ()).foldl
        (fun (s : ℕ × ℕ × ℕ) _ =>
          if s.2.2 == 0 then s else
            ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
             s.2.1 * s.2.1 % p, s.2.2 / 2))
        (res, base, exp)
      out.1 < p ∧ out.1 * out.2.1 ^ out.2.2 ≡ res * base ^ exp [MOD p] := by
  induction steps with
  | zero => intro res base exp hres; exact ⟨hres, Nat.ModEq.refl _⟩
  | succ k ih =>
    intro res base exp hres
    simp only [List.replicate_succ, List.foldl_cons]
    by_cases h0 : exp = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact ih res base 0 hres
    · have h0f : (exp == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : exp % 2 = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        have hstep := ih (res * base % p) (base * base % p) (exp / 2) (Nat.mod_lt _ (by omega))
        refine ⟨hstep.1, hstep.2.trans ?_⟩
        have hbb : (base * base % p) ^ (exp / 2) ≡ (base * base) ^ (exp / 2) [MOD p] :=
          (Nat.mod_modEq (base * base) p).pow _
        have hrb : res * base % p ≡ res * base [MOD p] := Nat.mod_modEq _ p
        have hmul := hrb.mul hbb
        have hexp : (res * base) * (base * base) ^ (exp / 2) = res * base ^ exp := by
          rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']
          congr 1; congr 1; omega
        rwa [hexp] at hmul
      · have h1f : (exp % 2 == 1) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        have hstep := ih res (base * base % p) (exp / 2) hres
        refine ⟨hstep.1, hstep.2.trans ?_⟩
        have hbb : (base * base % p) ^ (exp / 2) ≡ (base * base) ^ (exp / 2) [MOD p] :=
          (Nat.mod_modEq (base * base) p).pow _
        have hmul := (Nat.ModEq.refl res).mul hbb
        have hexp : res * (base * base) ^ (exp / 2) = res * base ^ exp := by
          rw [← sq, ← pow_mul]
          congr 1; congr 1; omega
        rwa [hexp] at hmul

theorem pow_mod_lsb_eq {p a e steps : ℕ} (hp : 1 < p)
    (hdone : ((List.replicate steps ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, e)).2.2 = 0) :
    ((List.replicate steps ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, e)).1 = a ^ e % p := by
  have haux := pow_mod_lsb_aux p steps hp 1 (a % p) e hp
  dsimp only at haux
  rw [hdone, pow_zero, mul_one, one_mul] at haux
  have hmod : _ ≡ a ^ e [MOD p] := haux.2.trans ((Nat.mod_modEq a p).pow e)
  change _ % p = a ^ e % p at hmod
  rwa [Nat.mod_eq_of_lt haux.1] at hmod

theorem prime_of_lucas_lsb {p a : ℕ} (hp2 : 2 ≤ p)
    (hb1_done : ((List.replicate 44 ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, p - 1)).2.2 = 0)
    (hb1_res : ((List.replicate 44 ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, p - 1)).1 = 1)
    (fac : List (ℕ × ℕ))
    (hprod : fac.foldl (fun acc it => acc * it.1 ^ it.2) 1 = p - 1)
    (hfac_p : ∀ it ∈ fac, it.1.Prime)
    (hfac_ok : fac.all (fun it =>
      let out := (List.replicate 44 ()).foldl
        (fun (s : ℕ × ℕ × ℕ) _ =>
          if s.2.2 == 0 then s else
            ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
             s.2.1 * s.2.1 % p, s.2.2 / 2))
        (1, a % p, (p - 1) / it.1)
      (out.2.2 == 0) && (out.1 != 1)) = true) :
    p.Prime := by
  have hp1 : 1 < p := by omega
  have ha1_mod : a ^ (p - 1) % p = 1 := (pow_mod_lsb_eq hp1 hb1_done).symm.trans hb1_res
  have ha1 : (a : ZMod p) ^ (p - 1) = 1 := by
    have hmeq : a ^ (p - 1) ≡ 1 [MOD p] := by rw [Nat.ModEq, ha1_mod, Nat.mod_eq_of_lt hp1]
    have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmeq
    push_cast at this; exact this
  apply lucas_primality p (a : ZMod p) ha1
  intro q hq hqd
  have hmem : ∃ it ∈ fac, it.1 = q := by
    have hd : q ∣ fac.foldl (fun acc it => acc * it.1 ^ it.2) 1 := hprod ▸ hqd
    have haux : ∀ (xs : List (ℕ × ℕ)) (init : ℕ),
        (∀ it ∈ xs, it.1.Prime) →
        q ∣ xs.foldl (fun acc it => acc * it.1 ^ it.2) init →
        q ∣ init ∨ ∃ it ∈ xs, it.1 = q := by
      intro xs
      induction xs with
      | nil => intro init _ h; exact Or.inl h
      | cons x rest ih =>
        intro init hxp h
        simp only [List.foldl_cons] at h
        rcases ih (init * x.1 ^ x.2) (fun it hit => hxp it (List.mem_cons_of_mem x hit)) h with h1 | ⟨it, hit, heq⟩
        · rcases hq.dvd_mul.mp h1 with hi | hx
          · exact Or.inl hi
          · have hqeq := (Nat.prime_dvd_prime_iff_eq hq (hxp x (List.mem_cons_self ..))).mp (hq.dvd_of_dvd_pow hx)
            exact Or.inr ⟨x, List.mem_cons_self .., hqeq.symm⟩
        · exact Or.inr ⟨it, List.mem_cons_of_mem x hit, heq⟩
    rcases haux fac 1 hfac_p hd with h1 | h2
    · exact absurd (Nat.dvd_one.mp h1) hq.ne_one
    · exact h2
  obtain ⟨⟨q0, k0⟩, hmem_fac, heq⟩ := hmem
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hfac_ok (q0, k0) hmem_fac
  dsimp only at hok
  have hok' := (Bool.and_eq_true _ _).mp hok
  have hdone := beq_iff_eq.mp hok'.1
  have hne1 : ((List.replicate 44 ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, (p - 1) / q0)).1 ≠ 1 := by simpa [bne_iff_ne] using hok'.2
  have hmod_ne : a ^ ((p - 1) / q0) % p ≠ 1 := by
    rw [← pow_mod_lsb_eq hp1 hdone]; exact hne1
  intro hbad
  have hmod : a ^ ((p - 1) / q0) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    push_cast; exact hbad
  change a ^ ((p - 1) / q0) % p = 1 % p at hmod
  rw [Nat.mod_eq_of_lt hp1] at hmod
  exact hmod_ne hmod

theorem pratt_chunk_all_prime
    (xs : List (ℕ × ℕ × List (ℕ × ℕ))) (seen : List ℕ)
    (hseen : ∀ q ∈ seen, q.Prime)
    (hok : (xs.foldl (fun (acc : Bool × List ℕ) item =>
      let p := item.1; let a := item.2.1; let fac := item.2.2
      let out1 := (List.replicate 44 ()).foldl
        (fun (s : ℕ × ℕ × ℕ) _ =>
          if s.2.2 == 0 then s else
            ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
             s.2.1 * s.2.1 % p, s.2.2 / 2))
        (1, a % p, p - 1)
      (acc.1 && decide (2 ≤ p) &&
        (out1.2.2 == 0) && (out1.1 == 1) &&
        (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
        fac.all (fun it =>
          let outq := (List.replicate 44 ()).foldl
            (fun (s : ℕ × ℕ × ℕ) _ =>
              if s.2.2 == 0 then s else
                ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
                 s.2.1 * s.2.1 % p, s.2.2 / 2))
            (1, a % p, (p - 1) / it.1)
          ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) && (outq.2.2 == 0) && (outq.1 != 1)),
       p :: acc.2)) (true, seen)).1 = true) :
    ∀ p ∈ xs.map Prod.fst ++ seen, p.Prime := by
  induction xs generalizing seen with
  | nil => simpa using hseen
  | cons item rest ih =>
    rcases item with ⟨p, a, fac⟩
    simp only [List.foldl_cons, Bool.true_and] at hok
    have hstep : (
      let out1 := ((List.replicate 44 ()).foldl
        (fun (s : ℕ × ℕ × ℕ) _ =>
          if s.2.2 == 0 then s else
            ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
             s.2.1 * s.2.1 % p, s.2.2 / 2))
        (1, a % p, p - 1))
      decide (2 ≤ p) &&
        (out1.2.2 == 0) && (out1.1 == 1) &&
        (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
        fac.all (fun it =>
          let outq := ((List.replicate 44 ()).foldl
            (fun (s : ℕ × ℕ × ℕ) _ =>
              if s.2.2 == 0 then s else
                ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
                 s.2.1 * s.2.1 % p, s.2.2 / 2))
            (1, a % p, (p - 1) / it.1))
          ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || seen.contains it.1) && (outq.2.2 == 0) && (outq.1 != 1))) = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      dsimp only at hf' hok
      rw [hf'] at hok
      have hfls : ∀ (ys : List (ℕ × ℕ × List (ℕ × ℕ))) (s : List ℕ),
          (ys.foldl (fun (acc : Bool × List ℕ) item =>
            let p0 := item.1; let a0 := item.2.1; let f0 := item.2.2
            let out1 := (List.replicate 44 ()).foldl
              (fun (s : ℕ × ℕ × ℕ) _ =>
                if s.2.2 == 0 then s else
                  ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p0 else s.1),
                   s.2.1 * s.2.1 % p0, s.2.2 / 2))
              (1, a0 % p0, p0 - 1)
            (acc.1 && decide (2 ≤ p0) &&
              (out1.2.2 == 0) && (out1.1 == 1) &&
              (f0.foldl (fun r it => r * it.1 ^ it.2) 1 == p0 - 1) &&
              f0.all (fun it =>
                let outq := (List.replicate 44 ()).foldl
                  (fun (s : ℕ × ℕ × ℕ) _ =>
                    if s.2.2 == 0 then s else
                      ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p0 else s.1),
                       s.2.1 * s.2.1 % p0, s.2.2 / 2))
                  (1, a0 % p0, (p0 - 1) / it.1)
                ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) && (outq.2.2 == 0) && (outq.1 != 1)),
             p0 :: acc.2)) (false, s)).1 = false := by
        intro ys; induction ys with
        | nil => intro s; rfl
        | cons y ys2 ih2 => intro s; simp only [List.foldl_cons, Bool.false_and]; exact ih2 _
      rw [hfls] at hok; exact Bool.false_ne_true hok
    dsimp only at hstep hok
    rw [hstep] at hok
    have hs1 := (Bool.and_eq_true _ _).mp hstep
    have hs2 := (Bool.and_eq_true _ _).mp hs1.1
    have hs3 := (Bool.and_eq_true _ _).mp hs2.1
    have hs4 := (Bool.and_eq_true _ _).mp hs3.1
    have hfac_all := List.all_eq_true.mp hs1.2
    have hpp : p.Prime := prime_of_lucas_lsb (decide_eq_true_eq.mp hs4.1)
      (beq_iff_eq.mp hs4.2) (beq_iff_eq.mp hs3.2) fac (beq_iff_eq.mp hs2.2)
      (fun it hit => by
        have h1 := (Bool.and_eq_true _ _).mp (hfac_all it hit)
        have h2 := (Bool.and_eq_true _ _).mp h1.1
        exact prime_of_small_or_big hseen h2.1)
      (List.all_eq_true.mpr fun it hit => by
        have h1 := (Bool.and_eq_true _ _).mp (hfac_all it hit)
        have h2 := (Bool.and_eq_true _ _).mp h1.1
        exact (Bool.and_eq_true _ _).mpr ⟨h2.2, h1.2⟩)
    have hseen' : ∀ q ∈ p :: seen, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqs
      · exact hpp
      · exact hseen q hqs
    have hres := ih (p :: seen) hseen' hok
    intro q hq
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hq
    apply hres
    simp only [List.mem_append, List.mem_cons]
    rcases hq with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem pratt_all_prime : ∀ p ∈ ([19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877] : List ℕ), p.Prime := by
  let step : (Bool × List ℕ) → (ℕ × ℕ × List (ℕ × ℕ)) → (Bool × List ℕ) :=
    fun acc item =>
      let p := item.1; let a := item.2.1; let fac := item.2.2
      let out1 := (List.replicate 44 ()).foldl
        (fun (s : ℕ × ℕ × ℕ) _ =>
          if s.2.2 == 0 then s else
            ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
             s.2.1 * s.2.1 % p, s.2.2 / 2))
        (1, a % p, p - 1)
      (acc.1 && decide (2 ≤ p) &&
        (out1.2.2 == 0) && (out1.1 == 1) &&
        (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
        fac.all (fun it =>
          let outq := (List.replicate 44 ()).foldl
            (fun (s : ℕ × ℕ × ℕ) _ =>
              if s.2.2 == 0 then s else
                ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
                 s.2.1 * s.2.1 % p, s.2.2 / 2))
            (1, a % p, (p - 1) / it.1)
          ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) && (outq.2.2 == 0) && (outq.1 != 1)),
       p :: acc.2)
  let pt1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2239, 3, [(2, 1), (3, 1), (373, 1)]),
    (2281, 7, [(2, 3), (3, 1), (5, 1), (19, 1)]),
    (2311, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
    (2377, 5, [(2, 3), (3, 3), (11, 1)]),
    (2393, 3, [(2, 3), (13, 1), (23, 1)]),
    (2437, 2, [(2, 2), (3, 1), (7, 1), (29, 1)]),
    (2441, 6, [(2, 3), (5, 1), (61, 1)]),
    (2447, 5, [(2, 1), (1223, 1)]),
    (2521, 17, [(2, 3), (3, 2), (5, 1), (7, 1)]),
    (2549, 2, [(2, 2), (7, 2), (13, 1)]),
    (2551, 6, [(2, 1), (3, 1), (5, 2), (17, 1)]),
    (2657, 3, [(2, 5), (83, 1)]),
    (2689, 19, [(2, 7), (3, 1), (7, 1)]),
    (2693, 2, [(2, 2), (673, 1)]),
    (2711, 7, [(2, 1), (5, 1), (271, 1)]),
    (2729, 3, [(2, 3), (11, 1), (31, 1)]),
    (2789, 2, [(2, 2), (17, 1), (41, 1)]),
    (2819, 2, [(2, 1), (1409, 1)]),
    (2897, 3, [(2, 4), (181, 1)]),
    (2957, 2, [(2, 2), (739, 1)]),
    (3001, 14, [(2, 3), (3, 1), (5, 3)]),
    (3037, 2, [(2, 2), (3, 1), (11, 1), (23, 1)]),
    (3049, 11, [(2, 3), (3, 1), (127, 1)]),
    (3121, 7, [(2, 4), (3, 1), (5, 1), (13, 1)]),
    (3181, 7, [(2, 2), (3, 1), (5, 1), (53, 1)]),
    (3187, 2, [(2, 1), (3, 3), (59, 1)]),
    (3209, 3, [(2, 3), (401, 1)]),
    (3217, 5, [(2, 4), (3, 1), (67, 1)]),
    (3301, 6, [(2, 2), (3, 1), (5, 2), (11, 1)]),
    (3407, 5, [(2, 1), (13, 1), (131, 1)]),
    (3449, 3, [(2, 3), (431, 1)]),
    (3457, 7, [(2, 7), (3, 3)]),
    (3461, 2, [(2, 2), (5, 1), (173, 1)]),
    (3499, 2, [(2, 1), (3, 1), (11, 1), (53, 1)]),
    (3511, 7, [(2, 1), (3, 3), (5, 1), (13, 1)]),
    (3529, 17, [(2, 3), (3, 2), (7, 2)]),
    (3593, 3, [(2, 3), (449, 1)]),
    (3607, 5, [(2, 1), (3, 1), (601, 1)]),
    (3697, 5, [(2, 4), (3, 1), (7, 1), (11, 1)]),
    (3709, 2, [(2, 2), (3, 2), (103, 1)]),
    (3769, 7, [(2, 3), (3, 1), (157, 1)]),
    (3863, 5, [(2, 1), (1931, 1)]),
    (3877, 2, [(2, 2), (3, 1), (17, 1), (19, 1)]),
    (3881, 13, [(2, 3), (5, 1), (97, 1)]),
    (4007, 5, [(2, 1), (2003, 1)]),
    (4133, 2, [(2, 2), (1033, 1)]),
    (4153, 5, [(2, 3), (3, 1), (173, 1)]),
    (4201, 11, [(2, 3), (3, 1), (5, 2), (7, 1)]),
    (4567, 3, [(2, 1), (3, 1), (761, 1)]),
    (4583, 5, [(2, 1), (29, 1), (79, 1)]),
    (4621, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]),
    (4639, 3, [(2, 1), (3, 1), (773, 1)]),
    (4721, 6, [(2, 4), (5, 1), (59, 1)]),
    (4793, 3, [(2, 3), (599, 1)]),
    (4831, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]),
    (4877, 2, [(2, 2), (23, 1), (53, 1)])
  ]
  let s1 : List ℕ := pt1.map Prod.fst ++ []
  let pt2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (4951, 6, [(2, 1), (3, 2), (5, 2), (11, 1)]),
    (4957, 2, [(2, 2), (3, 1), (7, 1), (59, 1)]),
    (4973, 2, [(2, 2), (11, 1), (113, 1)]),
    (5099, 2, [(2, 1), (2549, 1)]),
    (5101, 6, [(2, 2), (3, 1), (5, 2), (17, 1)]),
    (5153, 5, [(2, 5), (7, 1), (23, 1)]),
    (5261, 2, [(2, 2), (5, 1), (263, 1)]),
    (5387, 2, [(2, 1), (2693, 1)]),
    (5689, 11, [(2, 3), (3, 2), (79, 1)]),
    (5749, 2, [(2, 2), (3, 1), (479, 1)]),
    (6211, 2, [(2, 1), (3, 3), (5, 1), (23, 1)]),
    (6353, 3, [(2, 4), (397, 1)]),
    (6373, 2, [(2, 2), (3, 3), (59, 1)]),
    (6619, 2, [(2, 1), (3, 1), (1103, 1)]),
    (6703, 5, [(2, 1), (3, 1), (1117, 1)]),
    (6793, 10, [(2, 3), (3, 1), (283, 1)]),
    (6917, 2, [(2, 2), (7, 1), (13, 1), (19, 1)]),
    (6971, 2, [(2, 1), (5, 1), (17, 1), (41, 1)]),
    (6977, 3, [(2, 6), (109, 1)]),
    (7001, 3, [(2, 3), (5, 3), (7, 1)]),
    (7057, 5, [(2, 4), (3, 2), (7, 2)]),
    (7193, 3, [(2, 3), (29, 1), (31, 1)]),
    (7213, 5, [(2, 2), (3, 1), (601, 1)]),
    (7219, 2, [(2, 1), (3, 2), (401, 1)]),
    (7321, 7, [(2, 3), (3, 1), (5, 1), (61, 1)]),
    (7331, 2, [(2, 1), (5, 1), (733, 1)]),
    (7369, 7, [(2, 3), (3, 1), (307, 1)]),
    (7433, 3, [(2, 3), (929, 1)]),
    (7537, 7, [(2, 4), (3, 1), (157, 1)]),
    (7669, 2, [(2, 2), (3, 3), (71, 1)]),
    (7673, 3, [(2, 3), (7, 1), (137, 1)]),
    (7753, 10, [(2, 3), (3, 1), (17, 1), (19, 1)]),
    (7937, 3, [(2, 8), (31, 1)]),
    (8009, 3, [(2, 3), (7, 1), (11, 1), (13, 1)]),
    (8191, 17, [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]),
    (8269, 2, [(2, 2), (3, 1), (13, 1), (53, 1)]),
    (8291, 2, [(2, 1), (5, 1), (829, 1)]),
    (8539, 2, [(2, 1), (3, 1), (1423, 1)]),
    (8581, 6, [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]),
    (8929, 11, [(2, 5), (3, 2), (31, 1)]),
    (9257, 3, [(2, 3), (13, 1), (89, 1)]),
    (9337, 5, [(2, 3), (3, 1), (389, 1)]),
    (9491, 2, [(2, 1), (5, 1), (13, 1), (73, 1)]),
    (9661, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]),
    (9901, 2, [(2, 2), (3, 2), (5, 2), (11, 1)]),
    (10267, 2, [(2, 1), (3, 1), (29, 1), (59, 1)]),
    (10477, 2, [(2, 2), (3, 3), (97, 1)]),
    (10753, 11, [(2, 9), (3, 1), (7, 1)]),
    (11257, 10, [(2, 3), (3, 1), (7, 1), (67, 1)]),
    (11393, 3, [(2, 7), (89, 1)]),
    (11833, 5, [(2, 3), (3, 1), (17, 1), (29, 1)]),
    (12041, 3, [(2, 3), (5, 1), (7, 1), (43, 1)]),
    (12049, 13, [(2, 4), (3, 1), (251, 1)]),
    (12421, 7, [(2, 2), (3, 3), (5, 1), (23, 1)]),
    (12583, 5, [(2, 1), (3, 3), (233, 1)]),
    (12829, 2, [(2, 2), (3, 1), (1069, 1)])
  ]
  let s2 : List ℕ := pt2.map Prod.fst ++ s1
  let pt3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (13001, 3, [(2, 3), (5, 3), (13, 1)]),
    (13469, 2, [(2, 2), (7, 1), (13, 1), (37, 1)]),
    (13513, 5, [(2, 3), (3, 1), (563, 1)]),
    (13633, 5, [(2, 6), (3, 1), (71, 1)]),
    (13669, 6, [(2, 2), (3, 1), (17, 1), (67, 1)]),
    (13913, 3, [(2, 3), (37, 1), (47, 1)]),
    (14281, 19, [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]),
    (14669, 2, [(2, 2), (19, 1), (193, 1)]),
    (14737, 10, [(2, 4), (3, 1), (307, 1)]),
    (15217, 10, [(2, 4), (3, 1), (317, 1)]),
    (15427, 2, [(2, 1), (3, 2), (857, 1)]),
    (15619, 7, [(2, 1), (3, 1), (19, 1), (137, 1)]),
    (15737, 3, [(2, 3), (7, 1), (281, 1)]),
    (15761, 3, [(2, 4), (5, 1), (197, 1)]),
    (16363, 2, [(2, 1), (3, 4), (101, 1)]),
    (16381, 2, [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1)]),
    (16481, 6, [(2, 5), (5, 1), (103, 1)]),
    (17029, 10, [(2, 2), (3, 2), (11, 1), (43, 1)]),
    (17033, 3, [(2, 3), (2129, 1)]),
    (17077, 2, [(2, 2), (3, 1), (1423, 1)]),
    (17393, 3, [(2, 4), (1087, 1)]),
    (17449, 14, [(2, 3), (3, 1), (727, 1)]),
    (17929, 11, [(2, 3), (3, 3), (83, 1)]),
    (18121, 23, [(2, 3), (3, 1), (5, 1), (151, 1)]),
    (18749, 2, [(2, 2), (43, 1), (109, 1)]),
    (19457, 3, [(2, 10), (19, 1)]),
    (19801, 13, [(2, 3), (3, 2), (5, 2), (11, 1)]),
    (20143, 5, [(2, 1), (3, 3), (373, 1)]),
    (20407, 5, [(2, 1), (3, 1), (19, 1), (179, 1)]),
    (20443, 2, [(2, 1), (3, 1), (3407, 1)]),
    (20533, 2, [(2, 2), (3, 1), (29, 1), (59, 1)]),
    (20963, 2, [(2, 1), (47, 1), (223, 1)]),
    (21169, 13, [(2, 4), (3, 3), (7, 2)]),
    (22453, 5, [(2, 2), (3, 1), (1871, 1)]),
    (23599, 3, [(2, 1), (3, 3), (19, 1), (23, 1)]),
    (23977, 5, [(2, 3), (3, 4), (37, 1)]),
    (24043, 2, [(2, 1), (3, 1), (4007, 1)]),
    (24097, 5, [(2, 5), (3, 1), (251, 1)]),
    (24907, 2, [(2, 1), (3, 1), (7, 1), (593, 1)]),
    (25301, 3, [(2, 2), (5, 2), (11, 1), (23, 1)]),
    (25657, 5, [(2, 3), (3, 1), (1069, 1)]),
    (25673, 3, [(2, 3), (3209, 1)]),
    (25867, 2, [(2, 1), (3, 3), (479, 1)]),
    (26017, 5, [(2, 5), (3, 1), (271, 1)]),
    (26021, 2, [(2, 2), (5, 1), (1301, 1)]),
    (26113, 7, [(2, 9), (3, 1), (17, 1)]),
    (26813, 2, [(2, 2), (6703, 1)]),
    (26849, 3, [(2, 5), (839, 1)]),
    (27109, 7, [(2, 2), (3, 3), (251, 1)]),
    (27329, 3, [(2, 6), (7, 1), (61, 1)]),
    (27337, 5, [(2, 3), (3, 1), (17, 1), (67, 1)]),
    (27793, 5, [(2, 4), (3, 2), (193, 1)]),
    (27817, 5, [(2, 3), (3, 1), (19, 1), (61, 1)]),
    (27883, 3, [(2, 1), (3, 2), (1549, 1)]),
    (28433, 3, [(2, 4), (1777, 1)]),
    (28837, 2, [(2, 2), (3, 4), (89, 1)])
  ]
  let s3 : List ℕ := pt3.map Prod.fst ++ s2
  let pt4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (29921, 3, [(2, 5), (5, 1), (11, 1), (17, 1)]),
    (30593, 3, [(2, 7), (239, 1)]),
    (30677, 2, [(2, 2), (7669, 1)]),
    (30713, 3, [(2, 3), (11, 1), (349, 1)]),
    (30853, 2, [(2, 2), (3, 2), (857, 1)]),
    (31649, 3, [(2, 5), (23, 1), (43, 1)]),
    (33937, 5, [(2, 4), (3, 1), (7, 1), (101, 1)]),
    (34033, 7, [(2, 4), (3, 1), (709, 1)]),
    (34057, 5, [(2, 3), (3, 2), (11, 1), (43, 1)]),
    (34141, 2, [(2, 2), (3, 1), (5, 1), (569, 1)]),
    (34457, 3, [(2, 3), (59, 1), (73, 1)]),
    (34519, 3, [(2, 1), (3, 1), (11, 1), (523, 1)]),
    (35911, 12, [(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)]),
    (36713, 3, [(2, 3), (13, 1), (353, 1)]),
    (36721, 37, [(2, 4), (3, 3), (5, 1), (17, 1)]),
    (37963, 2, [(2, 1), (3, 3), (19, 1), (37, 1)]),
    (38069, 2, [(2, 2), (31, 1), (307, 1)]),
    (39089, 3, [(2, 4), (7, 1), (349, 1)]),
    (39157, 6, [(2, 2), (3, 1), (13, 1), (251, 1)]),
    (39937, 5, [(2, 10), (3, 1), (13, 1)]),
    (40813, 2, [(2, 2), (3, 1), (19, 1), (179, 1)]),
    (41761, 19, [(2, 5), (3, 2), (5, 1), (29, 1)]),
    (41927, 5, [(2, 1), (20963, 1)]),
    (42433, 10, [(2, 6), (3, 1), (13, 1), (17, 1)]),
    (42641, 3, [(2, 4), (5, 1), (13, 1), (41, 1)]),
    (45293, 2, [(2, 2), (13, 2), (67, 1)]),
    (45523, 2, [(2, 1), (3, 4), (281, 1)]),
    (45833, 5, [(2, 3), (17, 1), (337, 1)]),
    (46649, 15, [(2, 3), (7, 3), (17, 1)]),
    (48973, 5, [(2, 2), (3, 1), (7, 1), (11, 1), (53, 1)]),
    (50023, 3, [(2, 1), (3, 2), (7, 1), (397, 1)]),
    (53569, 19, [(2, 6), (3, 3), (31, 1)]),
    (53699, 2, [(2, 1), (26849, 1)]),
    (54217, 5, [(2, 3), (3, 3), (251, 1)]),
    (54673, 5, [(2, 4), (3, 1), (17, 1), (67, 1)]),
    (55633, 5, [(2, 4), (3, 1), (19, 1), (61, 1)]),
    (56093, 2, [(2, 2), (37, 1), (379, 1)]),
    (56099, 2, [(2, 1), (7, 1), (4007, 1)]),
    (56167, 3, [(2, 1), (3, 1), (11, 1), (23, 1), (37, 1)]),
    (56957, 2, [(2, 2), (29, 1), (491, 1)]),
    (57697, 5, [(2, 5), (3, 1), (601, 1)]),
    (58567, 6, [(2, 1), (3, 1), (43, 1), (227, 1)]),
    (59417, 3, [(2, 3), (7, 1), (1061, 1)]),
    (59753, 5, [(2, 3), (7, 1), (11, 1), (97, 1)]),
    (60257, 3, [(2, 5), (7, 1), (269, 1)]),
    (60901, 2, [(2, 2), (3, 1), (5, 2), (7, 1), (29, 1)]),
    (61381, 6, [(2, 2), (3, 2), (5, 1), (11, 1), (31, 1)]),
    (63521, 3, [(2, 5), (5, 1), (397, 1)]),
    (65537, 3, [(2, 16)]),
    (66821, 2, [(2, 2), (5, 1), (13, 1), (257, 1)]),
    (67733, 2, [(2, 2), (7, 1), (41, 1), (59, 1)]),
    (68207, 5, [(2, 1), (67, 1), (509, 1)]),
    (68281, 7, [(2, 3), (3, 1), (5, 1), (569, 1)]),
    (69497, 3, [(2, 3), (7, 1), (17, 1), (73, 1)]),
    (71821, 2, [(2, 2), (3, 3), (5, 1), (7, 1), (19, 1)]),
    (75277, 2, [(2, 2), (3, 3), (17, 1), (41, 1)])
  ]
  let s4 : List ℕ := pt4.map Prod.fst ++ s3
  let pt5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (76913, 3, [(2, 4), (11, 1), (19, 1), (23, 1)]),
    (77969, 3, [(2, 4), (11, 1), (443, 1)]),
    (81569, 3, [(2, 5), (2549, 1)]),
    (81649, 11, [(2, 4), (3, 6), (7, 1)]),
    (83641, 7, [(2, 3), (3, 1), (5, 1), (17, 1), (41, 1)]),
    (85751, 14, [(2, 1), (5, 3), (7, 3)]),
    (87797, 2, [(2, 2), (47, 1), (467, 1)]),
    (89681, 3, [(2, 4), (5, 1), (19, 1), (59, 1)]),
    (90821, 3, [(2, 2), (5, 1), (19, 1), (239, 1)]),
    (93553, 5, [(2, 4), (3, 1), (1949, 1)]),
    (94849, 7, [(2, 7), (3, 1), (13, 1), (19, 1)]),
    (99401, 3, [(2, 3), (5, 2), (7, 1), (71, 1)]),
    (100801, 11, [(2, 6), (3, 2), (5, 2), (7, 1)]),
    (106261, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1)]),
    (107137, 10, [(2, 7), (3, 3), (31, 1)]),
    (109609, 14, [(2, 3), (3, 1), (4567, 1)]),
    (112997, 2, [(2, 2), (13, 1), (41, 1), (53, 1)]),
    (117133, 2, [(2, 2), (3, 1), (43, 1), (227, 1)]),
    (121661, 2, [(2, 2), (5, 1), (7, 1), (11, 1), (79, 1)]),
    (122761, 13, [(2, 3), (3, 2), (5, 1), (11, 1), (31, 1)]),
    (124769, 3, [(2, 5), (7, 1), (557, 1)]),
    (131849, 3, [(2, 3), (16481, 1)]),
    (132961, 7, [(2, 5), (3, 1), (5, 1), (277, 1)]),
    (135257, 5, [(2, 3), (11, 1), (29, 1), (53, 1)]),
    (135721, 7, [(2, 3), (3, 2), (5, 1), (13, 1), (29, 1)]),
    (136531, 2, [(2, 1), (3, 2), (5, 1), (37, 1), (41, 1)]),
    (139921, 7, [(2, 4), (3, 1), (5, 1), (11, 1), (53, 1)]),
    (140897, 5, [(2, 5), (7, 1), (17, 1), (37, 1)]),
    (146603, 2, [(2, 1), (23, 1), (3187, 1)]),
    (147137, 3, [(2, 6), (11, 2), (19, 1)]),
    (151537, 20, [(2, 4), (3, 1), (7, 1), (11, 1), (41, 1)]),
    (155201, 3, [(2, 6), (5, 2), (97, 1)]),
    (161881, 21, [(2, 3), (3, 1), (5, 1), (19, 1), (71, 1)]),
    (163021, 6, [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (19, 1)]),
    (164299, 2, [(2, 1), (3, 1), (139, 1), (197, 1)]),
    (178817, 3, [(2, 7), (11, 1), (127, 1)]),
    (186869, 2, [(2, 2), (11, 1), (31, 1), (137, 1)]),
    (199081, 17, [(2, 3), (3, 2), (5, 1), (7, 1), (79, 1)]),
    (201209, 3, [(2, 3), (7, 1), (3593, 1)]),
    (202493, 2, [(2, 2), (23, 1), (31, 1), (71, 1)]),
    (205441, 13, [(2, 7), (3, 1), (5, 1), (107, 1)]),
    (209381, 3, [(2, 2), (5, 1), (19, 2), (29, 1)]),
    (218461, 6, [(2, 2), (3, 1), (5, 1), (11, 1), (331, 1)]),
    (223063, 3, [(2, 1), (3, 1), (7, 1), (47, 1), (113, 1)]),
    (227147, 2, [(2, 1), (137, 1), (829, 1)]),
    (245521, 14, [(2, 4), (3, 2), (5, 1), (11, 1), (31, 1)]),
    (273061, 2, [(2, 2), (3, 2), (5, 1), (37, 1), (41, 1)]),
    (276151, 6, [(2, 1), (3, 1), (5, 2), (7, 1), (263, 1)]),
    (276557, 2, [(2, 2), (7, 2), (17, 1), (83, 1)]),
    (277889, 3, [(2, 7), (13, 1), (167, 1)]),
    (282001, 17, [(2, 4), (3, 1), (5, 3), (47, 1)]),
    (301993, 5, [(2, 3), (3, 1), (12583, 1)]),
    (302513, 3, [(2, 4), (7, 1), (37, 1), (73, 1)]),
    (303073, 5, [(2, 5), (3, 1), (7, 1), (11, 1), (41, 1)]),
    (307301, 2, [(2, 2), (5, 2), (7, 1), (439, 1)]),
    (324361, 13, [(2, 3), (3, 2), (5, 1), (17, 1), (53, 1)])
  ]
  let s5 : List ℕ := pt5.map Prod.fst ++ s4
  let pt6 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (335021, 2, [(2, 2), (5, 1), (7, 1), (2393, 1)]),
    (337021, 10, [(2, 2), (3, 1), (5, 1), (41, 1), (137, 1)]),
    (341141, 2, [(2, 2), (5, 1), (37, 1), (461, 1)]),
    (353641, 11, [(2, 3), (3, 1), (5, 1), (7, 1), (421, 1)]),
    (373649, 3, [(2, 4), (11, 2), (193, 1)]),
    (388081, 39, [(2, 4), (3, 2), (5, 1), (7, 2), (11, 1)]),
    (389273, 6, [(2, 3), (13, 1), (19, 1), (197, 1)]),
    (389569, 7, [(2, 6), (3, 1), (2029, 1)]),
    (394817, 3, [(2, 6), (31, 1), (199, 1)]),
    (400927, 5, [(2, 1), (3, 1), (66821, 1)]),
    (401201, 6, [(2, 4), (5, 2), (17, 1), (59, 1)]),
    (431521, 7, [(2, 5), (3, 1), (5, 1), (29, 1), (31, 1)]),
    (433889, 12, [(2, 5), (7, 1), (13, 1), (149, 1)]),
    (461393, 3, [(2, 4), (28837, 1)]),
    (480143, 5, [(2, 1), (13, 1), (59, 1), (313, 1)]),
    (491041, 7, [(2, 5), (3, 2), (5, 1), (11, 1), (31, 1)]),
    (531481, 13, [(2, 3), (3, 1), (5, 1), (43, 1), (103, 1)]),
    (539761, 7, [(2, 4), (3, 1), (5, 1), (13, 1), (173, 1)]),
    (552301, 6, [(2, 2), (3, 1), (5, 2), (7, 1), (263, 1)]),
    (563081, 6, [(2, 3), (5, 1), (7, 1), (2011, 1)]),
    (571381, 2, [(2, 2), (3, 1), (5, 1), (89, 1), (107, 1)]),
    (587281, 13, [(2, 4), (3, 1), (5, 1), (2447, 1)]),
    (595141, 6, [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (109, 1)]),
    (597769, 19, [(2, 3), (3, 1), (24907, 1)]),
    (610081, 7, [(2, 5), (3, 1), (5, 1), (31, 1), (41, 1)]),
    (637321, 7, [(2, 3), (3, 1), (5, 1), (47, 1), (113, 1)]),
    (662401, 7, [(2, 7), (3, 2), (5, 2), (23, 1)]),
    (685621, 2, [(2, 2), (3, 2), (5, 1), (13, 1), (293, 1)]),
    (686009, 3, [(2, 3), (85751, 1)]),
    (696617, 3, [(2, 3), (19, 1), (4583, 1)]),
    (697381, 6, [(2, 2), (3, 1), (5, 1), (59, 1), (197, 1)]),
    (735949, 2, [(2, 2), (3, 2), (20443, 1)]),
    (747763, 3, [(2, 1), (3, 1), (17, 1), (7331, 1)]),
    (779353, 10, [(2, 3), (3, 1), (7, 1), (4639, 1)]),
    (838141, 2, [(2, 2), (3, 1), (5, 1), (61, 1), (229, 1)]),
    (903451, 2, [(2, 1), (3, 1), (5, 2), (19, 1), (317, 1)]),
    (926161, 14, [(2, 4), (3, 1), (5, 1), (17, 1), (227, 1)]),
    (949651, 2, [(2, 1), (3, 1), (5, 2), (13, 1), (487, 1)]),
    (1035361, 19, [(2, 5), (3, 2), (5, 1), (719, 1)]),
    (1064341, 10, [(2, 2), (3, 6), (5, 1), (73, 1)]),
    (1108561, 14, [(2, 4), (3, 1), (5, 1), (31, 1), (149, 1)]),
    (1123501, 2, [(2, 2), (3, 1), (5, 3), (7, 1), (107, 1)]),
    (1171981, 2, [(2, 2), (3, 2), (5, 1), (17, 1), (383, 1)]),
    (1460341, 14, [(2, 2), (3, 2), (5, 1), (7, 1), (19, 1), (61, 1)]),
    (1515541, 2, [(2, 2), (3, 1), (5, 1), (13, 1), (29, 1), (67, 1)]),
    (1639861, 10, [(2, 2), (3, 1), (5, 1), (151, 1), (181, 1)]),
    (1676281, 7, [(2, 3), (3, 1), (5, 1), (61, 1), (229, 1)]),
    (1721441, 3, [(2, 5), (5, 1), (7, 1), (29, 1), (53, 1)]),
    (1750267, 3, [(2, 1), (3, 2), (7, 1), (29, 1), (479, 1)]),
    (1806901, 10, [(2, 2), (3, 1), (5, 2), (19, 1), (317, 1)]),
    (1817177, 3, [(2, 3), (227147, 1)]),
    (1873513, 7, [(2, 3), (3, 2), (26021, 1)]),
    (1899301, 2, [(2, 2), (3, 1), (5, 2), (13, 1), (487, 1)]),
    (2080423, 3, [(2, 1), (3, 2), (41, 1), (2819, 1)]),
    (3183673, 5, [(2, 3), (3, 1), (109, 1), (1217, 1)]),
    (3350209, 13, [(2, 6), (3, 1), (17449, 1)])
  ]
  let s6 : List ℕ := pt6.map Prod.fst ++ s5
  let pt7 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (6700417, 5, [(2, 7), (3, 1), (17449, 1)]),
    (6922921, 7, [(2, 3), (3, 1), (5, 1), (31, 1), (1861, 1)]),
    (9485321, 6, [(2, 3), (5, 1), (13, 1), (17, 1), (29, 1), (37, 1)]),
    (9602861, 2, [(2, 2), (5, 1), (480143, 1)]),
    (10316017, 5, [(2, 4), (3, 2), (71, 1), (1009, 1)]),
    (11384189, 2, [(2, 2), (53, 1), (53699, 1)]),
    (12705841, 13, [(2, 4), (3, 2), (5, 1), (7, 1), (2521, 1)]),
    (14199121, 7, [(2, 4), (3, 2), (5, 1), (13, 1), (37, 1), (41, 1)]),
    (16230041, 6, [(2, 3), (5, 1), (47, 1), (89, 1), (97, 1)]),
    (16718809, 22, [(2, 3), (3, 1), (696617, 1)]),
    (17981947, 2, [(2, 1), (3, 3), (53, 1), (61, 1), (103, 1)]),
    (28137721, 21, [(2, 3), (3, 1), (5, 1), (13, 1), (17, 1), (1061, 1)]),
    (30513097, 7, [(2, 3), (3, 2), (17, 1), (97, 1), (257, 1)]),
    (56008543, 3, [(2, 1), (3, 1), (19, 1), (23, 1), (41, 1), (521, 1)]),
    (56275441, 7, [(2, 4), (3, 1), (5, 1), (13, 1), (17, 1), (1061, 1)]),
    (81523681, 22, [(2, 5), (3, 1), (5, 1), (7, 1), (19, 1), (1277, 1)]),
    (102493609, 23, [(2, 3), (3, 1), (7, 1), (610081, 1)]),
    (126667477, 2, [(2, 2), (3, 4), (13, 1), (17, 1), (29, 1), (61, 1)]),
    (220899323, 2, [(2, 1), (7, 1), (29, 1), (101, 1), (5387, 1)]),
    (221945579, 2, [(2, 1), (1627, 1), (68207, 1)]),
    (432599183, 5, [(2, 1), (19, 1), (11384189, 1)]),
    (506669909, 2, [(2, 2), (126667477, 1)]),
    (508142377, 5, [(2, 3), (3, 3), (7, 1), (17, 1), (53, 1), (373, 1)]),
    (540070579, 2, [(2, 1), (3, 4), (863, 1), (3863, 1)]),
    (604931233, 10, [(2, 5), (3, 1), (2131, 1), (2957, 1)]),
    (655342169, 3, [(2, 3), (13, 1), (2131, 1), (2957, 1)]),
    (727426751, 7, [(2, 1), (5, 3), (23, 1), (73, 1), (1733, 1)]),
    (784119601, 13, [(2, 4), (3, 2), (5, 2), (11, 1), (19801, 1)]),
    (1029492691, 2, [(2, 1), (3, 1), (5, 1), (1319, 1), (26017, 1)]),
    (1200229417, 5, [(2, 3), (3, 2), (43, 1), (139, 1), (2789, 1)]),
    (1351728281, 3, [(2, 3), (5, 1), (7, 1), (29, 1), (61, 1), (2729, 1)]),
    (1591050761, 3, [(2, 3), (5, 1), (13, 1), (23, 1), (151, 1), (881, 1)]),
    (1984563001, 29, [(2, 3), (3, 2), (5, 3), (7, 1), (17, 2), (109, 1)]),
    (2157833641, 7, [(2, 3), (3, 1), (5, 1), (17981947, 1)]),
    (2299999841, 6, [(2, 5), (5, 1), (137, 1), (317, 1), (331, 1)]),
    (2653804721, 6, [(2, 4), (5, 1), (7, 3), (17, 1), (5689, 1)]),
    (3534389167, 6, [(2, 1), (3, 1), (7, 1), (11, 1), (61, 1), (83, 1), (1511, 1)]),
    (3852708091, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1), (41, 1), (2141, 1)]),
    (4156262713, 5, [(2, 3), (3, 3), (7, 3), (56099, 1)]),
    (4315667281, 22, [(2, 4), (3, 1), (5, 1), (17981947, 1)]),
    (4798962481, 14, [(2, 4), (3, 1), (5, 1), (13, 1), (97, 1), (101, 1), (157, 1)]),
    (5049019561, 7, [(2, 3), (3, 1), (5, 1), (13, 1), (53, 1), (79, 1), (773, 1)]),
    (6448958881, 33, [(2, 5), (3, 1), (5, 1), (7, 1), (13, 2), (41, 1), (277, 1)]),
    (6921586927, 5, [(2, 1), (3, 2), (23, 1), (16718809, 1)]),
    (7705416181, 24, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1), (41, 1), (2141, 1)]),
    (7763701441, 14, [(2, 6), (3, 1), (5, 1), (11, 1), (17, 1), (59, 1), (733, 1)]),
    (8181637573, 2, [(2, 2), (3, 1), (71, 1), (9602861, 1)]),
    (11488517041, 38, [(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (97, 1)]),
    (13843173853, 2, [(2, 2), (3, 2), (23, 1), (16718809, 1)]),
    (15410832361, 13, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1), (41, 1), (2141, 1)]),
    (15728212057, 11, [(2, 3), (3, 1), (655342169, 1)]),
    (16003388521, 11, [(2, 3), (3, 2), (5, 1), (7, 1), (251, 1), (25301, 1)]),
    (16867864003, 2, [(2, 1), (3, 1), (11, 1), (15619, 1), (16363, 1)]),
    (16969333201, 13, [(2, 4), (3, 1), (5, 2), (19, 1), (101, 1), (7369, 1)]),
    (17253574561, 7, [(2, 5), (3, 3), (5, 1), (43, 1), (293, 1), (317, 1)]),
    (17404710161, 3, [(2, 4), (5, 1), (17, 1), (109, 1), (137, 1), (857, 1)])
  ]
  let s7 : List ℕ := pt7.map Prod.fst ++ s6
  let pt8 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (19659695017, 10, [(2, 3), (3, 1), (13, 1), (17, 1), (467, 1), (7937, 1)]),
    (20321481601, 13, [(2, 7), (3, 2), (5, 2), (7, 1), (100801, 1)]),
    (22977034081, 31, [(2, 5), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (97, 1)]),
    (26321586241, 13, [(2, 6), (3, 1), (5, 1), (89, 1), (239, 1), (1289, 1)]),
    (28124567281, 11, [(2, 4), (3, 5), (5, 1), (37, 1), (61, 1), (641, 1)]),
    (32006777041, 11, [(2, 4), (3, 2), (5, 1), (7, 1), (251, 1), (25301, 1)]),
    (33572023273, 5, [(2, 3), (3, 2), (1163, 1), (400927, 1)]),
    (33938666401, 29, [(2, 5), (3, 1), (5, 2), (19, 1), (101, 1), (7369, 1)]),
    (34445328457, 15, [(2, 3), (3, 1), (7, 1), (11, 2), (19, 1), (101, 1), (883, 1)]),
    (37409056921, 7, [(2, 3), (3, 2), (5, 1), (17, 1), (29, 1), (131, 1), (1609, 1)]),
    (38506913083, 2, [(2, 1), (3, 3), (11, 1), (41, 1), (67, 1), (23599, 1)]),
    (42585348521, 12, [(2, 3), (5, 1), (11, 1), (13, 1), (31, 1), (137, 1), (1753, 1)]),
    (67877332801, 14, [(2, 6), (3, 1), (5, 2), (19, 1), (101, 1), (7369, 1)]),
    (70601170681, 7, [(2, 3), (3, 2), (5, 1), (17, 1), (53, 1), (307, 1), (709, 1)]),
    (85470037801, 26, [(2, 3), (3, 1), (5, 2), (7, 1), (23, 1), (107, 1), (8269, 1)]),
    (98831298337, 5, [(2, 5), (3, 1), (1029492691, 1)]),
    (105032736121, 7, [(2, 3), (3, 1), (5, 1), (13, 2), (113, 1), (45833, 1)]),
    (108062830537, 5, [(2, 3), (3, 1), (30713, 1), (146603, 1)]),
    (108149228461, 26, [(2, 2), (3, 4), (5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (617, 1)]),
    (110745390823, 3, [(2, 1), (3, 1), (11, 1), (31, 1), (1291, 1), (41927, 1)]),
    (116790411253, 2, [(2, 2), (3, 1), (563, 1), (719, 1), (24043, 1)]),
    (120737471401, 11, [(2, 3), (3, 3), (5, 2), (7, 1), (13, 1), (17, 1), (97, 1), (149, 1)]),
    (128304237161, 3, [(2, 3), (5, 1), (11, 1), (29, 1), (31, 1), (324361, 1)]),
    (133624337761, 11, [(2, 5), (3, 2), (5, 1), (53, 1), (359, 1), (4877, 1)]),
    (137069088521, 3, [(2, 3), (5, 1), (7, 1), (13, 1), (17, 1), (37, 1), (131, 1), (457, 1)]),
    (167690566321, 13, [(2, 4), (3, 1), (5, 1), (17, 1), (19, 1), (127, 1), (17033, 1)]),
    (174853916161, 13, [(2, 9), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1), (17393, 1)]),
    (216298456921, 11, [(2, 3), (3, 4), (5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (617, 1)]),
    (216641645201, 3, [(2, 4), (5, 2), (37, 1), (257, 1), (56957, 1)]),
    (227165634841, 7, [(2, 3), (3, 1), (5, 1), (41, 1), (137, 1), (337021, 1)]),
    (236150096041, 13, [(2, 3), (3, 2), (5, 1), (17, 2), (23, 1), (29, 1), (41, 1), (83, 1)]),
    (269707666801, 7, [(2, 4), (3, 1), (5, 2), (11, 1), (13, 1), (37, 1), (107, 1), (397, 1)]),
    (303957468361, 11, [(2, 3), (3, 2), (5, 1), (7, 2), (13, 1), (17, 1), (77969, 1)]),
    (356641641361, 21, [(2, 4), (3, 3), (5, 1), (17, 1), (23, 1), (37, 1), (101, 1), (113, 1)]),
    (494026946041, 13, [(2, 3), (3, 1), (5, 1), (83, 1), (499, 1), (99401, 1)]),
    (526511408281, 7, [(2, 3), (3, 1), (5, 1), (11, 1), (13, 2), (23, 1), (89, 1), (1153, 1)]),
    (539096783161, 7, [(2, 3), (3, 1), (5, 1), (13, 1), (17, 1), (509, 1), (39937, 1)]),
    (605441180401, 26, [(2, 4), (3, 1), (5, 2), (7, 1), (73, 1), (131, 1), (7537, 1)]),
    (698052650881, 14, [(2, 7), (3, 1), (5, 1), (13, 1), (17, 1), (61, 1), (149, 1), (181, 1)]),
    (795223177321, 14, [(2, 3), (3, 1), (5, 1), (11, 1), (13, 1), (17, 1), (89, 1), (109, 1), (281, 1)]),
    (914721449881, 11, [(2, 3), (3, 1), (5, 1), (7, 1), (83, 1), (97, 1), (135257, 1)]),
    (1256240888281, 39, [(2, 3), (3, 2), (5, 1), (7, 1), (17, 1), (29, 1), (37, 1), (27329, 1)]),
    (1550435471521, 11, [(2, 5), (3, 1), (5, 1), (13, 1), (17, 1), (83, 1), (293, 1), (601, 1)]),
    (1818631539961, 7, [(2, 3), (3, 1), (5, 1), (17, 1), (23, 1), (691, 1), (56093, 1)]),
    (2418436052761, 29, [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (17, 2), (19, 1), (53, 1), (761, 1)]),
    (2484329722201, 11, [(2, 3), (3, 2), (5, 2), (83, 1), (109, 1), (373, 1), (409, 1)]),
    (3014713114561, 17, [(2, 6), (3, 3), (5, 1), (7, 2), (29, 1), (41, 1), (53, 1), (113, 1)]),
    (3045613188841, 7, [(2, 3), (3, 1), (5, 1), (131, 1), (157, 1), (541, 1), (2281, 1)]),
    (5121667335721, 7, [(2, 3), (3, 1), (5, 1), (13, 2), (17, 1), (149, 1), (179, 1), (557, 1)]),
    (5522257821121, 29, [(2, 6), (3, 1), (5, 1), (17, 1), (19, 1), (113, 1), (173, 1), (911, 1)]),
    (8177457331321, 13, [(2, 3), (3, 1), (5, 1), (67, 1), (193, 1), (503, 1), (10477, 1)]),
    (8642490432721, 7, [(2, 4), (3, 1), (5, 1), (17, 1), (853, 1), (1019, 1), (2437, 1)]),
    (9162457369561, 13, [(2, 3), (3, 2), (5, 1), (11, 1), (23, 1), (47, 1), (157, 1), (13633, 1)])
  ]
  let s8 : List ℕ := pt8.map Prod.fst ++ s7
  have hp1_ok : (pt1.foldl step (true, [])).1 = true := by decide
  have hs1 : ∀ p ∈ s1, p.Prime := pratt_chunk_all_prime pt1 [] (by simp) hp1_ok
  have hp2_ok : (pt2.foldl step (true, s1)).1 = true := by decide
  have hs2 : ∀ p ∈ s2, p.Prime := pratt_chunk_all_prime pt2 s1 hs1 hp2_ok
  have hp3_ok : (pt3.foldl step (true, s2)).1 = true := by decide
  have hs3 : ∀ p ∈ s3, p.Prime := pratt_chunk_all_prime pt3 s2 hs2 hp3_ok
  have hp4_ok : (pt4.foldl step (true, s3)).1 = true := by decide
  have hs4 : ∀ p ∈ s4, p.Prime := pratt_chunk_all_prime pt4 s3 hs3 hp4_ok
  have hp5_ok : (pt5.foldl step (true, s4)).1 = true := by decide
  have hs5 : ∀ p ∈ s5, p.Prime := pratt_chunk_all_prime pt5 s4 hs4 hp5_ok
  have hp6_ok : (pt6.foldl step (true, s5)).1 = true := by decide
  have hs6 : ∀ p ∈ s6, p.Prime := pratt_chunk_all_prime pt6 s5 hs5 hp6_ok
  have hp7_ok : (pt7.foldl step (true, s6)).1 = true := by decide
  have hs7 : ∀ p ∈ s7, p.Prime := pratt_chunk_all_prime pt7 s6 hs6 hp7_ok
  have hp8_ok : (pt8.foldl step (true, s7)).1 = true := by decide
  have hs8 : ∀ p ∈ s8, p.Prime := pratt_chunk_all_prime pt8 s7 hs7 hp8_ok
  have hseq : s8 = [19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877] := by decide
  rw [← hseq]; exact hs8

-- Section 5. Generic d-layer successor-chain sieve, weight overflow, and mod-3 kill.

theorem list_toFinset_prod {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) (hnd : l.Nodup) :
    ∏ x ∈ l.toFinset, f x = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1),
      List.map_cons, List.prod_cons, ih hnd.2]

theorem two_pow_mod_three_even {m : ℕ} (hm : m % 2 = 0) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  rw [pow_mul]
  have h4 : ∀ t : ℕ, (2 ^ 2) ^ t % 3 = 1 := fun t => by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have := h4 k; omega

theorem not_dvd_two_pow_mul_of_odd_ord {p b u k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : Odd u) (hord : (2 ^ b) ^ u % p = 1) :
    ¬ p ∣ 2 ^ (b * k) + 1 := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ((2 ^ (b * k) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hbk : ((2 ^ b : ℕ) : ZMod p) ^ k = -1 := by
    push_cast at h1 ⊢; rw [pow_mul] at h1; linear_combination h1
  have hbu : ((2 ^ b : ℕ) : ZMod p) ^ u = 1 := by
    have hmod : (2 ^ b) ^ u ≡ 1 [MOD p] := by
      rw [Nat.ModEq, hord, Nat.mod_eq_of_lt hp.one_lt]
    have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
    push_cast at this ⊢; exact this
  have hneg : (-1 : ZMod p) ^ u = 1 := by
    rw [← hbk, ← pow_mul, mul_comm, pow_mul, hbu, one_pow]
  rw [hu.neg_one_pow] at hneg
  have h2z : (2 : ZMod p) = 0 := by linear_combination -hneg
  have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)

theorem weight_kill {m e z : ℕ} {P F : Finset ℕ}
    (hz : z.Prime) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hge : 2 * ∏ p ∈ F, p ≤ ∏ p ∈ F, (p + 1)) : False := by
  have hposF : 0 < ∏ p ∈ F, p := Finset.prod_pos fun p hp => (hP p (hFP hp)).1.pos
  have hposR : 0 < ∏ p ∈ P \ F, p :=
    Finset.prod_pos fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hRle : ∏ p ∈ P \ F, p ≤ ∏ p ∈ P \ F, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hze : 0 < z ^ e := pow_pos hz.pos e
  have hlt1 : 2 ^ m * z ^ e < (2 ^ m + 1) * (1 + z ^ e) := by
    nlinarith [Nat.one_le_pow m 2 (by norm_num)]
  have hle2 : 2 * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p)) ≤ (∏ p ∈ P \ F, (p + 1)) * (∏ p ∈ F, (p + 1)) := by
    calc 2 * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p))
        = (∏ p ∈ P \ F, p) * (2 * (∏ p ∈ F, p)) := by ring
      _ ≤ (∏ p ∈ P \ F, (p + 1)) * (∏ p ∈ F, (p + 1)) := Nat.mul_le_mul hRle hge
  have hposRF : 0 < (∏ p ∈ P \ F, p) * (∏ p ∈ F, p) := Nat.mul_pos hposR hposF
  have hlt3 : 2 ^ (m + 1) * z ^ e * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p)) <
      (2 ^ m + 1) * (1 + z ^ e) * ((∏ p ∈ P \ F, (p + 1)) * (∏ p ∈ F, (p + 1))) := by
    calc 2 ^ (m + 1) * z ^ e * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p))
        = (2 ^ m * z ^ e) * (2 * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p))) := by rw [h2m]; ring
      _ < ((2 ^ m + 1) * (1 + z ^ e)) * (2 * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p))) :=
          Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
      _ ≤ ((2 ^ m + 1) * (1 + z ^ e)) * ((∏ p ∈ P \ F, (p + 1)) * (∏ p ∈ F, (p + 1))) :=
          Nat.mul_le_mul_left _ hle2
  omega

theorem foldl_path_reach_d {z d : ℕ} {bigP : List ℕ} (hbigP : ∀ p ∈ bigP, p.Prime)
    (l : List ℕ) (prev : ℕ) (r0 : ℕ)
    (hprev : prev = 0 ∨ (r0.Prime ∧ r0 ≠ 2 ∧ r0 ≠ z ∧ r0 ∣ 1 + z ^ d ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r0 prev))
    (hok : (l.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != z) &&
        (if acc.2 == 0 then (1 + z ^ d) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, prev)).1 = true) :
    ∀ p, l.getLast? = some p →
      ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ^ d ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p := by
  induction l generalizing prev r0 with
  | nil => intro p hp; simp at hp
  | cons y ys ih =>
    simp only [List.foldl_cons, Bool.true_and] at hok
    have hstep_ok : (((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != z) &&
        (if prev == 0 then (1 + z ^ d) % y == 0 else (prev + 1) % y == 0)) = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      rw [hf'] at hok
      have hfalse : ∀ (xs : List ℕ) (u : ℕ),
          (xs.foldl (fun (acc : Bool × ℕ) w =>
            (acc.1 && ((decide (2 ≤ w) && decide (w < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (w ≤ d) || (w % d != 0))) || bigP.contains w) && (w != 2) && (w != z) &&
              (if acc.2 == 0 then (1 + z ^ d) % w == 0 else (acc.2 + 1) % w == 0), w)) (false, u)).1 = false := by
        intro xs; induction xs with
        | nil => intro u; rfl
        | cons w ws ih2 => intro u; simp only [List.foldl_cons, Bool.false_and]; exact ih2 w
      rw [hfalse ys y] at hok; exact Bool.false_ne_true hok
    rw [hstep_ok] at hok
    have hs1 := (Bool.and_eq_true _ _).mp hstep_ok
    have hs2 := (Bool.and_eq_true _ _).mp hs1.1
    have hs3 := (Bool.and_eq_true _ _).mp hs2.1
    have hyp' : y.Prime := prime_of_small_or_big hbigP hs3.1
    have hy2' : y ≠ 2 := by simpa [bne_iff_ne] using hs3.2
    have hyz' : y ≠ z := by simpa [bne_iff_ne] using hs2.2
    have hydvd := hs1.2
    have hcur : ∃ r1, r1.Prime ∧ r1 ≠ 2 ∧ r1 ≠ z ∧ r1 ∣ 1 + z ^ d ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r1 y := by
      rcases hprev with rfl | ⟨hr0p, hr02, hr0z, hr0d, hpath⟩
      · simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hydvd
        exact ⟨y, hyp', hy2', hyz', Nat.dvd_of_mod_eq_zero hydvd, Relation.ReflTransGen.refl⟩
      · by_cases hp0 : prev = 0
        · simp only [hp0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hydvd
          exact ⟨y, hyp', hy2', hyz', Nat.dvd_of_mod_eq_zero hydvd, Relation.ReflTransGen.refl⟩
        · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hydvd
          exact ⟨r0, hr0p, hr02, hr0z, hr0d,
            Relation.ReflTransGen.tail hpath ⟨hyp', hy2', hyz', Nat.dvd_of_mod_eq_zero hydvd⟩⟩
    obtain ⟨r1, hr1⟩ := hcur
    intro p hp
    cases ys with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hp
      subst hp; exact ⟨r1, hr1⟩
    | cons w ws =>
      have hp' : (w :: ws).getLast? = some p := by simpa using hp
      exact ih y r1 (Or.inr hr1) hok p hp'

theorem kill_of_dd_cert {z d q : ℕ} {bigP : List ℕ} {l1 l2 : List ℕ}
    (hbigP : ∀ p ∈ bigP, p.Prime)
    (hclean : ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (1 * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q' : ℕ, q'.Prime → q' ≠ 2 → q' ≠ z → ¬ q' * q' ∣ 1 * (1 + z ^ d) * ∏ p ∈ F, (p + 1))
    (hcert : (((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != z) &&
      (l1.foldl (fun (acc : Bool × ℕ) y =>
        (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != z) &&
          (if acc.2 == 0 then (1 + z ^ d) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
      (l2.foldl (fun (acc : Bool × ℕ) y =>
        (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != z) &&
          (if acc.2 == 0 then (1 + z ^ d) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
      (((1 + z ^ d) * match l1.getLast?, l2.getLast? with
        | none, none => 1
        | some a, none => a + 1
        | none, some b => b + 1
        | some a, some b => if a == b then a + 1 else (a + 1) * (b + 1)) % (q * q) == 0)) = true) :
    False := by
  have hc1 := (Bool.and_eq_true _ _).mp hcert
  have hc2 := (Bool.and_eq_true _ _).mp hc1.1
  have hc3 := (Bool.and_eq_true _ _).mp hc2.1
  have hc4 := (Bool.and_eq_true _ _).mp hc3.1
  have hc5 := (Bool.and_eq_true _ _).mp hc4.1
  have hqp' : q.Prime := prime_of_small_or_big hbigP hc5.1
  have hq2' : q ≠ 2 := by simpa [bne_iff_ne] using hc5.2
  have hqz' : q ≠ z := by simpa [bne_iff_ne] using hc4.2
  have hl1 := hc3.2; have hl2 := hc2.2
  have hdvd' : ((1 + z ^ d) * match l1.getLast?, l2.getLast? with
      | none, none => 1
      | some a, none => a + 1
      | none, some b => b + 1
      | some a, some b => if a == b then a + 1 else (a + 1) * (b + 1)) % (q * q) = 0 :=
    beq_iff_eq.mp hc1.2
  have hr1 := foldl_path_reach_d hbigP l1 0 0 (Or.inl rfl) hl1
  have hr2 := foldl_path_reach_d hbigP l2 0 0 (Or.inl rfl) hl2
  cases h1 : l1.getLast? with
  | none =>
    cases h2 : l2.getLast? with
    | none =>
      rw [h1, h2] at hdvd'
      have hsq : q * q ∣ 1 * (1 + z ^ d) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) := by
        simpa using Nat.dvd_of_mod_eq_zero hdvd'
      exact hclean ∅ (by simp) q hqp' hq2' hqz' hsq
    | some b =>
      rw [h1, h2] at hdvd'
      have hsq : q * q ∣ 1 * (1 + z ^ d) * ∏ p ∈ ({b} : Finset ℕ), (p + 1) := by
        simpa using Nat.dvd_of_mod_eq_zero hdvd'
      refine hclean {b} (fun p hp => ?_) q hqp' hq2' hqz' hsq
      rw [Finset.mem_singleton.mp hp]; simpa using hr2 b h2
  | some a =>
    cases h2 : l2.getLast? with
    | none =>
      rw [h1, h2] at hdvd'
      have hsq : q * q ∣ 1 * (1 + z ^ d) * ∏ p ∈ ({a} : Finset ℕ), (p + 1) := by
        simpa using Nat.dvd_of_mod_eq_zero hdvd'
      refine hclean {a} (fun p hp => ?_) q hqp' hq2' hqz' hsq
      rw [Finset.mem_singleton.mp hp]; simpa using hr1 a h1
    | some b =>
      rw [h1, h2] at hdvd'
      by_cases hab : a = b
      · subst hab; simp only [beq_self_eq_true, ↓reduceIte] at hdvd'
        have hsq : q * q ∣ 1 * (1 + z ^ d) * ∏ p ∈ ({a} : Finset ℕ), (p + 1) := by
          simpa using Nat.dvd_of_mod_eq_zero hdvd'
        refine hclean {a} (fun p hp => ?_) q hqp' hq2' hqz' hsq
        rw [Finset.mem_singleton.mp hp]; simpa using hr1 a h1
      · have hne : (a == b) = false := beq_false_of_ne hab
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hdvd'
        have hsq : q * q ∣ 1 * (1 + z ^ d) * ∏ p ∈ ({a, b} : Finset ℕ), (p + 1) := by
          rw [Finset.prod_pair hab]; simpa using Nat.dvd_of_mod_eq_zero hdvd'
        refine hclean {a, b} (fun p hp => ?_) q hqp' hq2' hqz' hsq
        rcases Finset.mem_insert.mp hp with hpa | hpb
        · rw [hpa]; simpa using hr1 a h1
        · rw [Finset.mem_singleton.mp hpb]; simpa using hr2 b h2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem d2_sieve {z : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (hz2100 : z < 2100)
    (bigP : List ℕ) (hbigP : ∀ p ∈ bigP, p.Prime)
    (hbigEq : bigP = [19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877])
    (hclean : ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (1 * (1 + z ^ 2)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q' : ℕ, q'.Prime → q' ≠ 2 → q' ≠ z → ¬ q' * q' ∣ 1 * (1 + z ^ 2) * ∏ p ∈ F, (p + 1)) :
    z ∈ ([5, 11, 31, 139, 179, 181, 199, 271, 349, 499, 1439] : List ℕ) := by
  subst hbigEq
  let bigP : List ℕ := [19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877]
  let surv : List ℕ := [5, 11, 31, 139, 179, 181, 199, 271, 349, 499, 1439]
  let certs1 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (7, 5, [], []), (13, 3, [17], [17]), (17, 3, [5], [29]),
    (19, 7, [181], [181, 13]), (23, 3, [53], [53]), (29, 3, [421, 211, 53], [421, 211, 53]),
    (37, 3, [5], [137]), (41, 29, [], []), (43, 5, [], []),
    (47, 3, [17], [17]), (53, 3, [5], [281]), (59, 3, [1741, 67, 17], [1741, 67, 17]),
    (61, 7, [1861], [1861]), (67, 3, [449], [449]), (71, 7, [2521, 97], [2521, 97]),
    (73, 3, [5], [41]), (79, 7, [3121], [3121, 223]), (83, 3, [53], [53]),
    (89, 3, [17], [17]), (97, 3, [5], [941]), (101, 3, [5101, 2551, 11], [5101, 2551, 29]),
    (103, 3, [1061], [1061]), (107, 5, [], []), (109, 3, [457, 229, 5], [457, 229, 23]),
    (113, 3, [1277], [1277]), (127, 3, [5], [1613]), (131, 7, [8581], [8581, 613, 307]),
    (137, 3, [5], [1877]), (149, 3, [17], [17]), (151, 3, [877, 439, 5], [877, 439, 11]),
    (157, 5, [], []), (163, 3, [5], [2657]), (167, 3, [2789], [2789]),
    (173, 3, [5], [41]), (191, 3, [17], [17]), (193, 5, [], []),
    (197, 3, [5], [3881]), (211, 3, [113], [113, 19, 5]), (223, 3, [5], [4973]),
    (227, 3, [5], [5153]), (229, 3, [2017, 1009, 5], [2017, 1009, 101]), (233, 3, [89], [89]),
    (239, 13, [], []), (241, 3, [113], [113, 19, 5]), (251, 17, [], []),
    (257, 5, [], []), (263, 3, [5], [6917]), (269, 7, [97], [97]),
    (277, 3, [5], [7673]), (281, 7, [3037], [3037]), (283, 3, [8009], [8009])
  ]
  let certs2 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (293, 5, [], []), (307, 5, [], []), (311, 3, [137], [137, 23]),
    (313, 7, [97], [97]), (317, 3, [773], [773]), (331, 3, [29], [29, 5]),
    (337, 3, [5], [41]), (347, 3, [12041], [12041]), (353, 3, [17], [17]),
    (359, 3, [4957, 67, 17], [4957, 67, 17]), (367, 3, [5], [13469]), (373, 3, [13913], [13913]),
    (379, 67, [71821, 35911], [71821, 35911]), (383, 3, [14669], [14669]), (389, 3, [29], [29, 5]),
    (397, 3, [5], [15761]), (401, 3, [37, 19, 5], [41]), (409, 7, [83641, 13], [83641, 3217, 1609]),
    (419, 3, [2141], [2141]), (421, 3, [17], [17]), (431, 7, [293], [293]),
    (433, 3, [5], [18749]), (439, 3, [173], [173, 29]), (443, 5, [], []),
    (449, 7, [100801, 13], [100801, 3877]), (457, 5, [], []), (461, 3, [106261, 67, 17], [106261, 67, 17]),
    (463, 3, [17], [17]), (467, 3, [5], [113]), (479, 3, [89], [89]),
    (487, 5, [], [37, 19]), (491, 5, [149], [149]), (503, 3, [5], [25301]),
    (509, 3, [281], [281, 47]), (521, 5, [135721, 79], [135721, 859]), (523, 3, [17], [17]),
    (541, 13, [], [11257]), (547, 3, [5], [29921]), (557, 5, [], []),
    (563, 3, [5], [29]), (569, 3, [161881, 373, 17], [161881, 373, 17]), (571, 19, [163021, 37], [163021, 2203]),
    (577, 13, [], []), (587, 3, [5], [34457]), (593, 5, [], []),
    (599, 3, [17], [17]), (601, 17, [577], [577]), (607, 5, [], []),
    (613, 3, [53], [53]), (617, 3, [38069], [38069]), (619, 3, [14737, 7369, 5], [14737, 7369, 11])
  ]
  let certs3 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (631, 13, [199081], [199081]), (641, 5, [205441, 139], [205441, 739]), (643, 5, [], []),
    (647, 3, [5], [41]), (653, 3, [42641], [42641]), (659, 3, [17], [17]),
    (661, 5, [218461, 5749], [218461, 5749]), (673, 3, [5], [45293]), (677, 3, [5], [45833]),
    (683, 3, [5], [46649]), (691, 7, [193, 97], [193, 97]), (701, 3, [17], [17]),
    (709, 3, [37, 19, 5], [6793, 43, 11]), (719, 3, [53], [53]), (727, 3, [17], [17]),
    (733, 3, [5], [4133]), (739, 3, [273061, 136531, 11], [273061, 136531, 29]), (743, 5, [], []),
    (751, 3, [282001, 20143, 1259], [282001, 20143, 1259]), (757, 5, [], []), (761, 3, [17], [17]),
    (769, 3, [17], [17]), (773, 3, [5], [59753]), (787, 11, [241], [241]),
    (797, 3, [63521], [63521]), (809, 3, [229, 5], [229, 23]), (811, 7, [13], [41]),
    (821, 7, [337021], [337021]), (823, 3, [67733], [67733]), (827, 3, [5], [5261]),
    (829, 17, [], []), (839, 3, [109, 5], [109, 11]), (853, 3, [5], [29]),
    (857, 5, [], []), (859, 3, [137], [137, 23]), (863, 3, [17], [17]),
    (877, 3, [76913], [76913]), (881, 3, [388081, 3181, 37, 19, 5], [388081, 3181, 43, 11]), (883, 3, [5], [77969]),
    (887, 3, [5], [29]), (907, 5, [], []), (911, 3, [29], [29, 5]),
    (919, 3, [37, 19, 5], [101]), (929, 7, [431521], [431521, 13]), (937, 3, [5], [87797]),
    (941, 13, [], [34057, 17029]), (947, 3, [5], [89681]), (953, 3, [5], [90821]),
    (967, 3, [5], [7193]), (971, 3, [197], [197]), (977, 3, [53], [53])
  ]
  let certs4 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (983, 3, [7433], [7433]), (991, 3, [491041, 245521, 122761, 61381, 47], [491041, 245521, 122761, 61381, 653]), (997, 3, [5], [99401]),
    (1009, 7, [13], [39157]), (1013, 3, [89], [89]), (1019, 3, [39937, 19, 5], [39937, 1051, 263]),
    (1021, 3, [233], [233]), (1031, 7, [531481], [531481, 37963, 9491]), (1033, 3, [17], [17]),
    (1039, 43, [539761, 3697], [539761, 3697]), (1049, 5, [73, 37, 19], [7537, 3769]), (1051, 3, [552301, 276151, 34519, 863], [552301, 276151, 34519, 863]),
    (1061, 3, [29], [29, 5]), (1063, 3, [5], [112997]), (1069, 3, [571381, 40813, 20407, 2551, 11], [571381, 40813, 20407, 2551, 29]),
    (1087, 3, [5], [149]), (1091, 13, [595141, 337], [595141, 337]), (1093, 5, [], []),
    (1097, 3, [5], [9257]), (1103, 3, [121661], [121661]), (1109, 3, [17], [17]),
    (1117, 3, [5], [124769]), (1123, 3, [89], [89]), (1129, 3, [637321, 45523, 19, 5], [637321, 45523, 599]),
    (1151, 5, [662401, 349], [662401, 349]), (1153, 5, [], [37, 19]), (1163, 3, [5], [135257]),
    (1171, 3, [685621, 48973, 521], [685621, 48973, 521]), (1181, 3, [697381, 109, 5], [697381, 109, 11]), (1187, 3, [5], [140897]),
    (1193, 5, [], []), (1201, 3, [29], [29, 5]), (1213, 3, [5], [147137]),
    (1217, 3, [11393], [11393]), (1223, 3, [5], [373, 11]), (1229, 3, [773], [773]),
    (1231, 3, [12421, 6211, 1553], [12421, 6211, 1553, 37, 19, 5]), (1237, 3, [17], [17]), (1249, 3, [53], [53]),
    (1259, 3, [29], [29, 5]), (1277, 5, [], [313, 157, 79]), (1279, 3, [17], [17]),
    (1283, 7, [97], [97]), (1289, 5, [37, 19], [22453, 109]), (1291, 3, [173], [173, 29]),
    (1297, 3, [5], [149]), (1301, 3, [89], [89]), (1303, 41, [], []),
    (1307, 5, [], []), (1319, 3, [509], [509, 5]), (1321, 7, [13], [41])
  ]
  let certs5 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (1327, 3, [5], [293]), (1361, 7, [926161, 571, 13], [926161, 811]), (1367, 3, [5], [186869]),
    (1373, 3, [17], [17]), (1381, 3, [17], [17]), (1399, 7, [13], [75277]),
    (1409, 3, [29], [29, 5]), (1423, 3, [5], [202493]), (1427, 3, [269], [269]),
    (1429, 7, [181], [181, 13]), (1433, 3, [5], [29]), (1447, 3, [5], [209381]),
    (1451, 13, [], []), (1453, 3, [5], [3461]), (1459, 19, [1064341], [1064341, 37]),
    (1471, 3, [317, 53], [317, 53]), (1481, 3, [229, 5], [229, 23]), (1483, 17, [], []),
    (1487, 5, [], [73, 37, 19]), (1489, 7, [1108561], [1108561, 13]), (1493, 5, [], []),
    (1499, 3, [1123501, 18121, 17], [1123501, 18121, 17]), (1511, 19, [37], [30853, 15427]), (1523, 5, [], [37, 19]),
    (1531, 7, [1171981], [1171981]), (1543, 5, [], []), (1549, 3, [29], [29, 5]),
    (1553, 3, [557], [557]), (1559, 3, [109, 5], [109, 11]), (1567, 3, [5], [41]),
    (1571, 3, [541, 271, 17], [541, 271, 17]), (1579, 5, [73, 37, 19], [17077, 8539]), (1583, 3, [5], [29]),
    (1597, 5, [], [37, 19]), (1601, 5, [757, 379], [757, 379, 19]), (1607, 5, [], []),
    (1609, 5, [349], [349]), (1613, 3, [53], [53]), (1619, 3, [17], [17]),
    (1621, 3, [569], [569, 5]), (1627, 7, [97], [97]), (1637, 3, [5], [173]),
    (1657, 5, [], []), (1663, 3, [5], [276557]), (1667, 3, [5], [277889]),
    (1669, 3, [107137, 53569, 5], [107137, 53569, 11]), (1693, 5, [], []), (1697, 3, [5], [4721]),
    (1699, 3, [29], [29, 5]), (1709, 7, [1460341, 13], [1460341, 56167]), (1721, 3, [17], [17])
  ]
  let certs6 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (1723, 29, [], []), (1733, 5, [], [37, 19]), (1741, 7, [1515541], [1515541, 103, 13]),
    (1747, 3, [17], [17]), (1753, 3, [5], [307301]), (1759, 3, [197], [197]),
    (1777, 5, [], [109]), (1783, 3, [5], [257]), (1787, 3, [197], [197]),
    (1789, 13, [], []), (1801, 3, [269], [269]), (1811, 7, [1639861], [1639861, 117133, 58567, 7321]),
    (1823, 3, [17], [17]), (1831, 3, [1676281, 838141, 53], [1676281, 838141, 53]), (1847, 3, [5], [341141]),
    (1861, 3, [1229], [1229, 5]), (1867, 3, [5], [26813]), (1871, 19, [73, 37], [23977]),
    (1873, 3, [5], [29]), (1877, 3, [5], [41]), (1879, 3, [277, 139, 5], [6373, 3187, 797]),
    (1889, 3, [1069, 107], [1069, 107]), (1901, 3, [1806901, 903451, 20533, 10267, 17], [1806901, 903451, 20533, 10267, 17]), (1907, 5, [], []),
    (1913, 3, [5], [293]), (1931, 3, [29], [29, 5]), (1933, 3, [5], [373649]),
    (1949, 3, [1899301, 949651, 11], [1899301, 949651, 113]), (1951, 3, [17], [17]), (1973, 3, [5], [389273]),
    (1979, 3, [941], [941, 157, 79, 5]), (1987, 3, [5], [394817]), (1993, 5, [], []),
    (1997, 3, [5], [30677]), (1999, 3, [277, 139, 5], [7213, 3607, 11]), (2003, 3, [401201], [401201]),
    (2011, 7, [193, 97], [193, 97]), (2017, 5, [], [73, 37, 19]), (2027, 3, [17], [17]),
    (2029, 7, [55633, 27817], [55633, 27817, 1987]), (2039, 3, [2437, 53], [2437, 53]), (2053, 3, [17], [17]),
    (2063, 3, [5], [6977]), (2069, 3, [13633, 17], [13633, 17]), (2081, 3, [89], [89]),
    (2083, 3, [433889], [433889]), (2087, 3, [17], [17]), (2089, 7, [661, 331, 83], [3301, 13]),
    (2099, 3, [1289], [1289, 5])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let z0 := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != z0) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != z0) &&
        (if acc.2 == 0 then (1 + z0 ^ 2) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != z0) &&
        (if acc.2 == 0 then (1 + z0 ^ 2) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (((1 + z0 ^ 2) * match l1.getLast?, l2.getLast? with
      | none, none => 1
      | some a, none => a + 1
      | none, some b => b + 1
      | some a, some b => if a == b then a + 1 else (a + 1) * (b + 1)) % (q * q) == 0)
  have hA1 : certs1.all checkCert = true := by decide
  have hA2 : certs2.all checkCert = true := by decide
  have hA3 : certs3.all checkCert = true := by decide
  have hA4 : certs4.all checkCert = true := by decide
  have hA5 : certs5.all checkCert = true := by decide
  have hA6 : certs6.all checkCert = true := by decide
  let certs := certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6
  have hAll : certs.all checkCert = true := by
    simp only [certs, List.all_append, hA1, hA2, hA3, hA4, hA5, hA6, Bool.and_self]
  let smallD : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  have hCov : (List.range 7).all (fun blk =>
      (List.range 300).all (fun r =>
        let z0 := 300 * blk + r
        decide (z0 < 5) || smallD.any (fun d => decide (d < z0) && (z0 % d == 0)) ||
        surv.contains z0 || certs.any (fun c => c.1 == z0))) = true := by decide
  have hblk : z / 300 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hrem : z % 300 ∈ List.range 300 := List.mem_range.mpr (by omega)
  have hcz := List.all_eq_true.mp (List.all_eq_true.mp hCov (z / 300) hblk) (z % 300) hrem
  have hz_eq : 300 * (z / 300) + z % 300 = z := Nat.div_add_mod z 300
  dsimp only at hcz
  rw [hz_eq] at hcz
  have hnd_z : smallD.any (fun d => decide (d < z) && (z % d == 0)) = false :=
    not_small_dvd_of_prime hz smallD (by decide)
  rw [hnd_z] at hcz
  simp only [Bool.or_eq_true, Bool.or_false, decide_eq_true_eq,
    List.contains_eq_mem, List.any_eq_true, beq_iff_eq] at hcz
  rcases hcz with (hlt | hmem) | ⟨c, hc_mem, hc_eq⟩
  · omega
  · exact hmem
  · have hok := List.all_eq_true.mp hAll c hc_mem
    rcases c with ⟨z0, q, l1, l2⟩
    dsimp only at hc_eq hok
    subst hc_eq
    exact absurd (kill_of_dd_cert (d := 2) hbigP hclean hok) id


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem d4_sieve {z : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (hz2100 : z < 2100)
    (bigP : List ℕ) (hbigP : ∀ p ∈ bigP, p.Prime)
    (hbigEq : bigP = [19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877])
    (hclean : ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (1 * (1 + z ^ 4)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q' : ℕ, q'.Prime → q' ≠ 2 → q' ≠ z → ¬ q' * q' ∣ 1 * (1 + z ^ 4) * ∏ p ∈ F, (p + 1)) :
    z ∈ ([5, 7, 11] : List ℕ) := by
  subst hbigEq
  let bigP : List ℕ := [19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877]
  let surv : List ℕ := [5, 7, 11]
  let certs1 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (13, 7, [14281, 193, 97], [14281, 193, 97]), (17, 5, [41761, 19], [41761, 157, 79]), (19, 3, [17], [17]),
    (23, 11, [139921, 43], [139921, 1627]), (29, 3, [353641, 151, 19, 5], [353641, 1171, 293]), (31, 3, [409, 5], [409, 41]),
    (37, 3, [89], [89]), (41, 3, [137], [137, 23]), (43, 3, [17], [17]),
    (47, 7, [97], [97]), (53, 3, [17], [17]), (59, 3, [17], [17]),
    (61, 3, [6922921, 37, 19, 5], [6922921, 93553, 29]), (67, 3, [10753, 283, 71], [10753, 283, 71]), (71, 13, [12705841, 50023], [12705841, 50023]),
    (73, 7, [14199121], [14199121]), (79, 7, [41], [433]), (83, 3, [17], [17]),
    (89, 3, [281], [281, 47]), (97, 3, [233], [233]), (101, 3, [89], [89]),
    (103, 3, [56275441, 28137721, 67, 17], [56275441, 28137721, 67, 17]), (107, 3, [4201, 11], [4201, 191]), (109, 3, [41], [1721441]),
    (113, 17, [81523681, 4621, 2311], [81523681, 4621, 2311]), (127, 3, [17], [17]), (131, 3, [113], [113, 19, 5]),
    (137, 3, [41], [1409]), (139, 3, [617], [302513]), (149, 3, [7001], [7001]),
    (151, 3, [17], [17]), (157, 3, [113], [113, 19, 5]), (163, 3, [587281, 17], [587281, 17]),
    (167, 3, [41], [9485321]), (173, 3, [769, 5], [769, 11]), (179, 17, [], []),
    (181, 7, [1777], [301993]), (191, 3, [16230041], [16230041]), (193, 3, [257], [257, 43, 11]),
    (197, 19, [73, 37], [10316017, 151]), (199, 7, [784119601], [784119601, 56008543, 1750267, 13]), (211, 11, [241], [241]),
    (223, 3, [17], [17]), (227, 7, [97], [97]), (229, 3, [17], [17]),
    (233, 3, [137], [137, 23]), (239, 3, [809], [809]), (241, 7, [97], [97]),
    (251, 3, [1984563001, 1327, 83], [1984563001, 747763, 19, 5]), (257, 3, [17], [17]), (263, 3, [17], [17]),
    (269, 3, [30593], [30593, 5099])
  ]
  let certs2 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (271, 11, [241], [241]), (277, 3, [569], [569, 5]), (281, 3, [17], [17]),
    (283, 3, [353], [353, 59]), (293, 3, [25673], [25673, 11]), (307, 3, [33937, 71], [33937, 71]),
    (311, 3, [2897], [2897]), (313, 5, [4798962481, 8929], [4798962481, 8929, 19]), (317, 3, [5049019561, 751, 47], [5049019561, 1789, 5]),
    (331, 3, [17], [17]), (337, 3, [6448958881, 37, 19, 5], [6448958881, 373, 11]), (347, 13, [673, 337], [673, 337]),
    (349, 3, [17], [17]), (353, 3, [7763701441, 283, 71], [7763701441, 283, 71]), (359, 3, [17], [17]),
    (367, 3, [39089], [39089, 5]), (373, 3, [54217, 27109, 5], [54217, 27109, 2711]), (379, 3, [2657], [2657, 443]),
    (383, 3, [17], [17]), (389, 3, [17], [17]), (397, 3, [1489, 5], [1489, 149]),
    (401, 3, [137], [137, 23]), (409, 3, [3769, 5], [3769, 29]), (419, 3, [15410832361, 7705416181, 3852708091, 6619, 5], [15410832361, 7705416181, 3852708091, 6619, 331, 83]),
    (421, 7, [97], [97]), (431, 5, [17253574561, 37, 19], [17253574561, 79]), (433, 3, [17], [17]),
    (439, 3, [977], [977, 163, 41]), (443, 5, [81649], [81649]), (449, 5, [20321481601, 199], [20321481601, 199]),
    (457, 3, [17], [17]), (461, 3, [17], [17]), (463, 3, [22977034081, 11488517041, 39937, 19, 5], [22977034081, 11488517041, 39937, 1051, 263]),
    (467, 3, [17], [17]), (479, 7, [26321586241], [26321586241, 1021]), (487, 7, [28124567281], [28124567281, 3183673, 13]),
    (491, 3, [17], [17]), (499, 3, [401, 67, 17], [401, 67, 17]), (503, 3, [32006777041, 16003388521, 11], [32006777041, 16003388521, 727426751]),
    (509, 3, [6353], [6353]), (521, 3, [73, 37, 19, 5], [113]), (523, 7, [37409056921, 613, 307], [37409056921, 30513097]),
    (541, 3, [449], [449]), (547, 3, [41], [113]), (557, 3, [25657, 12829, 5], [25657, 12829, 1283]),
    (563, 3, [17], [17]), (569, 3, [17], [17]), (571, 3, [89], [89]),
    (577, 3, [41], [1351728281]), (587, 3, [17], [17]), (593, 3, [17], [17]),
    (599, 3, [4153, 67, 17], [4153, 67, 17])
  ]
  let certs3 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (601, 3, [1591050761], [1591050761]), (607, 3, [67877332801, 33938666401, 16969333201, 137], [67877332801, 33938666401, 16969333201, 137, 23]), (613, 7, [70601170681], [70601170681]),
    (617, 3, [953], [953]), (619, 3, [26113, 1187], [26113, 1187]), (631, 3, [17], [17]),
    (641, 3, [81569], [81569, 5]), (643, 3, [85470037801, 67, 17], [85470037801, 67, 17]), (647, 31, [1200229417], [1200229417]),
    (653, 3, [41], [2689, 5]), (659, 3, [2299999841], [2299999841]), (661, 3, [17], [17]),
    (673, 3, [59417], [59417]), (677, 5, [105032736121, 164299], [105032736121, 164299]), (683, 3, [41], [2653804721]),
    (691, 3, [69497], [69497]), (701, 5, [120737471401, 19], [120737471401, 102493609]), (709, 3, [2377, 29], [2377, 29, 5]),
    (719, 3, [133624337761, 1867, 467], [133624337761, 1867, 467]), (727, 3, [521], [521]), (733, 17, [], []),
    (739, 3, [17], [17]), (743, 7, [97], [97]), (751, 79, [313, 157], [508142377]),
    (757, 17, [], []), (761, 3, [167690566321, 27793, 1069, 107], [167690566321, 27793, 1069, 107]), (769, 3, [174853916161, 3511, 439, 5], [174853916161, 3511, 439, 11]),
    (773, 3, [17], [17]), (787, 3, [409, 5], [409, 41]), (797, 3, [17], [17]),
    (809, 7, [97], [97]), (811, 3, [216298456921, 108149228461, 11], [216298456921, 108149228461, 751, 47]), (821, 3, [227165634841, 3709, 53], [227165634841, 3709, 53]),
    (823, 7, [97], [97]), (827, 7, [34033], [34033, 13]), (829, 3, [236150096041, 16867864003, 221945579], [236150096041, 16867864003, 221945579]),
    (839, 3, [93553, 29], [93553, 29, 5]), (853, 3, [89], [89]), (857, 7, [269707666801], [269707666801]),
    (859, 3, [17], [17]), (863, 3, [137], [137, 23]), (877, 3, [7057, 3529, 5], [7057, 3529, 353]),
    (881, 3, [1553], [1553, 37, 19, 5]), (883, 3, [303957468361, 43, 11], [303957468361, 3534389167, 220899323]), (887, 3, [1289], [1289, 5]),
    (907, 5, [24097, 12049], [24097, 12049]), (911, 3, [929], [929, 5]), (919, 3, [356641641361, 283, 71], [356641641361, 283, 71]),
    (929, 3, [57697, 17], [57697, 17]), (937, 3, [17], [17]), (941, 5, [132961, 3499], [132961, 3499]),
    (947, 3, [929], [929, 5])
  ]
  let certs4 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (953, 5, [3449], [3449]), (967, 3, [17], [17]), (971, 3, [17], [17]),
    (977, 17, [], []), (983, 5, [31649], [31649]), (991, 3, [89], [89]),
    (997, 3, [494026946041, 787, 197], [494026946041, 787, 197]), (1009, 3, [461393], [461393]), (1013, 61, [526511408281], [526511408281, 4315667281, 2157833641]),
    (1019, 3, [539096783161, 38506913083, 19, 5], [539096783161, 38506913083, 506669909]), (1021, 3, [3209], [3209, 5]), (1031, 3, [89], [89]),
    (1033, 5, [1993, 997, 499], [1993, 997, 499]), (1039, 3, [17], [17]), (1049, 3, [605441180401, 37, 19, 5], [605441180401, 8181637573, 11]),
    (1051, 5, [68281, 34141, 397, 199], [68281, 34141, 397, 199]), (1061, 3, [113], [113, 19, 5]), (1063, 3, [17], [17]),
    (1069, 3, [17], [17]), (1087, 3, [698052650881, 1321, 661, 331, 83], [698052650881, 2080423, 19, 5]), (1091, 3, [1433], [1433, 239]),
    (1093, 3, [41], [17404710161]), (1097, 3, [17], [17]), (1103, 3, [17], [17]),
    (1109, 3, [953], [953]), (1117, 7, [97], [97]), (1123, 19, [795223177321], [795223177321, 37]),
    (1129, 3, [353], [353, 59]), (1151, 7, [41], [433]), (1153, 3, [233], [233]),
    (1163, 5, [914721449881, 499], [914721449881, 499]), (1171, 3, [17], [17]), (1181, 3, [17], [17]),
    (1187, 3, [929], [929, 5]), (1193, 3, [1601], [1601]), (1201, 7, [193, 97], [193, 97]),
    (1213, 11, [241], [241]), (1217, 3, [779353, 47], [779353, 8291]), (1223, 3, [137], [137, 23]),
    (1229, 23, [597769], [597769]), (1231, 19, [73, 37], [15728212057, 604931233]), (1237, 13, [337], [337]),
    (1249, 3, [17], [17]), (1259, 5, [1256240888281, 379], [1256240888281, 379, 19]), (1277, 3, [17], [17]),
    (1279, 3, [2393], [2393]), (1283, 3, [17], [17]), (1289, 3, [257], [257, 43, 11]),
    (1291, 3, [1297, 11], [1297, 59]), (1297, 3, [15737], [15737, 43, 11]), (1301, 3, [17], [17]),
    (1303, 3, [1297, 11], [1297, 59])
  ]
  let certs5 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (1307, 3, [17], [17]), (1319, 3, [2441], [2441, 11]), (1321, 3, [13001], [13001, 11]),
    (1327, 3, [1550435471521, 110745390823, 13843173853, 6921586927, 432599183], [1550435471521, 110745390823, 13843173853, 6921586927, 432599183]), (1361, 7, [42433], [42433]), (1367, 3, [41], [42585348521]),
    (1373, 3, [617], [4793]), (1381, 5, [1818631539961, 735949], [1818631539961, 735949]), (1399, 3, [28433], [28433, 677]),
    (1409, 3, [17], [17]), (1423, 3, [3217, 1609, 5], [3217, 1609, 23]), (1427, 3, [155201], [155201, 25867, 29]),
    (1429, 3, [17929, 5], [17929, 11]), (1433, 13, [337], [337]), (1439, 3, [449], [449]),
    (1447, 3, [17], [17]), (1451, 3, [113], [113, 19, 5]), (1453, 3, [17], [17]),
    (1459, 13, [337], [337]), (1471, 3, [17], [17]), (1481, 3, [17], [17]),
    (1483, 5, [2418436052761, 2239], [2418436052761, 540070579]), (1487, 3, [17], [17]), (1489, 3, [1721], [1721, 41]),
    (1493, 3, [2484329722201, 37, 19, 5], [2484329722201, 33572023273, 173]), (1499, 3, [201209], [201209, 5]), (1511, 3, [17], [17]),
    (1523, 3, [73, 37, 19, 5], [178817]), (1531, 7, [41], [7753, 3877]), (1543, 3, [881], [881]),
    (1549, 3, [17], [17]), (1553, 7, [193, 97], [193, 97]), (1559, 3, [401, 67, 17], [401, 67, 17]),
    (1567, 5, [3014713114561, 37, 19], [3014713114561, 139]), (1571, 7, [3045613188841], [3045613188841, 1021]), (1579, 17, [], []),
    (1583, 3, [17], [17]), (1597, 3, [281], [281, 47]), (1601, 3, [21169, 5], [21169, 29]),
    (1607, 3, [17], [17]), (1609, 11, [1817177], [1817177]), (1613, 3, [17], [17]),
    (1619, 3, [233], [233]), (1621, 3, [457, 229, 5], [457, 229, 23]), (1627, 3, [15217, 1087, 17], [15217, 1087, 17]),
    (1637, 3, [41], [1049]), (1657, 3, [17], [17]), (1663, 5, [3001, 19], [3001, 79]),
    (1667, 41, [], [409]), (1669, 3, [73, 37, 19, 5], [617]), (1693, 13, [673, 337], [673, 337]),
    (1697, 3, [303073, 151537, 17], [303073, 151537, 17])
  ]
  let certs6 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (1699, 7, [97], [97]), (1709, 3, [17], [17]), (1721, 3, [36713], [36713, 29]),
    (1723, 11, [60257], [60257]), (1733, 3, [389569, 5], [389569, 163, 41]), (1741, 7, [3457], [3457, 13]),
    (1747, 7, [109609, 97], [109609, 97]), (1753, 3, [17], [17]), (1759, 3, [17], [17]),
    (1777, 3, [17], [17]), (1783, 3, [17], [17]), (1787, 3, [17], [17]),
    (1789, 7, [5121667335721], [5121667335721]), (1801, 3, [41], [128304237161]), (1811, 3, [17], [17]),
    (1823, 7, [5522257821121], [5522257821121, 223063, 27883, 6971]), (1831, 3, [41], [137069088521]), (1847, 3, [73, 37, 19, 5], [9337, 23]),
    (1861, 3, [17], [17]), (1867, 19, [563081, 7219], [563081, 7219]), (1871, 3, [1873513, 19, 5], [1873513, 47]),
    (1873, 11, [19659695017, 241], [19659695017, 241]), (1877, 3, [113], [113, 19, 5]), (1879, 3, [17], [17]),
    (1889, 17, [], []), (1901, 3, [54673, 27337, 13669, 1367], [54673, 27337, 13669, 1367]), (1907, 7, [97], [97]),
    (1913, 17, [], []), (1931, 3, [686009], [686009, 5]), (1933, 7, [11833, 97], [11833, 97]),
    (1949, 7, [98831298337, 193, 97], [98831298337, 193, 97]), (1951, 3, [131849], [131849]), (1973, 7, [97], [97]),
    (1979, 3, [409, 5], [409, 41]), (1987, 3, [17], [17]), (1993, 3, [108062830537, 4156262713, 17], [108062830537, 4156262713, 17]),
    (1997, 3, [17], [17]), (1999, 3, [569], [569, 5]), (2003, 5, [3049], [3049]),
    (2011, 5, [8177457331321, 37, 19], [8177457331321, 79]), (2017, 3, [8009], [8009]), (2027, 3, [281], [281, 47]),
    (2029, 5, [94849], [94849]), (2039, 3, [8642490432721, 37, 19, 5], [8642490432721, 116790411253, 11]), (2053, 3, [41], [216641645201]),
    (2063, 3, [13513, 29], [13513, 29, 5]), (2069, 19, [9162457369561], [9162457369561, 34445328457, 151]), (2081, 3, [1289], [1289, 5]),
    (2083, 3, [17], [17]), (2087, 7, [97], [97]), (2089, 3, [17], [17]),
    (2099, 3, [17], [17])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let z0 := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != z0) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != z0) &&
        (if acc.2 == 0 then (1 + z0 ^ 4) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != z0) &&
        (if acc.2 == 0 then (1 + z0 ^ 4) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (((1 + z0 ^ 4) * match l1.getLast?, l2.getLast? with
      | none, none => 1
      | some a, none => a + 1
      | none, some b => b + 1
      | some a, some b => if a == b then a + 1 else (a + 1) * (b + 1)) % (q * q) == 0)
  have hA1 : certs1.all checkCert = true := by decide
  have hA2 : certs2.all checkCert = true := by decide
  have hA3 : certs3.all checkCert = true := by decide
  have hA4 : certs4.all checkCert = true := by decide
  have hA5 : certs5.all checkCert = true := by decide
  have hA6 : certs6.all checkCert = true := by decide
  let certs := certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6
  have hAll : certs.all checkCert = true := by
    simp only [certs, List.all_append, hA1, hA2, hA3, hA4, hA5, hA6, Bool.and_self]
  let smallD : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  have hCov : (List.range 7).all (fun blk =>
      (List.range 300).all (fun r =>
        let z0 := 300 * blk + r
        decide (z0 < 5) || smallD.any (fun d => decide (d < z0) && (z0 % d == 0)) ||
        surv.contains z0 || certs.any (fun c => c.1 == z0))) = true := by decide
  have hblk : z / 300 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hrem : z % 300 ∈ List.range 300 := List.mem_range.mpr (by omega)
  have hcz := List.all_eq_true.mp (List.all_eq_true.mp hCov (z / 300) hblk) (z % 300) hrem
  have hz_eq : 300 * (z / 300) + z % 300 = z := Nat.div_add_mod z 300
  dsimp only at hcz
  rw [hz_eq] at hcz
  have hnd_z : smallD.any (fun d => decide (d < z) && (z % d == 0)) = false :=
    not_small_dvd_of_prime hz smallD (by decide)
  rw [hnd_z] at hcz
  simp only [Bool.or_eq_true, Bool.or_false, decide_eq_true_eq,
    List.contains_eq_mem, List.any_eq_true, beq_iff_eq] at hcz
  rcases hcz with (hlt | hmem) | ⟨c, hc_mem, hc_eq⟩
  · omega
  · exact hmem
  · have hok := List.all_eq_true.mp hAll c hc_mem
    rcases c with ⟨z0, q, l1, l2⟩
    dsimp only at hc_eq hok
    subst hc_eq
    exact absurd (kill_of_dd_cert (d := 4) hbigP hclean hok) id


theorem closed_of_chain_list_d {m e z d : ℕ} {P : Finset ℕ} {bigP : List ℕ}
    (hz : z.Prime) (hbigP : ∀ p ∈ bigP, p.Prime)
    (hzd : 1 + z ^ d ∣ 1 + z ^ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (L : List (ℕ × ℕ))
    (hok : (L.foldl (fun (acc : Bool × List ℕ) item =>
      let p := item.1; let src := item.2
      (acc.1 && ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) || bigP.contains p) && (p != 2) && (p != z) && !acc.2.contains p &&
        (if src == 0 then (1 + z ^ d) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
       acc.2 ++ [p])) (true, [])).1 = true) :
    let F := (L.map Prod.fst).toFinset
    F ⊆ P ∧
    (∏ p ∈ F, (p + 1)) = (L.map (fun x => x.1 + 1)).prod ∧
    (∏ p ∈ F, p) = (L.map Prod.fst).prod := by
  obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hinv : ∀ (xs : List (ℕ × ℕ)) (seen : List ℕ),
      seen.Nodup → (∀ c ∈ seen, c ∈ P) →
      (xs.foldl (fun (acc : Bool × List ℕ) item =>
        let p := item.1; let src := item.2
        (acc.1 && ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) || bigP.contains p) && (p != 2) && (p != z) && !acc.2.contains p &&
          (if src == 0 then (1 + z ^ d) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
         acc.2 ++ [p])) (true, seen)).1 = true →
      let out := seen ++ xs.map Prod.fst
      out.Nodup ∧ (∀ c ∈ out, c ∈ P) := by
    intro xs
    induction xs with
    | nil => intro seen hnd hinv0 _; simpa using ⟨hnd, hinv0⟩
    | cons item rest ih =>
      intro seen hnd hinv0 hfold
      rcases item with ⟨p, src⟩
      simp only [List.foldl_cons, Bool.true_and] at hfold
      have hstep : (((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) || bigP.contains p) && (p != 2) && (p != z) && !seen.contains p &&
          (if src == 0 then (1 + z ^ d) % p == 0 else seen.contains src && (src + 1) % p == 0)) = true := by
        by_contra hf
        have hf' := Bool.eq_false_iff.mpr hf
        rw [hf'] at hfold
        have hfls : ∀ (ys : List (ℕ × ℕ)) (s : List ℕ),
            (ys.foldl (fun (acc : Bool × List ℕ) it =>
              let p0 := it.1; let s0 := it.2
              (acc.1 && ((decide (2 ≤ p0) && decide (p0 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p0 ≤ d) || (p0 % d != 0))) || bigP.contains p0) && (p0 != 2) && (p0 != z) && !acc.2.contains p0 &&
                (if s0 == 0 then (1 + z ^ d) % p0 == 0 else acc.2.contains s0 && (s0 + 1) % p0 == 0),
               acc.2 ++ [p0])) (false, s)).1 = false := by
          intro ys; induction ys with
          | nil => intro s; rfl
          | cons y ys2 ih2 => intro s; simp only [List.foldl_cons, Bool.false_and]; exact ih2 _
        rw [hfls] at hfold; exact Bool.false_ne_true hfold
      rw [hstep] at hfold
      have hs1 := (Bool.and_eq_true _ _).mp hstep
      have hs2 := (Bool.and_eq_true _ _).mp hs1.1
      have hs3 := (Bool.and_eq_true _ _).mp hs2.1
      have hs4 := (Bool.and_eq_true _ _).mp hs3.1
      have hpP' : p.Prime := prime_of_small_or_big hbigP hs4.1
      have hp2' : p ≠ 2 := by simpa [bne_iff_ne] using hs4.2
      have hpz' : p ≠ z := by simpa [bne_iff_ne] using hs3.2
      have hpnew' : p ∉ seen := by simpa [Bool.not_eq_true', List.contains_eq_mem] using hs2.2
      have hsrc := hs1.2
      have hp_in_P : p ∈ P := by
        by_cases hs0 : src = 0
        · simp only [hs0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsrc
          exact S7 p hpP' hp2' (by simpa using hpz') ((Nat.dvd_of_mod_eq_zero hsrc).trans hzd)
        · simp only [beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hsrc
          exact S1 p hpP' hp2' (by simpa using hpz') src (hinv0 src hsrc.1) (Nat.dvd_of_mod_eq_zero hsrc.2)
      have hnd' : (seen ++ [p]).Nodup := by
        rw [List.nodup_append]; refine ⟨hnd, List.nodup_singleton p, ?_⟩
        intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb
        intro heq; subst heq; exact hpnew' ha
      have hinv' : ∀ c ∈ seen ++ [p], c ∈ P := by
        intro c hc
        rcases List.mem_append.mp hc with hcs | hcp
        · exact hinv0 c hcs
        · simp only [List.mem_singleton] at hcp; subst hcp; exact hp_in_P
      simpa [List.append_assoc] using ih (seen ++ [p]) hnd' hinv' hfold
  have hfin := hinv L [] List.nodup_nil (by simp) hok
  simp only [List.nil_append] at hfin
  obtain ⟨hnd, hprop⟩ := hfin
  refine ⟨fun x hx => hprop x (List.mem_toFinset.mp hx), ?_, ?_⟩
  · rw [list_toFinset_prod (L.map Prod.fst) (fun p => p + 1) hnd]; simp [List.map_map, Function.comp_def]
  · rw [list_toFinset_prod (L.map Prod.fst) (fun p => p) hnd]; simp [Function.comp_def]

theorem kill_consumed_mod3_core {m e z q : ℕ} {P : Finset ℕ}
    (hm0 : m ≠ 0) (hz : z.Prime) (hz3 : z % 3 = 1) (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ x ∈ P, (x + 1) = 2 ^ (m + 1) * z ^ e * ∏ x ∈ P, x)
    (hqP : q ∈ P) (hq3 : 3 ∣ q + 1)
    (hcons : q ∣ 1 + z ^ e ∨ ∃ p ∈ P, q ∣ p + 1) : False := by
  obtain ⟨-, S2, S3, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_dvd_mod3_two (2 ^ m + 1) (two_pow_mod_three_even (Nat.even_iff.mp hm))
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 hm0
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hcd
      omega
    have hcz : c ≠ z := by omega
    have hcP : c ∈ P := S2 c hcp hc2 (by simpa using hcz) hcd
    have hcq : c = q := S3 3 Nat.prime_three (by norm_num) (by simp; omega) c hcP q hqP (by omega) hq3
    subst hcq
    rcases hcons with hqz | ⟨p, hpP, hqp⟩
    · exact S_sq hP (prime_dvd_prime_pow hz) E hcp hc2 (by simpa using hcz) ((mul_dvd_mul hcd hqz).mul_right _)
    · exact S4 c hcp hc2 (by simpa using hcz) hcd p hpP hqp
  · have h3m : 3 ∣ 2 ^ m + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases hm with ⟨k, rfl⟩; omega))
    exact S4 3 Nat.prime_three (by norm_num) (by simp; omega) h3m q hqP hq3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem kill_d2_weight5 {m e z : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (he2 : e % 4 = 2) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz_mem : z ∈ ([31, 179, 349, 499, 1439] : List ℕ)) : False := by
  let bigP : List ℕ := [19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let tbl : List (ℕ × List (ℕ × ℕ)) := [
    (31, [(13, 0), (37, 0), (7, 13), (19, 37), (5, 19), (3, 5)]),
    (179, [(37, 0), (433, 0), (19, 37), (7, 433), (31, 433), (5, 19), (3, 5)]),
    (349, [(60901, 0), (37, 60901), (823, 60901), (19, 37), (103, 823), (5, 19), (13, 103), (3, 5), (7, 13)]),
    (499, [(13, 0), (61, 0), (157, 0), (7, 13), (31, 61), (79, 157), (5, 79), (3, 5)]),
    (1439, [(1035361, 0), (487, 1035361), (1063, 1035361), (61, 487), (7, 1063), (19, 1063), (31, 61), (5, 19), (3, 5)])
  ]
  let checkEntry : (ℕ × List (ℕ × ℕ)) → Bool := fun entry =>
    let z0 := entry.1; let L := entry.2
    (L.foldl (fun (acc : Bool × List ℕ) item =>
      let p := item.1; let src := item.2
      (acc.1 && ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) || bigP.contains p) && (p != 2) && (p != z0) && !acc.2.contains p &&
        (if src == 0 then (1 + z0 ^ 2) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
       acc.2 ++ [p])) (true, [])).1 &&
    decide (2 * (L.map Prod.fst).prod ≤ (L.map (fun x => x.1 + 1)).prod)
  have hAll : tbl.all checkEntry = true := by decide
  have hCov : ([31, 179, 349, 499, 1439] : List ℕ).all (fun z0 => tbl.any (fun e => e.1 == z0)) = true := by decide
  have hcov := List.all_eq_true.mp hCov z hz_mem
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨z0, L⟩, hmem, heqz⟩ := hcov
  dsimp only at heqz; subst heqz
  have hok := List.all_eq_true.mp hAll (z0, L) hmem
  dsimp only [checkEntry] at hok
  have hk := (Bool.and_eq_true _ _).mp hok
  have hzd : 1 + z0 ^ 2 ∣ 1 + z0 ^ e := one_add_pow_dvd_of_odd_mul (z := z0) (by omega : e % (2 * 2) = 2)
  obtain ⟨hFP, hfnum, hfden⟩ := closed_of_chain_list_d (d := 2) hz hbigP hzd hP E L hk.1
  exact weight_kill hz hP hFP E (by rw [hfnum, hfden]; exact decide_eq_true_eq.mp hk.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem kill_d2_consumed3 {m e z : ℕ} {P : Finset ℕ}
    (hm0 : m ≠ 0) (hz : z.Prime) (he2 : e % 4 = 2) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz_mem : z ∈ ([139, 199, 271] : List ℕ)) : False := by
  let bigP : List ℕ := [19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let tbl : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
    (139, 5, 19, [(9661, 0), (4831, 9661), (151, 4831), (19, 151), (5, 19), (3, 5)]),
    (199, 5, 619, [(19801, 0), (9901, 19801), (4951, 9901), (619, 4951), (5, 619), (31, 619), (3, 5)]),
    (271, 11, 43, [(36721, 0), (7, 36721), (43, 36721), (61, 36721), (11, 43), (31, 61), (3, 11)])
  ]
  let checkEntry : (ℕ × ℕ × ℕ × List (ℕ × ℕ)) → Bool := fun item =>
    let z0 := item.1; let q := item.2.1; let s := item.2.2.1; let L := item.2.2.2
    let ps := L.map Prod.fst
    (z0 % 3 == 1) && ps.contains q && ((q + 1) % 3 == 0) &&
    (if s == 0 then (1 + z0 ^ 2) % q == 0 else ps.contains s && (s + 1) % q == 0) &&
    (L.foldl (fun (acc : Bool × List ℕ) it =>
      let p := it.1; let src := it.2
      (acc.1 && ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) || bigP.contains p) && (p != 2) && (p != z0) && !acc.2.contains p &&
        (if src == 0 then (1 + z0 ^ 2) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
       acc.2 ++ [p])) (true, [])).1
  have hAll : tbl.all checkEntry = true := by decide
  have hCov : ([139, 199, 271] : List ℕ).all (fun z0 => tbl.any (fun e => e.1 == z0)) = true := by decide
  have hcov := List.all_eq_true.mp hCov z hz_mem
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨z0, q, s, L⟩, hmem, heqz⟩ := hcov
  dsimp only at heqz; subst heqz
  have hok := List.all_eq_true.mp hAll (z0, q, s, L) hmem
  dsimp only [checkEntry] at hok
  have hk1 := (Bool.and_eq_true _ _).mp hok
  have hk2 := (Bool.and_eq_true _ _).mp hk1.1
  have hk3 := (Bool.and_eq_true _ _).mp hk2.1
  have hk4 := (Bool.and_eq_true _ _).mp hk3.1
  have hzd : 1 + z0 ^ 2 ∣ 1 + z0 ^ e := one_add_pow_dvd_of_odd_mul (z := z0) (by omega : e % (2 * 2) = 2)
  obtain ⟨hFP, -, -⟩ := closed_of_chain_list_d (d := 2) hz hbigP hzd hP E L hk1.2
  have hqP : q ∈ P := hFP (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using hk4.2))
  have hcons_b := hk2.2
  have hcons : q ∣ 1 + z0 ^ e ∨ ∃ p ∈ P, q ∣ p + 1 := by
    by_cases hs0 : s = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcons_b
      exact Or.inl ((Nat.dvd_of_mod_eq_zero hcons_b).trans hzd)
    · simp only [beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hcons_b
      exact Or.inr ⟨s, hFP (List.mem_toFinset.mpr hcons_b.1), Nat.dvd_of_mod_eq_zero hcons_b.2⟩
  exact kill_consumed_mod3_core hm0 hz (beq_iff_eq.mp hk4.1) hP E hqP
    (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hk3.2)) hcons

-- Unconditional Fermat exclusions for 5 <= z < 2100 (replaces parent H4.R1 hypotheses!):

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem no_small_prime_dvd_fermat_6_10 {t z : ℕ} (ht6 : 6 ≤ t) (ht10 : t ≤ 10)
    (hz : z.Prime) (hz5 : 5 ≤ z) (hz2100 : z < 2100) : ¬ z ∣ 2 ^ (2 ^ t) + 1 := by
  have hsq : ∀ (k r m : ℕ), 2 ^ (2 ^ k) ≡ r [MOD m] →
      2 ^ (2 ^ (k + 1)) ≡ (r * r) % m [MOD m] := by
    intro k r m h
    rw [pow_succ, pow_mul]
    exact (h.pow 2).trans (by rw [sq]; exact (Nat.mod_modEq _ _).symm)
  have hiter : ∀ (k m : ℕ),
      2 ^ (2 ^ k) ≡ (List.replicate k ()).foldl (fun r _ => r * r % m) 2 [MOD m] := by
    intro k m
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons]
      have hcomm : ∀ (n : ℕ) (a : ℕ),
          (List.replicate n ()).foldl (fun r _ => r * r % m) (a * a % m) =
          let v := (List.replicate n ()).foldl (fun r _ => r * r % m) a
          v * v % m := by
        intro n
        induction n with
        | zero => intro a; rfl
        | succ n ihn => intro a; simp only [List.replicate_succ, List.foldl_cons]; exact ihn (a * a % m)
      rw [hcomm]
      exact hsq k _ m ih
  let smallD : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  have hchk : ([6, 7, 8, 9, 10] : List ℕ).all (fun t0 =>
      (List.range 7).all (fun blk =>
        (List.range 300).all (fun r =>
          let z0 := 300 * blk + r
          decide (z0 < 5) || smallD.any (fun d => decide (d < z0) && (z0 % d == 0)) ||
          (((List.replicate t0 ()).foldl (fun a _ => a * a % z0) 2 + 1) % z0 != 0)))) = true := by decide
  have htmem : t ∈ ([6, 7, 8, 9, 10] : List ℕ) := by interval_cases t <;> decide
  have h1 := List.all_eq_true.mp hchk t htmem
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 (z / 300) (List.mem_range.mpr (by omega)))
    (z % 300) (List.mem_range.mpr (by omega))
  have hz_eq : 300 * (z / 300) + z % 300 = z := Nat.div_add_mod z 300
  dsimp only at h2; rw [hz_eq] at h2
  have hnd_z : smallD.any (fun d => decide (d < z) && (z % d == 0)) = false :=
    not_small_dvd_of_prime hz smallD (by decide)
  rw [hnd_z] at h2
  simp only [Bool.or_eq_true, Bool.or_false, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2
  have hne0 : ((List.replicate t ()).foldl (fun a _ => a * a % z) 2 + 1) % z ≠ 0 :=
    h2.resolve_left (by omega)
  intro hd
  have hmod := ((hiter t z).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
  exact hne0 hmod

theorem kill_fermat_t4_t5 {m e z : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hz2100 : z < 2100) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (ht : m % 32 = 16 ∨ m % 64 = 32) : False := by
  have hbigP : ∀ p ∈ ([19659695017, 20321481601, 22977034081, 26321586241, 28124567281, 32006777041, 33572023273, 33938666401, 34445328457, 37409056921, 38506913083, 42585348521, 67877332801, 70601170681, 85470037801, 98831298337, 105032736121, 108062830537, 108149228461, 110745390823, 116790411253, 120737471401, 128304237161, 133624337761, 137069088521, 167690566321, 174853916161, 216298456921, 216641645201, 227165634841, 236150096041, 269707666801, 303957468361, 356641641361, 494026946041, 526511408281, 539096783161, 605441180401, 698052650881, 795223177321, 914721449881, 1256240888281, 1550435471521, 1818631539961, 2418436052761, 2484329722201, 3014713114561, 3045613188841, 5121667335721, 5522257821121, 8177457331321, 8642490432721, 9162457369561, 6700417, 6922921, 9485321, 9602861, 10316017, 11384189, 12705841, 14199121, 16230041, 16718809, 17981947, 28137721, 30513097, 56008543, 56275441, 81523681, 102493609, 126667477, 220899323, 221945579, 432599183, 506669909, 508142377, 540070579, 604931233, 655342169, 727426751, 784119601, 1029492691, 1200229417, 1351728281, 1591050761, 1984563001, 2157833641, 2299999841, 2653804721, 3534389167, 3852708091, 4156262713, 4315667281, 4798962481, 5049019561, 6448958881, 6921586927, 7705416181, 7763701441, 8181637573, 11488517041, 13843173853, 15410832361, 15728212057, 16003388521, 16867864003, 16969333201, 17253574561, 17404710161, 335021, 337021, 341141, 353641, 373649, 388081, 389273, 389569, 394817, 400927, 401201, 431521, 433889, 461393, 480143, 491041, 531481, 539761, 552301, 563081, 571381, 587281, 595141, 597769, 610081, 637321, 662401, 685621, 686009, 696617, 697381, 735949, 747763, 779353, 838141, 903451, 926161, 949651, 1035361, 1064341, 1108561, 1123501, 1171981, 1460341, 1515541, 1639861, 1676281, 1721441, 1750267, 1806901, 1817177, 1873513, 1899301, 2080423, 3183673, 3350209, 76913, 77969, 81569, 81649, 83641, 85751, 87797, 89681, 90821, 93553, 94849, 99401, 100801, 106261, 107137, 109609, 112997, 117133, 121661, 122761, 124769, 131849, 132961, 135257, 135721, 136531, 139921, 140897, 146603, 147137, 151537, 155201, 161881, 163021, 164299, 178817, 186869, 199081, 201209, 202493, 205441, 209381, 218461, 223063, 227147, 245521, 273061, 276151, 276557, 277889, 282001, 301993, 302513, 303073, 307301, 324361, 29921, 30593, 30677, 30713, 30853, 31649, 33937, 34033, 34057, 34141, 34457, 34519, 35911, 36713, 36721, 37963, 38069, 39089, 39157, 39937, 40813, 41761, 41927, 42433, 42641, 45293, 45523, 45833, 46649, 48973, 50023, 53569, 53699, 54217, 54673, 55633, 56093, 56099, 56167, 56957, 57697, 58567, 59417, 59753, 60257, 60901, 61381, 63521, 65537, 66821, 67733, 68207, 68281, 69497, 71821, 75277, 13001, 13469, 13513, 13633, 13669, 13913, 14281, 14669, 14737, 15217, 15427, 15619, 15737, 15761, 16363, 16381, 16481, 17029, 17033, 17077, 17393, 17449, 17929, 18121, 18749, 19457, 19801, 20143, 20407, 20443, 20533, 20963, 21169, 22453, 23599, 23977, 24043, 24097, 24907, 25301, 25657, 25673, 25867, 26017, 26021, 26113, 26813, 26849, 27109, 27329, 27337, 27793, 27817, 27883, 28433, 28837, 4951, 4957, 4973, 5099, 5101, 5153, 5261, 5387, 5689, 5749, 6211, 6353, 6373, 6619, 6703, 6793, 6917, 6971, 6977, 7001, 7057, 7193, 7213, 7219, 7321, 7331, 7369, 7433, 7537, 7669, 7673, 7753, 7937, 8009, 8191, 8269, 8291, 8539, 8581, 8929, 9257, 9337, 9491, 9661, 9901, 10267, 10477, 10753, 11257, 11393, 11833, 12041, 12049, 12421, 12583, 12829, 2239, 2281, 2311, 2377, 2393, 2437, 2441, 2447, 2521, 2549, 2551, 2657, 2689, 2693, 2711, 2729, 2789, 2819, 2897, 2957, 3001, 3037, 3049, 3121, 3181, 3187, 3209, 3217, 3301, 3407, 3449, 3457, 3461, 3499, 3511, 3529, 3593, 3607, 3697, 3709, 3769, 3863, 3877, 3881, 4007, 4133, 4153, 4201, 4567, 4583, 4621, 4639, 4721, 4793, 4831, 4877] : List ℕ), p.Prime := pratt_all_prime
  obtain ⟨F1, F2, F3, -, -, F6, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  rcases ht with h16 | h32
  · have h65537p : Nat.Prime 65537 := hbigP 65537 (by decide)
    have h65537d : 65537 ∣ 2 ^ m + 1 := (by norm_num : 65537 ∣ 2 ^ 16 + 1).trans (tpd (d := 16) (by omega))
    have h65537P : 65537 ∈ P := F2 65537 h65537p (by norm_num) (by simp; omega) h65537d
    exact F6 3 Nat.prime_three (by norm_num) (by simp; omega) 65537 h65537P (by decide)
  · have hp1 : Nat.Prime 6700417 := hbigP 6700417 (by decide)
    have hp2 : Nat.Prime 3350209 := hbigP 3350209 (by decide)
    have hp3 : Nat.Prime 335021 := hbigP 335021 (by decide)
    have hd1 : 6700417 ∣ 2 ^ m + 1 := (by norm_num : 6700417 ∣ 2 ^ 32 + 1).trans (tpd (d := 32) (by omega))
    have hP1 : 6700417 ∈ P := F2 6700417 hp1 (by norm_num) (by simp; omega) hd1
    have hP2 : 3350209 ∈ P := F1 3350209 hp2 (by norm_num) (by simp; omega) 6700417 hP1 (by decide)
    have hP3 : 335021 ∈ P := F1 335021 hp3 (by norm_num) (by simp; omega) 3350209 hP2 (by decide)
    have h5P : 5 ∈ P := F1 5 Nat.prime_five (by norm_num) (by simp; omega) 3350209 hP2 (by decide)
    have heq := F3 3 Nat.prime_three (by norm_num) (by simp; omega) 5 h5P 335021 hP3 (by decide) (by decide)
    omega

-- Section 6. Main theorem combining d = 2, d = 4, and 8 | e.

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max 17 (max A1 (max A2 (max A3 A4))), ?_⟩
  intro n hn z hz hz5 hz2100 hs _mod3 hfive hseven heev hclean
  set a := padicValNat 2 n
  by_cases ha17 : a < 17
  · exact (by omega : a ≤ 17).trans (le_max_left _ _)
  have hm17 : 17 ≤ a := by omega
  have ha0 : a ≠ 0 := by omega
  have hzn : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hs z).mpr rfl).2.2
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hrz ((hs r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr k⟩)
    omega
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
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨F1, F2, F3, F4, -, F6, F7, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  -- Helper: when 4 | a, extract t >= 2 with 2^(2^t) + 1 | 2^a + 1 and a % 2^(t+1) = 2^t.
  have fermat_decomp : a % 4 = 0 →
      ∃ t : ℕ, 2 ≤ t ∧ a % 2 ^ (t + 1) = 2 ^ t ∧ 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1 := by
    intro ha4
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
  -- Unconditional a % 8 != 4 (for z != 17), a % 20 != 10 (for z != 5), a % 28 != 14 (for z != 5, z != 29):
  have h8 : z ≠ 17 → a % 8 ≠ 4 := by
    intro hne hmod
    have h17d : 17 ∣ 2 ^ a + 1 := (by norm_num : 17 ∣ 2 ^ 4 + 1).trans (tpd (d := 4) (by omega))
    have h17P : 17 ∈ P := F2 17 (by norm_num) (by norm_num) (by simp [Ne.symm hne]) h17d
    exact F6 3 Nat.prime_three (by norm_num) (by simp; omega) 17 h17P (by decide)
  have h20 : z ≠ 5 → a % 20 ≠ 10 := by
    intro hne hmod
    have h25d : 5 * 5 ∣ 2 ^ a + 1 := (by norm_num : 5 * 5 ∣ 2 ^ 10 + 1).trans (tpd (d := 10) (by omega))
    exact S_sq hP (prime_dvd_prime_pow hz) E Nat.prime_five (by norm_num) (by simp [Ne.symm hne])
      ((h25d.mul_right _).mul_right _)
  have h28 : z ≠ 5 → z ≠ 29 → a % 28 ≠ 14 := by
    intro hne5 hne29 hmod
    have h5d : 5 ∣ 2 ^ a + 1 := (by norm_num : 5 ∣ 2 ^ 14 + 1).trans (tpd (d := 14) (by omega))
    have h29d : 29 ∣ 2 ^ a + 1 := (by norm_num : 29 ∣ 2 ^ 14 + 1).trans (tpd (d := 14) (by omega))
    have h5P : 5 ∈ P := F2 5 Nat.prime_five (by norm_num) (by simp [Ne.symm hne5]) h5d
    have h29P : 29 ∈ P := F2 29 (by norm_num) (by norm_num) (by simp [Ne.symm hne29]) h29d
    have heq := F3 3 Nat.prime_three (by norm_num) (by simp; omega) 5 h5P 29 h29P (by decide) (by decide)
    omega
  -- Split Even (n.factorization z) into e % 4 = 2, e % 8 = 4, and e % 8 = 0:
  have he_ev_mod : n.factorization z % 2 = 0 := Nat.even_iff.mp heev
  by_cases hmod4 : n.factorization z % 4 = 2
  · -- LAYER d = 2 (e % 4 = 2):
    have hw_odd : Odd (n.factorization z / 2) := ⟨n.factorization z / 4, by omega⟩
    have hclean2 := (hclean 2 (n.factorization z / 2) (by decide) hw_odd (by omega)).2 1 (one_dvd _)
    have hsurv2 := d2_sieve hz hz5 hz2100 _ pratt_all_prime rfl hclean2
    have hpart2 : z = 5 ∨ z = 11 ∨ z = 181 ∨
        z ∈ ([31, 179, 349, 499, 1439] : List ℕ) ∨ z ∈ ([139, 199, 271] : List ℕ) := by
      have hchk : ([5, 11, 31, 139, 179, 181, 199, 271, 349, 499, 1439] : List ℕ).all (fun x =>
          x == 5 || x == 11 || x == 181 ||
          ([31, 179, 349, 499, 1439] : List ℕ).contains x ||
          ([139, 199, 271] : List ℕ).contains x) = true := by decide
      have hx := List.all_eq_true.mp hchk z hsurv2
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hx
      rcases hx with (((hA | hB) | hC) | hD) | hE
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl hC))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hE)))
    have hzd2 : 1 + z ^ 2 ∣ 1 + z ^ n.factorization z :=
      one_add_pow_dvd_of_odd_mul (z := z) (by omega : n.factorization z % (2 * 2) = 2)
    rcases hpart2 with rfl | rfl | rfl | hw5 | hc3
    · -- z = 5, e % 4 = 2 -> H1 (forces 7, 13 | n and e = 2 or 41 <= e)
      have h13P : 13 ∈ P := F7 13 (by norm_num) (by norm_num) (by decide) ((by norm_num : 13 ∣ 1 + 5 ^ 2).trans hzd2)
      have h7P : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13P (by decide)
      have hf5 := (hfive rfl).1
      have he5 : n.factorization 5 = 2 ∨ 41 ≤ n.factorization 5 := by
        rcases hf5 with h | h | h
        · exact Or.inl h
        · omega
        · exact Or.inr h
      exact (h1 n hn 5 Nat.prime_five hs (Or.inl ⟨rfl, hmod4, he5, hPn 7 h7P, hPn 13 h13P⟩) hclean).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · -- z = 11, e % 4 = 2 -> prove a % 4 = 2, (3, 5, 7, 31, 61) | n -> H1!
      have h61P : 61 ∈ P := F7 61 (by norm_num) (by norm_num) (by decide) ((by norm_num : 61 ∣ 1 + 11 ^ 2).trans hzd2)
      have h31P : 31 ∈ P := F1 31 (by norm_num) (by norm_num) (by decide) 61 h61P (by decide)
      have ha4 : a % 4 = 2 := by
        by_contra hne2
        rcases Nat.even_or_odd a with ha_ev | ha_odd
        · have ha40 : a % 4 = 0 := by have := Nat.even_iff.mp ha_ev; omega
          obtain ⟨t, ht2, hmod_t, hFt⟩ := fermat_decomp ha40
          have htne4 : t ≠ 4 := fun h => kill_fermat_t4_t5 hz (by norm_num) hz2100 hP E (Or.inl (by simpa [h] using hmod_t))
          have htne5 : t ≠ 5 := fun h => kill_fermat_t4_t5 hz (by norm_num) hz2100 hP E (Or.inr (by simpa [h] using hmod_t))
          have htne2 : t ≠ 2 := fun h => h8 (by decide) (by simpa [h] using hmod_t)
          obtain ⟨q, hqp, hq2, hq5, hq3, hqF⟩ := exists_fermat_prime_ge9 ht2
          have hqge := fermat_prime_ge_pow hqp hq2 hqF
          have hq257 : 257 ≤ q := by
            by_cases ht3 : t = 3
            · subst ht3; have := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 257)).mp hqF; omega
            · have ht6 : 6 ≤ t := by omega
              have hpow : 128 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ t + 1))
              by_cases ht10 : t ≤ 10
              · have := no_small_prime_dvd_fermat_6_10 ht6 ht10 hqp (by have := hqp.two_le; omega)
                by_contra hlt; exact this (by omega) hqF
              · have hpow2 : 4096 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ t + 1))
                omega
          have hqP : q ∈ P := F2 q hqp hq2 (by simp; omega) (hqF.trans hFt)
          have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = q := fun p hp hd =>
            F3 3 Nat.prime_three (by norm_num) (by decide) p hp q hqP hd hq3
          have hqcl : ∀ p ∈ P, ¬ q ∣ p + 1 := F4 q hqp hq2 (by simp; omega) (hqF.trans hFt)
          have h5P : 5 ∉ P := fun h5 => by have := h3u 5 h5 (by decide); omega
          have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := fun p hp hd => h5P (F1 5 Nat.prime_five (by norm_num) (by decide) p hp hd)
          exact kill_small_b3 hz (by norm_num) he2 hm17 hP hzP E h5cl (Or.inr ⟨q, hqP, hq257, h3u, hqcl⟩)
        · have h3a : 3 ∣ 2 ^ a + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases ha_odd with ⟨k, hk⟩; omega))
          have h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1 := F4 3 Nat.prime_three (by norm_num) (by decide) h3a
          have h5P : 5 ∉ P := fun h5 => h3cl 5 h5 (by decide)
          have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := fun p hp hd => h5P (F1 5 Nat.prime_five (by norm_num) (by decide) p hp hd)
          exact kill_small_b3 hz (by norm_num) he2 hm17 hP hzP E h5cl (Or.inl h3cl)
      have h5dvd : 5 ∣ 2 ^ a + 1 := (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (d := 2) (by omega))
      have h5P : 5 ∈ P := F2 5 Nat.prime_five (by norm_num) (by decide) h5dvd
      have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) (by decide) 5 h5P (by decide)
      have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
        F3 3 Nat.prime_three (by norm_num) (by decide) p hp 5 h5P hd (by decide)
      have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := F4 5 Nat.prime_five (by norm_num) (by decide) h5dvd
      have h7P : 7 ∈ P := by
        by_contra h7n; exact kill_no7_amod4 hz (by norm_num) he2 hm17 hP h7n E h3u h5cl
      exact (h1 n hn 11 hz hs (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hmod4, ha4, h20 (by decide),
        h28 (by decide) (by decide), hPn 3 h3P, hPn 5 h5P, hPn 7 h7P, hPn 31 h31P, hPn 61 h61P⟩)))) hclean).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · -- z = 181, e % 4 = 2 -> prove a % 4 = 2, (3, 5, 7, 8191, 16381) | n -> H1!
      have h16381p : Nat.Prime 16381 := pratt_all_prime 16381 (by decide)
      have h8191p : Nat.Prime 8191 := pratt_all_prime 8191 (by decide)
      have h16381P : 16381 ∈ P := F7 16381 h16381p (by norm_num) (by decide) ((by norm_num : 16381 ∣ 1 + 181 ^ 2).trans hzd2)
      have h8191P : 8191 ∈ P := F1 8191 h8191p (by norm_num) (by decide) 16381 h16381P (by decide)
      have ha4 : a % 4 = 2 := by
        by_contra hne2
        rcases Nat.even_or_odd a with ha_ev | ha_odd
        · have ha40 : a % 4 = 0 := by have := Nat.even_iff.mp ha_ev; omega
          obtain ⟨t, ht2, hmod_t, hFt⟩ := fermat_decomp ha40
          have htne4 : t ≠ 4 := fun h => kill_fermat_t4_t5 hz (by norm_num) hz2100 hP E (Or.inl (by simpa [h] using hmod_t))
          have htne5 : t ≠ 5 := fun h => kill_fermat_t4_t5 hz (by norm_num) hz2100 hP E (Or.inr (by simpa [h] using hmod_t))
          have htne2 : t ≠ 2 := fun h => h8 (by decide) (by simpa [h] using hmod_t)
          obtain ⟨q, hqp, hq2, hq5, hq3, hqF⟩ := exists_fermat_prime_ge9 ht2
          have hqge := fermat_prime_ge_pow hqp hq2 hqF
          have hq257 : 257 ≤ q := by
            by_cases ht3 : t = 3
            · subst ht3; have := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 257)).mp hqF; omega
            · have ht6 : 6 ≤ t := by omega
              by_cases ht10 : t ≤ 10
              · have := no_small_prime_dvd_fermat_6_10 ht6 ht10 hqp (by have := hqp.two_le; omega)
                by_contra hlt; exact this (by omega) hqF
              · have hpow2 : 4096 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ t + 1))
                omega
          have hqP : q ∈ P := F2 q hqp hq2 (by simp; omega) (hqF.trans hFt)
          have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = q := fun p hp hd =>
            F3 3 Nat.prime_three (by norm_num) (by decide) p hp q hqP hd hq3
          have hqcl : ∀ p ∈ P, ¬ q ∣ p + 1 := F4 q hqp hq2 (by simp; omega) (hqF.trans hFt)
          have h5P : 5 ∉ P := fun h5 => by have := h3u 5 h5 (by decide); omega
          have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := fun p hp hd => h5P (F1 5 Nat.prime_five (by norm_num) (by decide) p hp hd)
          exact kill_small_b3 hz (by norm_num) he2 hm17 hP hzP E h5cl (Or.inr ⟨q, hqP, hq257, h3u, hqcl⟩)
        · have h3a : 3 ∣ 2 ^ a + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases ha_odd with ⟨k, hk⟩; omega))
          have h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1 := F4 3 Nat.prime_three (by norm_num) (by decide) h3a
          have h5P : 5 ∉ P := fun h5 => h3cl 5 h5 (by decide)
          have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := fun p hp hd => h5P (F1 5 Nat.prime_five (by norm_num) (by decide) p hp hd)
          exact kill_small_b3 hz (by norm_num) he2 hm17 hP hzP E h5cl (Or.inl h3cl)
      have h5dvd : 5 ∣ 2 ^ a + 1 := (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (d := 2) (by omega))
      have h5P : 5 ∈ P := F2 5 Nat.prime_five (by norm_num) (by decide) h5dvd
      have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) (by decide) 5 h5P (by decide)
      have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
        F3 3 Nat.prime_three (by norm_num) (by decide) p hp 5 h5P hd (by decide)
      have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := F4 5 Nat.prime_five (by norm_num) (by decide) h5dvd
      have h7P : 7 ∈ P := by
        by_contra h7n; exact kill_no7_amod4 hz (by norm_num) he2 hm17 hP h7n E h3u h5cl
      exact (h1 n hn 181 hz hs (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hmod4, ha4, h20 (by decide),
        h28 (by decide) (by decide), hPn 3 h3P, hPn 5 h5P, hPn 7 h7P, hPn 8191 h8191P, hPn 16381 h16381P⟩)))) hclean).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact absurd (kill_d2_weight5 hz hmod4 hP E hw5) id
    · exact absurd (kill_d2_consumed3 ha0 hz hmod4 hP E hc3) id
  · by_cases hmod8 : n.factorization z % 8 = 4
    · -- LAYER d = 4 (e % 8 = 4):
      have hw_odd : Odd (n.factorization z / 4) := ⟨n.factorization z / 8, by omega⟩
      have hclean4 := (hclean 4 (n.factorization z / 4) (by decide) hw_odd (by omega)).2 1 (one_dvd _)
      have hsurv4 := d4_sieve hz hz5 hz2100 _ pratt_all_prime rfl hclean4
      have hz_or : z = 5 ∨ z = 7 ∨ z = 11 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsurv4; exact hsurv4
      have hzd4 : 1 + z ^ 4 ∣ 1 + z ^ n.factorization z :=
        one_add_pow_dvd_of_odd_mul (z := z) (by omega : n.factorization z % (2 * 4) = 4)
      rcases hz_or with rfl | rfl | rfl
      · -- z = 5, e % 8 = 4 -> H1 (forces 79, 157, 313 | n and e = 4 or 41 <= e)
        have h313P : 313 ∈ P := F7 313 (by norm_num) (by norm_num) (by decide) ((by norm_num : 313 ∣ 1 + 5 ^ 4).trans hzd4)
        have h157P : 157 ∈ P := F1 157 (by norm_num) (by norm_num) (by decide) 313 h313P (by decide)
        have h79P : 79 ∈ P := F1 79 (by norm_num) (by norm_num) (by decide) 157 h157P (by decide)
        have hf5 := (hfive rfl).1
        have he5 : n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5 := by
          rcases hf5 with h | h | h
          · omega
          · exact Or.inl h
          · exact Or.inr h
        exact (h1 n hn 5 Nat.prime_five hs (Or.inr (Or.inl ⟨rfl, hmod8, he5, hPn 79 h79P, hPn 157 h157P, hPn 313 h313P⟩)) hclean).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · -- z = 7, e % 8 = 4: excluded by parent hseven!
        exact absurd hmod8 ((hseven rfl).2 4 (by decide))
      · -- z = 11, e % 8 = 4: 7321 -> 523 -> 131 -> 3, plus 4^5 = 1 mod 11 kills all a!
        exfalso
        have h7321p : Nat.Prime 7321 := pratt_all_prime 7321 (by decide)
        have h7321P : 7321 ∈ P := F7 7321 h7321p (by norm_num) (by decide) ((by norm_num : 7321 ∣ 1 + 11 ^ 4).trans hzd4)
        have h523P : 523 ∈ P := F1 523 (by norm_num) (by norm_num) (by decide) 7321 h7321P (by decide)
        have h131P : 131 ∈ P := F1 131 (by norm_num) (by norm_num) (by decide) 523 h523P (by decide)
        rcases Nat.even_or_odd a with ha_ev | ha_odd
        · obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_dvd_mod3_two (2 ^ a + 1) (two_pow_mod_three_even (Nat.even_iff.mp ha_ev))
          have hc2 : c ≠ 2 := by
            rintro rfl
            have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
            have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2a).mp hcd; omega
          have hc11 : c ≠ 11 := by
            rintro rfl
            obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by have := Nat.even_iff.mp ha_ev; omega⟩
            rw [hk] at hcd
            exact not_dvd_two_pow_mul_of_odd_ord (b := 2) (u := 5) (k := k) hz (by norm_num) ⟨2, by norm_num⟩ (by decide) hcd
          have hcP : c ∈ P := F2 c hcp hc2 (by simp [hc11]) hcd
          have hceq : c = 131 := F3 3 Nat.prime_three (by norm_num) (by decide) c hcP 131 h131P (by omega) (by decide)
          subst hceq
          exact F4 131 (by norm_num) (by norm_num) (by decide) hcd 523 h523P (by decide)
        · have h3a : 3 ∣ 2 ^ a + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases ha_odd with ⟨k, hk⟩; omega))
          exact F4 3 Nat.prime_three (by norm_num) (by decide) h3a 131 h131P (by decide)
    · -- LAYER 8 | e (e % 8 = 0):
      have he8 : n.factorization z % 8 = 0 := by omega
      by_cases hz5eq : z = 5
      · -- z = 5, 8 | e -> prove 64 | e, 41 <= e, e % 256 != 128, e % 1024 != 512 -> H1!
        subst hz5eq
        obtain ⟨hf5_sz, hf5_ex⟩ := hfive rfl
        have he41 : 41 ≤ n.factorization 5 := by rcases hf5_sz with h | h | h <;> omega
        have he16 : n.factorization 5 % 16 = 0 := by have := hf5_ex 8 (by decide); omega
        have he32 : n.factorization 5 % 32 = 0 := by have := hf5_ex 16 (by decide); omega
        have he64 : n.factorization 5 % 64 = 0 := by have := hf5_ex 32 (by decide); omega
        have he256 : n.factorization 5 % 256 ≠ 128 := by
          intro h128
          have h257d : 257 ∣ 1 + 5 ^ n.factorization 5 :=
            (binary_certificate (true :: List.replicate 7 false) (by decide) (by decide) : 257 ∣ 1 + 5 ^ 128).trans
              (one_add_pow_dvd_of_odd_mul (z := 5) (by omega : n.factorization 5 % (2 * 128) = 128))
          have h257P : 257 ∈ P := F7 257 (by norm_num) (by norm_num) (by decide) h257d
          have h43P : 43 ∈ P := F1 43 (by norm_num) (by norm_num) (by decide) 257 h257P (by decide)
          have h11P : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 43 h43P (by decide)
          have := F3 3 Nat.prime_three (by norm_num) (by decide) 257 h257P 11 h11P (by decide) (by decide)
          omega
        have he1024 : n.factorization 5 % 1024 ≠ 512 := by
          intro h512
          have h19457p : Nat.Prime 19457 := pratt_all_prime 19457 (by decide)
          have h19457d : 19457 ∣ 1 + 5 ^ n.factorization 5 :=
            (binary_certificate (true :: List.replicate 9 false) (by decide) (by decide) : 19457 ∣ 1 + 5 ^ 512).trans
              (one_add_pow_dvd_of_odd_mul (z := 5) (by omega : n.factorization 5 % (2 * 512) = 512))
          have h19457P : 19457 ∈ P := F7 19457 h19457p (by norm_num) (by decide) h19457d
          exact F6 3 Nat.prime_three (by norm_num) (by decide) 19457 h19457P (by decide)
        exact (h1 n hn 5 Nat.prime_five hs (Or.inr (Or.inr (Or.inl ⟨rfl, he64, he41, he256, he1024⟩))) hclean).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · -- 7 <= z < 2100, 8 | e: full PR #44895 engine!
        have hz7 : 7 ≤ z := by
          have : z ≠ 6 := by rintro rfl; norm_num at hz
          omega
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
        -- Step 2: Case split on 5 | n.
        by_cases h5n : 5 ∣ n
        · have h5P : 5 ∈ P := (hmem_P 5 Nat.prime_five (by norm_num) (by omega)).mpr h5n
          have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) (by simp; omega) 5 h5P (by decide)
          have h3n : 3 ∣ n := (hmem_P 3 Nat.prime_three (by norm_num) (by omega)).mp h3P
          have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
            F3 3 Nat.prime_three (by norm_num) (by simp; omega) p hp 5 h5P hd (by decide)
          by_cases ha4 : a % 4 = 2
          · -- 5 | n, a % 4 = 2 -> kills z = 7, forces 7 | n, forces (not 13|n -> z < 211) -> H2!
            have h5dvd : 5 ∣ 2 ^ a + 1 :=
              (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (by omega : a % (2 * 2) = 2))
            have h5cl : ∀ p ∈ P, ¬ 5 ∣ p + 1 := F4 5 Nat.prime_five (by norm_num) (by simp; omega) h5dvd
            have hzne7 : z ≠ 7 := by
              rintro rfl
              exact kill_z7_amod4 he2 hm17 hP hzP E h3u h5cl
            have hz11 : 11 ≤ z := by
              have : z ≠ 8 ∧ z ≠ 9 ∧ z ≠ 10 :=
                ⟨by rintro rfl; norm_num at hz, by rintro rfl; norm_num at hz, by rintro rfl; norm_num at hz⟩
              omega
            have h7P : 7 ∈ P := by
              by_contra h7n; exact kill_no7_amod4 hz hz11 he2 hm17 hP h7n E h3u h5cl
            have h7n : 7 ∣ n := (hmem_P 7 (by norm_num) (by norm_num) (by omega)).mp h7P
            have h13_imp : ¬ 13 ∣ n → z < 211 := by
              intro h13n
              by_contra hge
              have h13cl : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp hd =>
                h13n ((hmem_P 13 (by norm_num) (by norm_num) (by omega)).mp
                  (F1 13 (by norm_num) (by norm_num) (by simp; omega) p hp hd))
              have h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1 := F6 7 (by norm_num) (by norm_num) (by simp; omega)
              have h13P : 13 ∉ P := fun h => h13n ((hmem_P 13 (by norm_num) (by norm_num) (by omega)).mp h)
              exact kill_no13_amod4_ge211 hz (by omega) he2 hm17 hP h13P E h3u h5cl h13cl h49cl
            exact (h2 n hn z hz hz11 hz2100 hs he8 ha4 (h20 hz5eq) (h28 hz5eq) h3n h5n h7n h13_imp hclean).trans
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
          · -- 5 | n, 4 | a -> forces (a % 8 = 4, z = 17) or (a % 16 = 8, z = 257), 64 | e, 7 | n -> H3!
            obtain ⟨t, ht2, hmod_t, hFt⟩ := fermat_decomp (by omega)
            have ht_pair : t = 2 ∨ t = 3 := by
              by_contra hne
              by_cases ht4 : t = 4
              · exact kill_fermat_t4_t5 hz hz7 hz2100 hP E (Or.inl (by simpa [ht4] using hmod_t))
              by_cases ht5 : t = 5
              · exact kill_fermat_t4_t5 hz hz7 hz2100 hP E (Or.inr (by simpa [ht5] using hmod_t))
              obtain ⟨q, hqp, hq2, hq5, hq3, hqF⟩ := exists_fermat_prime_ge9 ht2
              have hqge := fermat_prime_ge_pow hqp hq2 hqF
              have hqz : q ≠ z := by
                rintro rfl
                by_cases ht10 : t ≤ 10
                · exact no_small_prime_dvd_fermat_6_10 (by omega) ht10 hz hz5 hz2100 hqF
                · have hpow : 4096 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ t + 1))
                  omega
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
                  have := h3u 257 h257P (by norm_num); omega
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
            exact (h3 n hn z hz h17_257 hs he64 h3n h5n h7n hclean).trans
              ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
        · -- not (5 | n) -> collapses to z = 17, a % 8 = 4, 64 | e -> H4!
          have h5P : 5 ∉ P := fun h => h5n ((hmem_P 5 Nat.prime_five (by norm_num) (by omega)).mp h)
          have h5cl : ∀ q ∈ P, ¬ 5 ∣ q + 1 := fun q hq hd =>
            h5P (F1 5 Nat.prime_five (by norm_num) (by simp; omega) q hq hd)
          have ha4 : a % 4 = 0 := by
            by_contra hne
            have h5dvd : 5 ∣ 2 ^ a + 1 :=
              (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (by omega : a % (2 * 2) = 2))
            exact h5P (F2 5 Nat.prime_five (by norm_num) (by simp; omega) h5dvd)
          obtain ⟨t, ht2, hmod_t, hFt⟩ := fermat_decomp ha4
          by_cases ht4 : t = 4
          · exact absurd (kill_fermat_t4_t5 hz hz7 hz2100 hP E (Or.inl (by simpa [ht4] using hmod_t))) id
          by_cases ht5 : t = 5
          · exact absurd (kill_fermat_t4_t5 hz hz7 hz2100 hP E (Or.inr (by simpa [ht5] using hmod_t))) id
          obtain ⟨q, hqp, hq2, hq5, hq3, hqF⟩ := exists_fermat_prime_ge9 ht2
          have hqge := fermat_prime_ge_pow hqp hq2 hqF
          by_cases hqz : q = z
          · rw [hqz] at hqF hqge
            have ht_pair : t = 2 ∨ t = 3 := by
              by_contra hne
              by_cases ht10 : t ≤ 10
              · exact no_small_prime_dvd_fermat_6_10 (by omega) ht10 hz hz5 hz2100 hqF
              · have hpow : 4096 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ t + 1))
                omega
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
              have hdiv : ∀ p ∈ ({3, 7, 11, 13, 31} : Finset ℕ), p ∣ n := by
                intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with rfl | rfl | rfl | rfl | rfl
                · exact hPn 3 h3P
                · exact hPn 7 h7P
                · exact hPn 11 h11P
                · exact hPn 13 h13P
                · exact hPn 31 h31P
              have hpair_n : (43 ∣ n ∧ 61 ∣ n) ∨ (43 ∣ n ∧ 67 ∣ n) ∨ (61 ∣ n ∧ 67 ∣ n) := by
                rcases hpair with ⟨h43, h61⟩ | ⟨h43, h67⟩ | ⟨h61, h67⟩
                · exact Or.inl ⟨hPn 43 h43, hPn 61 h61⟩
                · exact Or.inr (Or.inl ⟨hPn 43 h43, hPn 67 h67⟩)
                · exact Or.inr (Or.inr ⟨hPn 61 h61, hPn 67 h67⟩)
              exact (h4 n hn hs he64 (by simpa using hmod_t) h5n hdiv hpair_n hclean).trans
                ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
            · have hz257 : z = 257 := (Nat.prime_dvd_prime_iff_eq hz (by norm_num : Nat.Prime 257)).mp hqF
              subst hz257
              have h9cl : ∀ p ∈ P, ¬ 9 ∣ p + 1 := F6 3 Nat.prime_three (by norm_num) (by decide)
              exact (kill_z257_even he2 hm17 hP h5P E h5cl h9cl).elim
          · have hq257 : 257 ≤ q := by
              by_cases ht2' : t = 2
              · subst ht2'
                have hz17 : z = 17 := by by_contra hne; exact h8 hne (by simpa using hmod_t)
                have hq17 : q = 17 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 17)).mp hqF
                omega
              by_cases ht3' : t = 3
              · subst ht3'
                have hq257' : q = 257 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 257)).mp hqF
                omega
              by_cases ht10 : t ≤ 10
              · by_contra hlt
                exact no_small_prime_dvd_fermat_6_10 (by omega) ht10 hqp (by have := hqp.two_le; omega) (by omega) hqF
              · have hpow : 4096 ≤ 2 ^ (t + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ t + 1))
                omega
            have hqP : q ∈ P := F2 q hqp hq2 (by simp [hqz]) (hqF.trans hFt)
            have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = q := fun p hp hd =>
              F3 3 Nat.prime_three (by norm_num) (by simp; omega) p hp q hqP hd hq3
            have hqcl : ∀ p ∈ P, ¬ q ∣ p + 1 := F4 q hqp hq2 (by simp [hqz]) (hqF.trans hFt)
            exact (kill_small_b3 hz hz7 he2 hm17 hP hzP E h5cl (Or.inr ⟨q, hqP, hq257, h3u, hqcl⟩)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1
