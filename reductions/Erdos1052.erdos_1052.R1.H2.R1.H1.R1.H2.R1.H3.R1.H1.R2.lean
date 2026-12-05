import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R2
-- Strengthens and splits H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1
-- (z = 5 is the unique repeated odd prime, e = v5(n) > 283 is odd, a = padicValNat 2 n is even).
--
-- Proved unconditionally in main:
-- 1. Since Odd e, 3 | 1 + 5^e, so 3 in P and 3 is CLOSED in P (no p in P has 3 | p + 1).
-- 2. Eliminates 4 | a completely (so a % 4 = 2): if 4 | a, writing a = 2^k * u with k >= 2
--    and Odd u gives a prime q_F | 2^(2^k) + 1 | 2^a + 1 with 3 | q_F + 1 and 9 <= q_F,
--    forcing q_F in P with 3 | q_F + 1, contradicting 3 closed.
-- 3. Eliminates all 16 odd primes d in {5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79}
--    dividing a via explicit prime divisors q | 2^(2*d) + 1 with 3 | q + 1 (contradicting 3 closed).
-- 4. Using pure-rational telescoping 5-leaf bounds (peeling j = 1..4 and bounding j >= 5 by 3125/3122)
--    together with sharpened parent trees for {7, 13, 103, 823, 31, 61, 487, 127, 19, 37, 73, 79, 157, 313, 199, 397}:
--    - Eliminates 3 | a (since 13 | 2^6 + 1 closes 13, giving <= 1.9973 < 2).
--    - Forces all 9 primes {3, 7, 13, 19, 31, 37, 61, 73, 79} | n unconditionally.
--    - Forces 103 | n or 157 | n unconditionally (<= 1.9949 < 2 when both absent).
-- Splits cleanly into 3 disjoint subcases: (103 | n and 157 | n), (103 | n and not 157 | n),
-- and (not 103 | n and 157 | n).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 (tpd)

-- H1: a % 4 = 2, 17 small odd primes excluded from a, {3, 7, 13, 19, 31, 37, 61, 73, 79} | n, 103 | n, 157 | n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    padicValNat 2 n ≤ A

-- H2: same with 103 | n and not (157 | n).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → ¬ 157 ∣ n →
    padicValNat 2 n ≤ A

-- H3: same with not (103 | n) and 157 | n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    ¬ 103 ∣ n → 157 ∣ n →
    padicValNat 2 n ≤ A

-- Section 1. Helpers, Fermat mod 3, and pure-rational telescoping 5-leaf bounds.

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

theorem close_20 {m : ℕ} {KK R : ℚ} (hm : 20 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 20) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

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

theorem prod_range_pow5_bound (J : ℕ) : ∀ (M : ℚ), 5 ≤ M →
    ∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * M) / ((5 : ℚ) ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ j ∈ Finset.range J, ((5 : ℚ) ^ (j + 1) * M) / ((5 : ℚ) ^ (j + 1) * M - 2) =
        ∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * (5 * M)) / ((5 : ℚ) ^ j * (5 * M) - 2) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hstep]
    have hih := ih (5 * M) (by linarith)
    have hmul : (∏ j ∈ Finset.range J, ((5 : ℚ) ^ j * (5 * M)) / ((5 : ℚ) ^ j * (5 * M) - 2)) *
        (M / (M - 2)) ≤ ((5 * M) / (5 * M - 3)) * (M / (M - 2)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hstep2 : ((5 * M) / (5 * M - 3)) * (M / (M - 2)) ≤ M / (M - 3) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      have hdiff : M * ((5 * M - 3) * (M - 2)) - 5 * M * M * (M - 3) = 2 * M * M + 6 * M := by ring
      have hpos : 0 ≤ 2 * M * M + 6 * M := by nlinarith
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

theorem leaf5_box_bound {j0 : ℕ} (hj0 : 1 ≤ j0) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ j0 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ S, β q ≤ ((5 : ℚ) ^ j0) / ((5 : ℚ) ^ j0 - 3) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let key : ℕ → ℕ × ℕ := fun q => (padicValNat 2 (q + 1) - 1, padicValNat 5 (q + 1) - j0)
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q).1 * 2 * (5 ^ (key q).2 * 5 ^ j0) := by
    intro q hq; obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_five).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hv5 : padicValNat 5 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
            (Nat.prime_five.dvd_of_dvd_pow hd); omega), zero_add, padicValNat.prime_pow]
    simp only [key, hv2, hv5]
    rw [show 2 ^ (k - 1) * 2 = 2 ^ k by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ],
      ← pow_add, Nat.sub_add_cancel hj, hkj]
  let f : ℕ × ℕ → ℚ := fun ab =>
    ((2 : ℚ) ^ ab.1 * ((5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0)) /
      ((2 : ℚ) ^ ab.1 * ((5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q).1 * (5 ^ (key q).2 * 5 ^ j0)
    have hq2X : q + 1 = 2 * X := by rw [hqeq]; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q).1 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 5 ^ (key q).2 := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5)
      have h23 : 5 ≤ 5 ^ (key q).2 * 5 ^ j0 := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]; simp only [f, X]; push_cast; ring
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
    have h2 : (1 : ℚ) ≤ (5 : ℚ) ^ ab.2 := one_le_pow₀ (by norm_num)
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
      have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    have h23 : (5 : ℚ) ≤ (5 : ℚ) ^ ab.2 * (5 : ℚ) ^ j0 := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ ab ∈ S.image key, f ab := (Finset.prod_image hinj).symm
  have h2 : ∏ ab ∈ S.image key, f ab ≤ ∏ ab ∈ Finset.range K ×ˢ Finset.range J, f ab :=
    prod_subset_one_le himg_sub (fun ab hab => zero_le_one.trans (hf_ge1 ab (himg_sub hab))) hf_ge1
  rw [Finset.prod_product_right] at h2
  have h3 : ∏ b ∈ Finset.range J, ∏ a ∈ Finset.range K, f (a, b) ≤
      ∏ b ∈ Finset.range J, ((5 : ℚ) ^ b * (5 : ℚ) ^ j0) / ((5 : ℚ) ^ b * (5 : ℚ) ^ j0 - 2) := by
    refine Finset.prod_le_prod (fun b hb => Finset.prod_nonneg fun a ha => ?_) fun b _ => ?_
    · exact zero_le_one.trans (hf_ge1 (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
    · have hM3 : (3 : ℚ) ≤ (5 : ℚ) ^ b * (5 : ℚ) ^ j0 := by
        have hb : (1 : ℚ) ≤ (5 : ℚ) ^ b := one_le_pow₀ (by norm_num)
        have hj : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
          have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
        nlinarith
      exact prod_range_two_pow K _ hM3
  have hM5 : (5 : ℚ) ≤ (5 : ℚ) ^ j0 := by
    have : 5 ≤ 5 ^ j0 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
  exact hle_f.trans (h1.le.trans (h2.trans (h3.trans (prod_range_pow5_bound J _ hM5))))

theorem leaf5_fixed_j_bound {k0 j : ℕ} (hk0 : 1 ≤ k0) (hj : 1 ≤ j) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k, k0 ≤ k ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j) / ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j - 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - k0
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q) * 2 ^ k0 * 5 ^ j := by
    intro q hq; obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_five).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    simp only [key, hv2]; rw [← pow_add, Nat.sub_add_cancel hk, hkj]
  let f : ℕ → ℚ := fun a =>
    ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j)) /
      ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q) * (2 ^ (k0 - 1) * 5 ^ j)
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5)
      have h23 : 5 ≤ 2 ^ (k0 - 1) * 5 ^ j := by nlinarith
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
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j := by
      have : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    have h23 : (5 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ a ∈ S.image key, f a := (Finset.prod_image hinj).symm
  have h2 : ∏ a ∈ S.image key, f a ≤ ∏ a ∈ Finset.range K, f a :=
    prod_subset_one_le himg_sub (fun a ha => zero_le_one.trans (hf_ge1 a (himg_sub ha))) hf_ge1
  have hM3 : (3 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (5 : ℚ) ^ j := by
    have h2' : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (5 : ℚ) ≤ (5 : ℚ) ^ j := by
      have : 5 ≤ 5 ^ j := le_trans (by norm_num) (Nat.le_self_pow (by omega) 5); exact_mod_cast this
    nlinarith
  exact hle_f.trans (h1.le.trans (h2.trans (prod_range_two_pow K _ hM3)))

-- Section 2. Kept-parent lemmas (for z = 5, 3 closed).

theorem nx7_no3 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 13 ∨ 97 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx7_no13 {p : ℕ} (hp : p.Prime) (h13 : p ≠ 13) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h49 : ¬ 49 ∣ p + 1) : 139 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h49 (by decide))

theorem nx13_no37 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 103 ∨ 337 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx103_no37 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 823 ∨ 2059 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx823_no3 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    21397 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 26 := by omega
  obtain rfl : p = 823 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx31_no3 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 61 ∨ 433 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx61_no37 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 487 ∨ 1219 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx487_no3 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    9739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 487 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx127_no3 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    1777 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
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
  interval_cases k <;>
    first | omega | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx79_no3 {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 157 ∨ 631 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 79 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx157_no3 {p : ℕ} (hp : p.Prime) (hd : 157 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 313 ∨ 2511 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 157 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx313_no3 {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    2503 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 313 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx199_no3 {p : ℕ} (hp : p.Prime) (hd : 199 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 397 ∨ 6367 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 32 := by omega
  obtain rfl : p = 199 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx397_no3 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    5557 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 397 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp; done) | (exact h3 (by decide))

-- Section 3. Tight 5-leaf peel bound (peeling j = 1..4, bounding j >= 5 by 3125 / 3122).

theorem leaf5_tight_bound {S : Finset ℕ} {β : ℕ → ℚ} {w19 w79 b199 : ℚ}
    (hSp : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j)
    (h19 : 19 ∈ S → β 19 = w19) (h79 : 79 ∈ S → β 79 = w79) (h199 : 199 ∈ S → β 199 = b199)
    (hw19 : 1 ≤ w19) (hw79 : 1 ≤ w79) (hb199 : 1 ≤ b199) :
    ∏ q ∈ S, β q ≤
      (w19 * w79 * (1280 / 1278) * (5120 / 5118) * (5120 / 5118)) *
      (b199 * (1600 / 1598)) *
      ((500 / 498) * (2000 / 1998) * (2000 / 1998)) *
      ((1250 / 1248) * (5000 / 4998) * (5000 / 4998)) *
      (3125 / 3122) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hv_pair : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat 5 (q + 1) ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * 5 ^ padicValNat 5 (q + 1) := by
    intro q hq; obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_five).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hv5 : padicValNat 5 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
            (Nat.prime_five.dvd_of_dvd_pow hd); omega), zero_add, padicValNat.prime_pow]
    exact ⟨hv2 ▸ hk, hv5 ▸ hj, by rwa [hv2, hv5]⟩
  set S1 := S.filter (fun q => padicValNat 5 (q + 1) = 1)
  set R1 := S.filter (fun q => ¬ padicValNat 5 (q + 1) = 1)
  set S2 := R1.filter (fun q => padicValNat 5 (q + 1) = 2)
  set R2 := R1.filter (fun q => ¬ padicValNat 5 (q + 1) = 2)
  set S3 := R2.filter (fun q => padicValNat 5 (q + 1) = 3)
  set R3 := R2.filter (fun q => ¬ padicValNat 5 (q + 1) = 3)
  set S4 := R3.filter (fun q => padicValNat 5 (q + 1) = 4)
  set S5 := R3.filter (fun q => ¬ padicValNat 5 (q + 1) = 4)
  -- j = 1: peel k <= 10 ({19, 79, 1279, 5119}), tail k >= 11 (5120 / 5118)
  have hS1 : ∏ q ∈ S1, β q ≤ w19 * w79 * (1280 / 1278) * (5120 / 5118) * (5120 / 5118) := by
    set S1_lo := S1.filter (fun q => padicValNat 2 (q + 1) ≤ 10)
    set S1_hi := S1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 10)
    have hsub : S1_lo ⊆ {19, 79, 1279, 5119} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h2.1
      rw [h2.2, pow_one] at hkj
      set k := padicValNat 2 (q + 1)
      have hk10 : k ≤ 10 := h1.2
      have hqp := hSp q h2.1
      have hq_val : q = 2 ^ k * 5 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;>
        first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) | (right; right; right; rfl) | (norm_num at hqp; done)
    let g1 : ℕ → ℚ := fun x =>
      if x = 19 then w19 else if x = 79 then w79 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hlo : ∏ q ∈ S1_lo, β q ≤ w19 * w79 * (1280 / 1278) * (5120 / 5118) := by
      have h1 : ∏ q ∈ S1_lo, β q ≤ ∏ q ∈ S1_lo, g1 q := by
        refine Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1) fun q hq => ?_
        have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        by_cases e19 : q = 19; · subst e19; simp [g1, h19 hqS]
        by_cases e79 : q = 79; · subst e79; simp [g1, h79 hqS]
        simp only [g1, if_neg e19, if_neg e79]; exact (hβ q hqS).2
      have h2 := prod_subset_one_le (f := g1) hsub
        (fun q hq => by
          have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
          rcases hqA with rfl | rfl | rfl | rfl <;> (simp [g1]; try linarith; try norm_num))
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> (simp [g1]; try linarith; try norm_num))
      have h3 : ∏ q ∈ ({19, 79, 1279, 5119} : Finset ℕ), g1 q = w19 * w79 * (1280 / 1278) * (5120 / 5118) := by
        have hp : ∏ q ∈ ({19, 79, 1279, 5119} : Finset ℕ), g1 q = g1 19 * (g1 79 * (g1 1279 * g1 5119)) := by simp
        rw [hp]; simp only [g1]; norm_num; ring
      linarith
    have hhi : ∏ q ∈ S1_hi, β q ≤ 5120 / 5118 := by
      have h := leaf5_fixed_j_bound (k0 := 11) (j := 1) (by norm_num) (by norm_num) S1_hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun q => padicValNat 2 (q + 1) ≤ 10) β]
    have hnn : 0 ≤ w19 * w79 * (1280 / 1278) * (5120 / 5118) := by
      have : 0 ≤ w19 := by linarith
      have : 0 ≤ w79 := by linarith
      positivity
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1) hnn
  -- j = 2: peel k <= 6 ({199}), tail k >= 7 (1600 / 1598)
  have hS2 : ∏ q ∈ S2, β q ≤ b199 * (1600 / 1598) := by
    set S2_lo := S2.filter (fun q => padicValNat 2 (q + 1) ≤ 6)
    set S2_hi := S2.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 6)
    have hsub : S2_lo ⊆ {199} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h3.1
      rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1)
      have hk6 : k ≤ 6 := h1.2
      have hqp := hSp q h3.1
      have hq_val : q = 2 ^ k * 25 - 1 := by omega
      simp only [Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | rfl | (norm_num at hqp; done)
    have hlo : ∏ q ∈ S2_lo, β q ≤ b199 := by
      have h1 := prod_subset_one_le (f := fun _ => b199) hsub (fun _ _ => by linarith) (fun _ _ => hb199)
      have h0 : ∏ q ∈ S2_lo, β q ≤ ∏ _ ∈ S2_lo, b199 := by
        refine Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1) fun q hq => ?_
        have hq199 : q = 199 := Finset.mem_singleton.mp (hsub hq)
        have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
        rw [hq199] at hqS ⊢; exact le_of_eq (h199 hqS)
      rw [Finset.prod_singleton] at h1; exact h0.trans h1
    have hhi : ∏ q ∈ S2_hi, β q ≤ 1600 / 1598 := by
      have h := leaf5_fixed_j_bound (k0 := 7) (j := 2) (by norm_num) (by norm_num) S2_hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h3.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S2 (fun q => padicValNat 2 (q + 1) ≤ 6) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)
      (by linarith)
  -- j = 3: peel k <= 4 ({499, 1999}), tail k >= 5 (2000 / 1998)
  have hS3 : ∏ q ∈ S3, β q ≤ (500 / 498) * (2000 / 1998) * (2000 / 1998) := by
    set S3_lo := S3.filter (fun q => padicValNat 2 (q + 1) ≤ 4)
    set S3_hi := S3.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 4)
    have hsub : S3_lo ⊆ {499, 1999} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h4.1
      rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1); have hk4 : k ≤ 4 := h1.2
      have hqp := hSp q h4.1; have hq_val : q = 2 ^ k * 125 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
    have hlo : ∏ q ∈ S3_lo, β q ≤ (500 / 498) * (2000 / 1998) := by
      have h0 : ∏ q ∈ S3_lo, β q ≤ ∏ q ∈ S3_lo, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1)
          (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).2)
      have h1 := prod_subset_one_le (f := fun (q : ℕ) => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub
        (fun q hq => by have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA; rcases hqA with rfl | rfl <;> norm_num)
        (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> norm_num)
      rw [Finset.prod_pair (by norm_num)] at h1; exact h0.trans (h1.trans (by norm_num))
    have hhi : ∏ q ∈ S3_hi, β q ≤ 2000 / 1998 := by
      have h := leaf5_fixed_j_bound (k0 := 5) (j := 3) (by norm_num) (by norm_num) S3_hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h4.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S3 (fun q => padicValNat 2 (q + 1) ≤ 4) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1)
      (by norm_num)
  -- j = 4: peel k <= 3 ({1249, 4999}), tail k >= 4 (5000 / 4998)
  have hS4 : ∏ q ∈ S4, β q ≤ (1250 / 1248) * (5000 / 4998) * (5000 / 4998) := by
    set S4_lo := S4.filter (fun q => padicValNat 2 (q + 1) ≤ 3)
    set S4_hi := S4.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 3)
    have hsub : S4_lo ⊆ {1249, 4999} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
      have h5 := Finset.mem_filter.mp h4.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h5.1
      rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1); have hk3 : k ≤ 3 := h1.2
      have hqp := hSp q h5.1; have hq_val : q = 2 ^ k * 625 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
    have hlo : ∏ q ∈ S4_lo, β q ≤ (1250 / 1248) * (5000 / 4998) := by
      have h0 : ∏ q ∈ S4_lo, β q ≤ ∏ q ∈ S4_lo, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1)
          (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).2)
      have h1 := prod_subset_one_le (f := fun (q : ℕ) => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub
        (fun q hq => by have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA; rcases hqA with rfl | rfl <;> norm_num)
        (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> norm_num)
      rw [Finset.prod_pair (by norm_num)] at h1; exact h0.trans (h1.trans (by norm_num))
    have hhi : ∏ q ∈ S4_hi, β q ≤ 5000 / 4998 := by
      have h := leaf5_fixed_j_bound (k0 := 4) (j := 4) (by norm_num) (by norm_num) S4_hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
          have h5 := Finset.mem_filter.mp h4.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h5.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S4 (fun q => padicValNat 2 (q + 1) ≤ 3) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1)
      (by norm_num)
  -- j >= 5: box bound 3125 / 3122
  have hS5 : ∏ q ∈ S5, β q ≤ 3125 / 3122 := by
    have h := leaf5_box_bound (j0 := 5) (by norm_num) S5 β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
        obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h4.1
        exact ⟨padicValNat 2 (q + 1), padicValNat 5 (q + 1), hk1, by omega, hkj⟩)
    exact h.trans (by norm_num)
  -- Combine all 5 strata.
  have hR3 : ∏ q ∈ R3, β q ≤ ((1250 / 1248) * (5000 / 4998) * (5000 / 4998)) * (3125 / 3122) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R3 (fun q => padicValNat 5 (q + 1) = 4) β]
    exact mul_le_mul hS4 hS5
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1)
      (by norm_num)
  have hR2 : ∏ q ∈ R2, β q ≤ ((500 / 498) * (2000 / 1998) * (2000 / 1998)) *
      (((1250 / 1248) * (5000 / 4998) * (5000 / 4998)) * (3125 / 3122)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R2 (fun q => padicValNat 5 (q + 1) = 3) β]
    exact mul_le_mul hS3 hR3
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)
      (by norm_num)
  have hR1 : ∏ q ∈ R1, β q ≤ (b199 * (1600 / 1598)) *
      (((500 / 498) * (2000 / 1998) * (2000 / 1998)) *
        (((1250 / 1248) * (5000 / 4998) * (5000 / 4998)) * (3125 / 3122))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R1 (fun q => padicValNat 5 (q + 1) = 2) β]
    exact mul_le_mul hS2 hR2
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
      (by linarith)
  have hS : ∏ q ∈ S, β q ≤ (w19 * w79 * (1280 / 1278) * (5120 / 5118) * (5120 / 5118)) *
      ((b199 * (1600 / 1598)) *
        (((500 / 498) * (2000 / 1998) * (2000 / 1998)) *
          (((1250 / 1248) * (5000 / 4998) * (5000 / 4998)) * (3125 / 3122)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat 5 (q + 1) = 1) β]
    have hnn : 0 ≤ w19 * w79 * (1280 / 1278) * (5120 / 5118) * (5120 / 5118) := by
      have hw190 : 0 ≤ w19 := by linarith
      have hw790 : 0 ≤ w79 := by linarith
      positivity
    exact mul_le_mul hS1 hR1
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1) hnn
  linarith

-- Section 4. Unified tree-bound killer for z = 5, Odd e > 283 (3 closed).

theorem e_odd_forced {m e : ℕ} {P : Finset ℕ} (he283 : 283 < e) (hm20 : 20 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1) (h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1) :
    ((∀ p ∈ P, ¬ 13 ∣ p + 1) → False) ∧
    7 ∈ P ∧ 13 ∈ P ∧ 19 ∈ P ∧ 31 ∈ P ∧ 37 ∈ P ∧ 61 ∈ P ∧ 73 ∈ P ∧ 79 ∈ P ∧
      (103 ∈ P ∨ 157 ∈ P) := by
  have hK0 : 0 < 5 ^ e := by positivity
  have hKK : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (5 : ℚ) ^ 20 := by
    have hle : (5 : ℚ) ^ 20 ≤ (5 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / (5 : ℚ) ^ e ≤ 1 / (5 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) = 1 + 1 / (5 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  classical
  have run_kill : ∀ (no7 no13 cl13 no103 no31 no61 no19 no37 no73 no79 no157 : Prop),
      (no7 → 7 ∉ P) → (no13 → 13 ∉ P) → (cl13 → ∀ p ∈ P, ¬ 13 ∣ p + 1) →
      (no103 → 103 ∉ P) → (no31 → 31 ∉ P) → (no61 → 61 ∉ P) →
      (no19 → 19 ∉ P) → (no37 → 37 ∉ P) → (no73 → 73 ∉ P) →
      (no79 → 79 ∉ P) → (no157 → 157 ∉ P) →
      ∀ (w7 w31 w19 w79 : ℚ),
      w7 = (if no7 then 1
            else if no13 then (8 / 7) * (140 / 138)
            else if cl13 then (8 / 7) * (14 / 13)
            else if no103 then (8 / 7) * ((14 / 13) * (338 / 336))
            else (8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396))))) →
      w31 = (if no31 then 1
             else if no61 then (32 / 31) * (434 / 432)
             else (32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738)))) →
      w19 = (if no19 then 1
             else if no37 then (20 / 19) * (152 / 150)
             else if no73 then (20 / 19) * ((38 / 37) * (740 / 738))
             else (20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))) →
      w79 = (if no79 then 1
             else if no157 then (80 / 79) * (632 / 630)
             else (80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502)))) →
      (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (5 : ℚ) ^ 20) *
        ((((4 / 3) * w7 * w31 * ((128 / 127) * (1778 / 1776))) * (2048 / 2047)) *
          ((w19 * w79 * (1280 / 1278) * (5120 / 5118) * (5120 / 5118)) *
            (((200 / 199) * ((398 / 397) * (5558 / 5556))) * (1600 / 1598)) *
            ((500 / 498) * (2000 / 1998) * (2000 / 1998)) *
            ((1250 / 1248) * (5000 / 4998) * (5000 / 4998)) *
            (3125 / 3122))) < 2 →
      False := by
    intro no7 no13 cl13 no103 no31 no61 no19 no37 no73 no79 no157
      hno7 hno13 hcl13 hno103 hno31 hno61 hno19 hno37 hno73 hno79 hno157
      w7 w31 w19 w79 hw7 hw31 hw19 hw79 hnum
    let b823 : ℚ := (824 / 823) * (21398 / 21396)
    let b103 : ℚ := (104 / 103) * b823
    let b13 : ℚ := if cl13 then 14 / 13 else if no103 then (14 / 13) * (338 / 336) else (14 / 13) * b103
    let b7 : ℚ := if no13 then (8 / 7) * (140 / 138) else (8 / 7) * b13
    let b487 : ℚ := (488 / 487) * (9740 / 9738)
    let b61 : ℚ := (62 / 61) * b487
    let b31 : ℚ := if no61 then (32 / 31) * (434 / 432) else (32 / 31) * b61
    let b127 : ℚ := (128 / 127) * (1778 / 1776)
    let b73 : ℚ := (74 / 73) * (1460 / 1458)
    let b37 : ℚ := if no73 then (38 / 37) * (740 / 738) else (38 / 37) * b73
    let b19 : ℚ := if no37 then (20 / 19) * (152 / 150) else (20 / 19) * b37
    let b313 : ℚ := (314 / 313) * (2504 / 2502)
    let b157 : ℚ := (158 / 157) * b313
    let b79 : ℚ := if no157 then (80 / 79) * (632 / 630) else (80 / 79) * b157
    let b397 : ℚ := (398 / 397) * (5558 / 5556)
    let b199 : ℚ := (200 / 199) * b397
    let β : ℕ → ℚ := fun x =>
      if x = 3 then 4 / 3
      else if x = 7 then b7
      else if x = 13 then b13
      else if x = 103 then b103
      else if x = 823 then b823
      else if x = 31 then b31
      else if x = 61 then b61
      else if x = 487 then b487
      else if x = 127 then b127
      else if x = 19 then b19
      else if x = 37 then b37
      else if x = 73 then b73
      else if x = 79 then b79
      else if x = 157 then b157
      else if x = 313 then b313
      else if x = 199 then b199
      else if x = 397 then b397
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3; · subst e3; simp only [β]; norm_num
      by_cases e7 : p = 7
      · subst e7; rw [show β 7 = b7 by simp [β]]
        by_cases h13c : no13
        · simp only [b7, if_pos h13c]; norm_num
        · by_cases hcl : cl13
          · simp only [b7, b13, if_neg h13c, if_pos hcl]; norm_num
          · by_cases h103c : no103 <;> simp only [b7, b13, if_neg h13c, if_neg hcl, if_pos, if_neg, h103c] <;> norm_num [b103, b823]
      by_cases e13 : p = 13
      · subst e13; rw [show β 13 = b13 by simp [β]]
        by_cases hcl : cl13
        · simp only [b13, if_pos hcl]; norm_num
        · by_cases h103c : no103 <;> simp only [b13, if_neg hcl, if_pos, if_neg, h103c] <;> norm_num [b103, b823]
      by_cases e103 : p = 103; · subst e103; rw [show β 103 = b103 by simp [β]]; norm_num [b103, b823]
      by_cases e823 : p = 823; · subst e823; rw [show β 823 = b823 by simp [β]]; norm_num [b823]
      by_cases e31 : p = 31
      · subst e31; rw [show β 31 = b31 by simp [β]]
        by_cases h61c : no61 <;> simp only [b31, if_pos, if_neg, h61c] <;> norm_num [b61, b487]
      by_cases e61 : p = 61; · subst e61; rw [show β 61 = b61 by simp [β]]; norm_num [b61, b487]
      by_cases e487 : p = 487; · subst e487; rw [show β 487 = b487 by simp [β]]; norm_num [b487]
      by_cases e127 : p = 127; · subst e127; rw [show β 127 = b127 by simp [β]]; norm_num [b127]
      by_cases e19 : p = 19
      · subst e19; rw [show β 19 = b19 by simp [β]]
        by_cases h37c : no37
        · simp only [b19, if_pos h37c]; norm_num
        · by_cases h73c : no73 <;> simp only [b19, b37, if_neg h37c, if_pos, if_neg, h73c] <;> norm_num [b73]
      by_cases e37 : p = 37
      · subst e37; rw [show β 37 = b37 by simp [β]]
        by_cases h73c : no73 <;> simp only [b37, if_pos, if_neg, h73c] <;> norm_num [b73]
      by_cases e73 : p = 73; · subst e73; rw [show β 73 = b73 by simp [β]]; norm_num [b73]
      by_cases e79 : p = 79
      · subst e79; rw [show β 79 = b79 by simp [β]]
        by_cases h157c : no157 <;> simp only [b79, if_pos, if_neg, h157c] <;> norm_num [b157, b313]
      by_cases e157 : p = 157; · subst e157; rw [show β 157 = b157 by simp [β]]; norm_num [b157, b313]
      by_cases e313 : p = 313; · subst e313; rw [show β 313 = b313 by simp [β]]; norm_num [b313]
      by_cases e199 : p = 199; · subst e199; rw [show β 199 = b199 by simp [β]]; norm_num [b199, b397]
      by_cases e397 : p = 397; · subst e397; rw [show β 397 = b397 by simp [β]]; norm_num [b397]
      simp only [β, if_neg e3, if_neg e7, if_neg e13, if_neg e103, if_neg e823, if_neg e31,
        if_neg e61, if_neg e487, if_neg e127, if_neg e19, if_neg e37, if_neg e73, if_neg e79,
        if_neg e157, if_neg e313, if_neg e199, if_neg e397]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd hmin hne
      have hpp := (hP p hp).1; have hwp := (hBd p hp).2; have h3p := h3cl p hp
      have hcases : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨
          c = 127 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 79 ∨ c = 157 ∨ c = 313 ∨ c = 199 ∨ c = 397 := by
        by_contra hcon; push Not at hcon
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := hcon
        exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
          if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12,
          if_neg c13, if_neg c14, if_neg c15, if_neg c16, if_neg c17])
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hd h3p
      · rw [show β 7 = b7 by simp [β]]
        by_cases h13c : no13
        · simp only [b7, if_pos h13c]
          have hp13 : p ≠ 13 := fun he => hno13 h13c (he ▸ hp)
          exact far_step (c := 7) (N := 139) (by norm_num) (nx7_no13 hpp hp13 hd h3p (h49cl p hp)) hwp (by norm_num)
        · simp only [b7, if_neg h13c]
          rcases nx7_no3 hpp hd h3p with rfl | hfar
          · rw [show β 13 = b13 by simp [β]]; norm_num
          · by_cases hcl : cl13
            · simp only [b13, if_pos hcl]; exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num)
            · by_cases h103c : no103
              · simp only [b13, if_neg hcl, if_pos h103c]; exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num)
              · simp only [b13, if_neg hcl, if_neg h103c]; exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num [b103, b823])
      · rw [show β 13 = b13 by simp [β]]
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        by_cases hcl : cl13
        · exact absurd hd (hcl13 hcl p hp)
        · by_cases h103c : no103
          · simp only [b13, if_neg hcl, if_pos h103c]
            have hp103 : p ≠ 103 := fun he => hno103 h103c (he ▸ hp)
            exact far_step (c := 13) (N := 337) (by norm_num) ((nx13_no37 hpp hd h3p h7p).resolve_left hp103) hwp (by norm_num)
          · simp only [b13, if_neg hcl, if_neg h103c]
            rcases nx13_no37 hpp hd h3p h7p with rfl | hfar
            · rw [show β 103 = b103 by simp [β]]; norm_num [b103, b823]
            · exact far_step (c := 13) (N := 337) (by norm_num) hfar hwp (by norm_num [b103, b823])
      · rw [show β 103 = b103 by simp [β]]
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        rcases nx103_no37 hpp hd h3p h7p with rfl | hfar
        · rw [show β 823 = b823 by simp [β]]; norm_num [b103, b823]
        · exact far_step (c := 103) (N := 2059) (by norm_num) hfar hwp (by norm_num [b103, b823])
      · rw [show β 823 = b823 by simp [β]]
        exact far_step (c := 823) (N := 21397) (by norm_num) (nx823_no3 hpp hd h3p) hwp (by norm_num [b823])
      · rw [show β 31 = b31 by simp [β]]
        by_cases h61c : no61
        · simp only [b31, if_pos h61c]
          have hp61 : p ≠ 61 := fun he => hno61 h61c (he ▸ hp)
          exact far_step (c := 31) (N := 433) (by norm_num) ((nx31_no3 hpp hd h3p).resolve_left hp61) hwp (by norm_num)
        · simp only [b31, if_neg h61c]
          rcases nx31_no3 hpp hd h3p with rfl | hfar
          · rw [show β 61 = b61 by simp [β]]; norm_num [b61, b487]
          · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b61, b487])
      · rw [show β 61 = b61 by simp [β]]
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        rcases nx61_no37 hpp hd h3p h7p with rfl | hfar
        · rw [show β 487 = b487 by simp [β]]; norm_num [b61, b487]
        · exact far_step (c := 61) (N := 1219) (by norm_num) hfar hwp (by norm_num [b61, b487])
      · rw [show β 487 = b487 by simp [β]]
        exact far_step (c := 487) (N := 9739) (by norm_num) (nx487_no3 hpp hd h3p) hwp (by norm_num [b487])
      · rw [show β 127 = b127 by simp [β]]
        exact far_step (c := 127) (N := 1777) (by norm_num) (nx127_no3 hpp hd h3p) hwp (by norm_num [b127])
      · rw [show β 19 = b19 by simp [β]]
        by_cases h37c : no37
        · simp only [b19, if_pos h37c]
          have hp37 : p ≠ 37 := fun he => hno37 h37c (he ▸ hp)
          exact far_step (c := 19) (N := 151) (by norm_num) ((nx19_no3 hpp hd h3p).resolve_left hp37) hwp (by norm_num)
        · simp only [b19, if_neg h37c]
          rcases nx19_no3 hpp hd h3p with rfl | hfar
          · rw [show β 37 = b37 by simp [β]]; norm_num
          · by_cases h73c : no73
            · simp only [b37, if_pos h73c]; exact far_step (c := 19) (N := 151) (by norm_num) hfar hwp (by norm_num)
            · simp only [b37, if_neg h73c]; exact far_step (c := 19) (N := 151) (by norm_num) hfar hwp (by norm_num [b73])
      · rw [show β 37 = b37 by simp [β]]
        by_cases h73c : no73
        · simp only [b37, if_pos h73c]
          have hp73 : p ≠ 73 := fun he => hno73 h73c (he ▸ hp)
          exact far_step (c := 37) (N := 739) (by norm_num) ((nx37_no3 hpp hd h3p).resolve_left hp73) hwp (by norm_num)
        · simp only [b37, if_neg h73c]
          rcases nx37_no3 hpp hd h3p with rfl | hfar
          · rw [show β 73 = b73 by simp [β]]; norm_num [b73]
          · exact far_step (c := 37) (N := 739) (by norm_num) hfar hwp (by norm_num [b73])
      · rw [show β 73 = b73 by simp [β]]
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        exact far_step (c := 73) (N := 1459) (by norm_num) (nx73_no37 hpp hd h3p h7p) hwp (by norm_num [b73])
      · rw [show β 79 = b79 by simp [β]]
        by_cases h157c : no157
        · simp only [b79, if_pos h157c]
          have hp157 : p ≠ 157 := fun he => hno157 h157c (he ▸ hp)
          exact far_step (c := 79) (N := 631) (by norm_num) ((nx79_no3 hpp hd h3p).resolve_left hp157) hwp (by norm_num)
        · simp only [b79, if_neg h157c]
          rcases nx79_no3 hpp hd h3p with rfl | hfar
          · rw [show β 157 = b157 by simp [β]]; norm_num [b157, b313]
          · exact far_step (c := 79) (N := 631) (by norm_num) hfar hwp (by norm_num [b157, b313])
      · rw [show β 157 = b157 by simp [β]]
        rcases nx157_no3 hpp hd h3p with rfl | hfar
        · rw [show β 313 = b313 by simp [β]]; norm_num [b157, b313]
        · exact far_step (c := 157) (N := 2511) (by norm_num) hfar hwp (by norm_num [b157, b313])
      · rw [show β 313 = b313 by simp [β]]
        exact far_step (c := 313) (N := 2503) (by norm_num) (nx313_no3 hpp hd h3p) hwp (by norm_num [b313])
      · rw [show β 199 = b199 by simp [β]]
        rcases nx199_no3 hpp hd h3p with rfl | hfar
        · rw [show β 397 = b397 by simp [β]]; norm_num [b199, b397]
        · exact far_step (c := 199) (N := 6367) (by norm_num) hfar hwp (by norm_num [b199, b397])
      · rw [show β 397 = b397 by simp [β]]
        exact far_step (c := 397) (N := 5557) (by norm_num) (nx397_no3 hpp hd h3p) hwp (by norm_num [b397])
    obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (hK5 e) hK0 E β hBd h4β
    have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := fun q hq c hc h2 hd =>
      Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
    have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
    have hw7_bd : 1 ≤ w7 ∧ w7 ≤ 8 / 6 := by
      rw [hw7]; by_cases a1 : no7 <;> by_cases a2 : no13 <;> by_cases a3 : cl13 <;> by_cases a4 : no103 <;>
        simp only [if_pos, if_neg, a1, a2, a3, a4] <;> norm_num
    have hw31_bd : 1 ≤ w31 ∧ w31 ≤ 32 / 30 := by
      rw [hw31]; by_cases a1 : no31 <;> by_cases a2 : no61 <;> simp only [if_pos, if_neg, a1, a2] <;> norm_num
    have hw19_ge : 1 ≤ w19 := by
      rw [hw19]; by_cases a1 : no19 <;> by_cases a2 : no37 <;> by_cases a3 : no73 <;>
        simp only [if_pos, if_neg, a1, a2, a3] <;> norm_num
    have hw79_ge : 1 ≤ w79 := by
      rw [hw79]; by_cases a1 : no79 <;> by_cases a2 : no157 <;> simp only [if_pos, if_neg, a1, a2] <;> norm_num
    let β' : ℕ → ℚ := fun x => if x = 7 then w7 else if x = 31 then w31 else β x
    have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤ ((4 / 3) * w7 * w31 * b127) * (2048 / 2047) := by
      have hEq : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x =
          ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β' x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxP := hLP (Finset.mem_filter.mp hx).1
        by_cases hx7 : x = 7
        · subst hx7; have hn7 : ¬ no7 := fun h => hno7 h hxP
          have h7eq : w7 = b7 := by
            rw [hw7]; by_cases a2 : no13 <;> by_cases a3 : cl13 <;> by_cases a4 : no103 <;>
              simp [b7, b13, b103, b823, hn7, a2, a3, a4]
          simp [β', β, h7eq]
        by_cases hx31 : x = 31
        · subst hx31; have hn31 : ¬ no31 := fun h => hno31 h hxP
          have h31eq : w31 = b31 := by
            rw [hw31]; by_cases a2 : no61 <;> simp [b31, b61, b487, hn31, a2]
          simp [β', β, h31eq]
        simp [β', hx7, hx31]
      rw [hEq]
      have h := mersenne_bound β' (L.filter (fun x => ¬ 5 ∣ x + 1))
        (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, hn5⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
        (fun x hx => by
          have hxL := (Finset.mem_filter.mp hx).1
          by_cases hx7 : x = 7
          · subst hx7; rw [show β' 7 = w7 by simp [β']]; exact ⟨by linarith, by linarith⟩
          by_cases hx31 : x = 31
          · subst hx31; rw [show β' 31 = w31 by simp [β']]; exact ⟨by linarith, by linarith⟩
          simp only [β', if_neg hx7, if_neg hx31]; exact ⟨hpos x hxL, (hBd x (hLP hxL)).2⟩)
        (by rw [show β' 3 = 4 / 3 by simp [β', β], show β' 7 = w7 by simp [β'],
              show β' 31 = w31 by simp [β'], show β' 127 = b127 by simp [β', β]]
            exact ⟨by norm_num, hw7_bd.1, hw31_bd.1, by norm_num [b127]⟩)
      rw [show β' 3 = 4 / 3 by simp [β', β], show β' 7 = w7 by simp [β'],
        show β' 31 = w31 by simp [β'], show β' 127 = b127 by simp [β', β]] at h
      linarith
    set S := L.filter (fun x => 5 ∣ x + 1)
    have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j := by
      intro q hq; obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
        (hleaf5 q hqL)
      have hk1 : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        have hodd : Odd q := (hP q (hLP hqL)).1.odd_of_ne_two (hP q (hLP hqL)).2
        have h5o : Odd (5 ^ j) := Odd.pow (by decide)
        rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
        rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
      have hj1 : 1 ≤ j := by
        by_contra h0; have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at hkj
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
          (Nat.prime_five.dvd_of_dvd_pow (hkj ▸ hq5)); omega
      exact ⟨k, j, hk1, hj1, hkj⟩
    have hZ := leaf5_tight_bound (S := S) (β := β) (w19 := w19) (w79 := w79) (b199 := b199)
      (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
      hSform
      (fun h19S => by
        have hn19 : ¬ no19 := fun h => hno19 h (hLP (Finset.mem_filter.mp h19S).1)
        rw [show β 19 = b19 by simp [β], hw19]
        by_cases a2 : no37 <;> by_cases a3 : no73 <;> simp [b19, b37, b73, hn19, a2, a3])
      (fun h79S => by
        have hn79 : ¬ no79 := fun h => hno79 h (hLP (Finset.mem_filter.mp h79S).1)
        rw [show β 79 = b79 by simp [β], hw79]
        by_cases a2 : no157 <;> simp [b79, b157, b313, hn79, a2])
      (fun _ => by simp [β])
      hw19_ge hw79_ge (by norm_num [b199, b397])
    have hM_nn : 0 ≤ ((4 / 3) * w7 * w31 * b127) * (2048 / 2047) := by
      have hw70 : 0 ≤ w7 := by linarith
      have hw310 : 0 ≤ w31 := by linarith
      have hb1270 : 0 ≤ b127 := by norm_num [b127]
      positivity
    have hX : ∏ x ∈ L, β x ≤ (((4 / 3) * w7 * w31 * b127) * (2048 / 2047)) *
        ((w19 * w79 * (1280 / 1278) * (5120 / 5118) * (5120 / 5118)) *
          (b199 * (1600 / 1598)) *
          ((500 / 498) * (2000 / 1998) * (2000 / 1998)) *
          ((1250 / 1248) * (5000 / 4998) * (5000 / 4998)) *
          (3125 / 3122)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le) hM_nn
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) hprod_nn)
    have hRnn : 0 ≤ (((4 / 3) * w7 * w31 * b127) * (2048 / 2047)) *
        ((w19 * w79 * (1280 / 1278) * (5120 / 5118) * (5120 / 5118)) *
          (b199 * (1600 / 1598)) *
          ((500 / 498) * (2000 / 1998) * (2000 / 1998)) *
          ((1250 / 1248) * (5000 / 4998) * (5000 / 4998)) *
          (3125 / 3122)) := by
      have hw190 : 0 ≤ w19 := by linarith
      have hw790 : 0 ≤ w79 := by linarith
      have hb1990 : 0 ≤ b199 := by norm_num [b199, b397]
      exact mul_nonneg hM_nn (by positivity)
    exact close_20 hm20 (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
      (by norm_num) hRnn hnum
  -- Prove the 10 individual kills cleanly!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hcl13
    exact run_kill False False True False False False False False False False False
      False.elim False.elim (fun _ => hcl13) False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim
      ((8 / 7) * (14 / 13))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738))))
      ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))
      ((80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h7n
    exact run_kill True False False False False False False False False False False
      (fun _ => h7n) False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim
      1 ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738))))
      ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))
      ((80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h13n
    exact run_kill False True False False False False False False False False False
      False.elim (fun _ => h13n) False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim
      ((8 / 7) * (140 / 138)) ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738))))
      ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))
      ((80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h19n
    exact run_kill False False False False False False True False False False False
      False.elim False.elim False.elim False.elim False.elim False.elim (fun _ => h19n) False.elim False.elim False.elim False.elim
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738)))) 1
      ((80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h31n
    exact run_kill False False False False True False False False False False False
      False.elim False.elim False.elim False.elim (fun _ => h31n) False.elim False.elim False.elim False.elim False.elim False.elim
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396))))) 1
      ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))
      ((80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h37n
    exact run_kill False False False False False False False True False False False
      False.elim False.elim False.elim False.elim False.elim False.elim False.elim (fun _ => h37n) False.elim False.elim False.elim
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738))))
      ((20 / 19) * (152 / 150))
      ((80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h61n
    exact run_kill False False False False False True False False False False False
      False.elim False.elim False.elim False.elim False.elim (fun _ => h61n) False.elim False.elim False.elim False.elim False.elim
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * (434 / 432))
      ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))
      ((80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h73n
    exact run_kill False False False False False False False False True False False
      False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim (fun _ => h73n) False.elim False.elim
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738))))
      ((20 / 19) * ((38 / 37) * (740 / 738)))
      ((80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h79n
    exact run_kill False False False False False False False False False True False
      False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim (fun _ => h79n) False.elim
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738))))
      ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))) 1
      (by simp) (by simp) (by simp) (by simp) (by norm_num)
  · by_contra h; push Not at h; obtain ⟨h103n, h157n⟩ := h
    exact run_kill False False False True False False False False False False True
      False.elim False.elim False.elim (fun _ => h103n) False.elim False.elim False.elim False.elim False.elim False.elim (fun _ => h157n)
      ((8 / 7) * ((14 / 13) * (338 / 336)))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738))))
      ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))
      ((80 / 79) * (632 / 630))
      (by simp) (by simp) (by simp) (by simp) (by norm_num)

-- Section 5. Odd-prime sieve on a and main reduction theorem.

theorem kill_dvd_a_mod3 {m e d q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hm4 : m % 4 = 2) (hd2 : d % 2 = 1) (hdm : d ∣ m)
    (hqp : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q + 1)
    (hqd : q ∣ 2 ^ (2 * d) + 1) : False := by
  obtain ⟨-, S2, -, -, -, -, -, -⟩ := facts hP (hK5 e) E
  have hmod : m % (2 * (2 * d)) = 2 * d := mod_of_dvd_two_mod_four hdm hd2 hm4
  have hqP : q ∈ P := S2 q hqp hq2 (by simp [hq5]) (hqd.trans (tpd hmod))
  exact h3cl q hqP hq3

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max (max A1 A2) (max A3 19), fun n h hiff he283 heodd he6 he283d haeven _ => ?_⟩
  by_cases ha19 : padicValNat 2 n ≤ 19
  · omega
  have ha20 : 20 ≤ padicValNat 2 n := by omega
  set a := padicValNat 2 n
  set e := n.factorization 5
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨hP, h5P, E⟩ := setup h hiff
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨-, S2, -, S4, -, S6, S7, S8⟩ := facts hP (hK5 e) E
  have h3K : 3 ∣ 1 + 5 ^ e :=
    (by norm_num : 3 ∣ 1 + 5 ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1) (e := e) (by rw [mul_one]; exact Nat.odd_iff.mp heodd))
  have h3P : 3 ∈ P := S7 3 (by norm_num) (by norm_num) (by decide) h3K
  have h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1 := S8 3 (by norm_num) (by norm_num) (by decide) h3K
  have h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1 := fun p hp =>
    S6 7 (by norm_num) (by norm_num) (by decide) p hp
  -- Step 1: a % 4 = 2 via Fermat factor mod 3.
  have ha4 : a % 4 = 2 := by
    obtain ⟨t, ht⟩ := haeven
    by_contra hne
    have h4a : 4 ∣ a := by omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set k := padicValNat 2 a
    have ha0 : a ≠ 0 := by omega
    have hk2 : 2 ≤ k := (padicValNat_dvd_iff_le ha0).mp (by simpa using h4a)
    obtain ⟨u, hu⟩ : 2 ^ k ∣ a := pow_padicValNat_dvd
    have hu_odd : u % 2 = 1 := by
      by_contra h2
      have h2u : 2 ∣ u := by omega
      have hkp1 : 2 ^ (k + 1) ∣ a := by
        rw [hu, pow_succ]; exact mul_dvd_mul_left (2 ^ k) h2u
      have := (padicValNat_dvd_iff_le ha0).mp hkp1
      omega
    have hmod : a % (2 * 2 ^ k) = 2 ^ k := by
      have hpos : 0 < 2 ^ k := by positivity
      set q0 := u / 2
      have ha_eq : a = 2 ^ k + 2 * 2 ^ k * q0 := by
        have hu' : u = 2 * q0 + 1 := by omega
        calc a = 2 ^ k * u := hu
          _ = 2 ^ k * (2 * q0 + 1) := by rw [hu']
          _ = 2 ^ k + 2 * 2 ^ k * q0 := by ring
      rw [ha_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨q, hqp, hq2, hq5, hq3, hqd⟩ := exists_fermat_prime_ge9 hk2
    have hqP : q ∈ P := S2 q hqp hq2 (by simp [hq5]) (hqd.trans (tpd hmod))
    exact h3cl q hqP hq3
  -- Step 2: Forced primes and 13-not-closed from e_odd_forced.
  obtain ⟨h13ncl, h7P, h13P, h19P, h31P, h37P, h61P, h73P, h79P, h103_157⟩ :=
    e_odd_forced he283 ha20 hP h5P E h3cl h49cl
  -- Step 3: Exclude 3 and 16 odd primes from dividing a.
  have hno_d : ∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ a := by
    intro d hd hda
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hmod := mod_of_dvd_two_mod_four hda (by norm_num) ha4
      have h13a : 13 ∣ 2 ^ a + 1 := (by norm_num : 13 ∣ 2 ^ (2 * 3) + 1).trans (tpd hmod)
      exact h13ncl (S4 13 (by norm_num) (by norm_num) (by decide) h13a)
    · exact kill_dvd_a_mod3 (q := 41) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 29) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 53) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 137) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 1013) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 8681) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 149) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 10169) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 173) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 3761) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 1181) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 1709) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 269) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 569) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 293) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
    · exact kill_dvd_a_mod3 (q := 317) hP E h3cl ha4 (by norm_num) hda (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; reduce_mod_char))
  -- Step 4: Forced primes divide n.
  have hforced_n : ∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPn 3 h3P
    · exact hPn 7 h7P
    · exact hPn 13 h13P
    · exact hPn 19 h19P
    · exact hPn 31 h31P
    · exact hPn 37 h37P
    · exact hPn 61 h61P
    · exact hPn 73 h73P
    · exact hPn 79 h79P
  -- Step 5: Split on (103 | n, 157 | n).
  by_cases h103 : 103 ∣ n
  · by_cases h157 : 157 ∣ n
    · have := hA1 n h hiff he283 heodd he6 he283d ha4 hno_d hforced_n h103 h157
      omega
    · have := hA2 n h hiff he283 heodd he6 he283d ha4 hno_d hforced_n h103 h157
      omega
  · have h157 : 157 ∣ n := by
      rcases h103_157 with h103P | h157P
      · exact absurd (hPn 103 h103P) h103
      · exact hPn 157 h157P
    have := hA3 n h hiff he283 heodd he6 he283d ha4 hno_d hforced_n h103 h157
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2
