import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
Reduction of the even-exponent branch (H2) of the three-adic exponent-eleven problem in Erdos 1052.
Proves unconditionally:
  1. Excludes padicValNat 2 n % 4 = 2 via stripped Graham path weights on the six forced primes
     F6 = {7, 17, 67, 83, 331, 661} and a weighted 3-adic leaf bound.
  2. Forces F6 union {5} dividing n with source saturation for F6 and 3-adic budget at most 11.
  3. Eliminates Fermat levels 2, 4..19 (combining parent modular sieve with F7..F19),
     levels 21..23, 25..32, and high Fermat levels {36, 38, 39, 55, 58, 73, 77, 81}.
  4. Splits the surviving even exponents cleanly into H1 (a % 16 = 8, forcing {11, 43, 257}),
     H2 (a % 2^21 = 2^20), H3 (a % 2^25 = 2^24), and H4 (2^33 divides a), each carrying a
     Fermat prime witness R = 2 mod 3 dividing 2^a + 1 and residual 3-adic budget bounds.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound
  two_pow_of_no_odd_prime one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow kernel_balance_one
  zmod_ne_one)

-- H1: a % 16 = 8, forcing {5, 7, 11, 17, 43, 67, 83, 257, 331, 661} and residual budget <= 5.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    1000 ^ 6 < padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      ∀ r ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) →
    ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
      (q + 1).factorization 3 ≤ 5 →
    padicValNat 2 n ≤ A

-- H2: a % 2^21 = 2^20, forcing {5, 7, 17, 67, 83, 331, 661} and R >= 2^22 + 1 with budget <= 6.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {7, 17, 67, 83, 331, 661},
      ∀ r ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ 22 + 1 ≤ R ∧
      R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 17, 67, 83, 331, 661},
        (q + 1).factorization 3 ≤ 6) →
    padicValNat 2 n ≤ A

-- H3: a % 2^25 = 2^24, forcing {5, 7, 17, 67, 83, 331, 661} and R >= 2^26 + 1 with budget <= 6.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 ^ 25 = 2 ^ 24 →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {7, 17, 67, 83, 331, 661},
      ∀ r ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ 26 + 1 ≤ R ∧
      R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 17, 67, 83, 331, 661},
        (q + 1).factorization 3 ≤ 6) →
    padicValNat 2 n ≤ A

-- H4: 2^33 divides a with eight higher Fermat levels excluded and R >= 2^35 + 1.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    2 ^ 33 ∣ padicValNat 2 n → 0 < padicValNat 2 n →
    (∀ k ∈ ({36, 38, 39, 55, 58, 73, 77, 81} : Finset ℕ),
      padicValNat 2 n % (2 * 2 ^ k) ≠ 2 ^ k) →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {7, 17, 67, 83, 331, 661},
      ∀ r ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ r ∣ q + 1) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ 35 + 1 ≤ R ∧
      R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 17, 67, 83, 331, 661},
        (q + 1).factorization 3 ≤ 6) →
    padicValNat 2 n ≤ A

-- Section 1. Elimination of padicValNat 2 n % 4 = 2.

theorem std_dec {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    ((p : ℚ) + 1) / (p - 1) ≤ ((k : ℚ) + 1) / (k - 1) := by
  have h1 : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℚ) ≤ p := by exact_mod_cast hkp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem small_leaves_fin : ∀ q : Fin 401, q.val.Prime → q.val ≠ 2 → q.val ≠ 17 →
    3 ∣ q.val + 1 → q.val + 1 ∣ 373248 →
    q.val ∈ ({5, 11, 23, 47, 53, 71, 107, 191, 383} : Finset ℕ) := by decide +kernel

theorem small_leaves_excl {q : ℕ} (h : q ≤ 400) (hp : q.Prime) (h2 : q ≠ 2) (h17 : q ≠ 17)
    (hd : 3 ∣ q + 1) (hfac : ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3) :
    q ∈ ({5, 11, 23, 47, 53, 71, 107, 191, 383} : Finset ℕ) := by
  have hdvd : q + 1 ∣ 2 ^ 9 * 3 ^ 6 := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by decide)]
    intro r
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
    by_cases hr2 : r = 2
    · subst hr2
      have hpow : 2 ^ (q + 1).factorization 2 ≤ 401 :=
        (Nat.ordProj_le 2 (by omega)).trans (by omega)
      have hle : (q + 1).factorization 2 ≤ 9 := by
        by_contra hgt
        have h10 : 2 ^ 10 ≤ 2 ^ (q + 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [Nat.factorization_pow_self Nat.prime_two]
      omega
    · by_cases hr3 : r = 3
      · subst hr3
        have hpow : 3 ^ (q + 1).factorization 3 ≤ 401 :=
          (Nat.ordProj_le 3 (by omega)).trans (by omega)
        have hle : (q + 1).factorization 3 ≤ 6 := by
          by_contra hgt
          have h7 : 3 ^ 7 ≤ 3 ^ (q + 1).factorization 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [Nat.factorization_pow_self Nat.prime_three]
        omega
      · have hrpf : r ∉ (q + 1).primeFactors := fun hmem => by
          rcases hfac r hmem with rfl | rfl <;> contradiction
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hrpf
        rw [hrpf]
        exact Nat.zero_le _
  exact small_leaves_fin ⟨q, by omega⟩ hp h2 h17 hd (by simpa using hdvd)

theorem small_product_fin :
    ∀ S ∈ ({5, 11, 23, 47, 53, 71, 107, 191, 383} : Finset ℕ).powerset,
      (∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1)) ≤ 8 →
      (∏ q ∈ S, (if q = 5 then (6 / 5 : ℚ)
        else if q = 11 then 1728 / 1541
        else if q = 23 then 96 / 91
        else if q = 47 then 192 / 187
        else if q = 53 then 2592 / 2525
        else if q = 71 then 48 / 47
        else if q = 107 then 54 / 53
        else if q = 191 then 176 / 175
        else if q = 383 then 192 / 191
        else 1)) * (201 / 200 : ℚ) ^ (8 - ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1))
        ≤ 28179280429056 / 18725448594125 := by decide +kernel

theorem stripped_three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem stripped_obstruction {a : ℕ} {Q : Finset ℕ} (ha : 12 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p)
    (hfive : 5 ∣ 2 ^ a + 1) : False := by
  let w : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 7 then 1 else
    if p = 5 then 6 / 5 else
    if p = 11 then 1728 / 1541 else
    if p = 23 then 96 / 91 else
    if p = 31 then 3072 / 2921 else
    if p = 43 then 1584 / 1541 else
    if p = 47 then 192 / 187 else
    if p = 53 then 2592 / 2525 else
    if p = 61 then 2976 / 2921 else
    if p = 71 then 48 / 47 else
    if p = 127 then 96 / 95 else
    if p = 137 then 92 / 91 else
    if p = 191 then 176 / 175 else
    if p = 211 then 2544 / 2525 else
    if p = 257 then 1548 / 1541 else
    if p = 281 then 188 / 187 else
    if p = 421 then 2532 / 2525 else
    if p = 487 then 2928 / 2921 else
    ((p : ℚ) + 1) / (p - 1)
  have path_bounds : ∀ {p : ℕ}, p.Prime → p ≠ 3 → p ≠ 7 →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / (p - 1) := by
    intro p hp h3 h7
    have lower := one_add_le_B hp.two_le
    by_cases small : p < 488
    · exact (by decide +kernel : ∀ x : Fin 488, x.val.Prime → x.val ≠ 3 → x.val ≠ 7 →
        1 + 1 / (x.val : ℚ) ≤ w x.val ∧ w x.val ≤ ((x.val : ℚ) + 1) / (x.val - 1)) ⟨p, small⟩ hp h3 h7
    have eq : w p = ((p : ℚ) + 1) / (p - 1) := by
      simp [w, show ∀ t < 488, p ≠ t from fun t ht => by omega, *]
    rw [eq]
    exact ⟨lower, le_rfl⟩
  have bk := prime_dvd_prime_pow (e := 8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  have consumed : ∀ p ∈ Q, ¬ 5 ∣ p + 1 := by
    obtain ⟨_, _, _, cns, _, _, _, _⟩ := facts (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) bk E
    exact cns 5 (by decide) (by decide) (by decide) hfive
  have path_step : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({3} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hpQ c hcQ hd _ changed
    obtain ⟨hp, _, h3p, h7p, _⟩ := hQ p hpQ
    obtain ⟨_, _, h3c, h7c, _⟩ := hQ c hcQ
    have h5 : ¬ 5 ∣ p + 1 := consumed p hpQ
    have upper := (path_bounds hp h3p h7p).2
    by_cases hc5 : c = 5
    · exact False.elim (h5 (hc5 ▸ hd))
    by_cases hc11 : c = 11
    · subst c
      by_cases large : 109 ≤ p
      · calc (1+1/(11:ℚ))*w p ≤ (1+1/(11:ℚ))*(((109:ℚ)+1)/(109-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 11 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 10 := by omega
        have e : p = 11*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 10, Nat.Prime (11*j.val-1) →
          (1+1/(11:ℚ))*w (11*j.val-1) ≤ w 11) ⟨j,jbound⟩ hp
    by_cases hc23 : c = 23
    · subst c
      by_cases large : 229 ≤ p
      · calc (1+1/(23:ℚ))*w p ≤ (1+1/(23:ℚ))*(((229:ℚ)+1)/(229-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 23 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 10 := by omega
        have e : p = 23*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 10, Nat.Prime (23*j.val-1) →
          (1+1/(23:ℚ))*w (23*j.val-1) ≤ w 23) ⟨j,jbound⟩ hp
    by_cases hc31 : c = 31
    · subst c
      by_cases large : 433 ≤ p
      · calc (1+1/(31:ℚ))*w p ≤ (1+1/(31:ℚ))*(((433:ℚ)+1)/(433-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 31 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 14 := by omega
        have e : p = 31*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 14, Nat.Prime (31*j.val-1) →
          (1+1/(31:ℚ))*w (31*j.val-1) ≤ w 31) ⟨j,jbound⟩ hp
    by_cases hc43 : c = 43
    · subst c
      by_cases large : 601 ≤ p
      · calc (1+1/(43:ℚ))*w p ≤ (1+1/(43:ℚ))*(((601:ℚ)+1)/(601-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 43 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 14 := by omega
        have e : p = 43*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 14, Nat.Prime (43*j.val-1) →
          (1+1/(43:ℚ))*w (43*j.val-1) ≤ w 43) ⟨j,jbound⟩ hp
    by_cases hc47 : c = 47
    · subst c
      by_cases large : 563 ≤ p
      · calc (1+1/(47:ℚ))*w p ≤ (1+1/(47:ℚ))*(((563:ℚ)+1)/(563-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 47 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 12 := by omega
        have e : p = 47*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 12, Nat.Prime (47*j.val-1) →
          (1+1/(47:ℚ))*w (47*j.val-1) ≤ w 47) ⟨j,jbound⟩ hp
    by_cases hc53 : c = 53
    · subst c
      by_cases large : 317 ≤ p
      · calc (1+1/(53:ℚ))*w p ≤ (1+1/(53:ℚ))*(((317:ℚ)+1)/(317-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 53 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 53*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 6, Nat.Prime (53*j.val-1) →
          (1+1/(53:ℚ))*w (53*j.val-1) ≤ w 53) ⟨j,jbound⟩ hp
    by_cases hc61 : c = 61
    · subst c
      by_cases large : 853 ≤ p
      · calc (1+1/(61:ℚ))*w p ≤ (1+1/(61:ℚ))*(((853:ℚ)+1)/(853-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 61 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 14 := by omega
        have e : p = 61*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 14, Nat.Prime (61*j.val-1) →
          (1+1/(61:ℚ))*w (61*j.val-1) ≤ w 61) ⟨j,jbound⟩ hp
    by_cases hc71 : c = 71
    · subst c
      by_cases large : 283 ≤ p
      · calc (1+1/(71:ℚ))*w p ≤ (1+1/(71:ℚ))*(((283:ℚ)+1)/(283-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 71 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 4 := by omega
        have e : p = 71*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 4, Nat.Prime (71*j.val-1) →
          (1+1/(71:ℚ))*w (71*j.val-1) ≤ w 71) ⟨j,jbound⟩ hp
    by_cases hc127 : c = 127
    · subst c
      by_cases large : 761 ≤ p
      · calc (1+1/(127:ℚ))*w p ≤ (1+1/(127:ℚ))*(((761:ℚ)+1)/(761-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 127 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 6 := by omega
        have e : p = 127*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 6, Nat.Prime (127*j.val-1) →
          (1+1/(127:ℚ))*w (127*j.val-1) ≤ w 127) ⟨j,jbound⟩ hp
    by_cases hc137 : c = 137
    · subst c
      by_cases large : 547 ≤ p
      · calc (1+1/(137:ℚ))*w p ≤ (1+1/(137:ℚ))*(((547:ℚ)+1)/(547-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 137 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 4 := by omega
        have e : p = 137*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 4, Nat.Prime (137*j.val-1) →
          (1+1/(137:ℚ))*w (137*j.val-1) ≤ w 137) ⟨j,jbound⟩ hp
    by_cases hc191 : c = 191
    · subst c
      by_cases large : 4201 ≤ p
      · calc (1+1/(191:ℚ))*w p ≤ (1+1/(191:ℚ))*(((4201:ℚ)+1)/(4201-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 191 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 22 := by omega
        have e : p = 191*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 22, Nat.Prime (191*j.val-1) →
          (1+1/(191:ℚ))*w (191*j.val-1) ≤ w 191) ⟨j,jbound⟩ hp
    by_cases hc211 : c = 211
    · subst c
      by_cases large : 2531 ≤ p
      · calc (1+1/(211:ℚ))*w p ≤ (1+1/(211:ℚ))*(((2531:ℚ)+1)/(2531-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 211 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 12 := by omega
        have e : p = 211*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 12, Nat.Prime (211*j.val-1) →
          (1+1/(211:ℚ))*w (211*j.val-1) ≤ w 211) ⟨j,jbound⟩ hp
    by_cases hc257 : c = 257
    · subst c
      by_cases large : 3083 ≤ p
      · calc (1+1/(257:ℚ))*w p ≤ (1+1/(257:ℚ))*(((3083:ℚ)+1)/(3083-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 257 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 12 := by omega
        have e : p = 257*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 12, Nat.Prime (257*j.val-1) →
          (1+1/(257:ℚ))*w (257*j.val-1) ≤ w 257) ⟨j,jbound⟩ hp
    by_cases hc281 : c = 281
    · subst c
      by_cases large : 1123 ≤ p
      · calc (1+1/(281:ℚ))*w p ≤ (1+1/(281:ℚ))*(((1123:ℚ)+1)/(1123-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 281 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 4 := by omega
        have e : p = 281*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 4, Nat.Prime (281*j.val-1) →
          (1+1/(281:ℚ))*w (281*j.val-1) ≤ w 281) ⟨j,jbound⟩ hp
    by_cases hc421 : c = 421
    · subst c
      by_cases large : 5051 ≤ p
      · calc (1+1/(421:ℚ))*w p ≤ (1+1/(421:ℚ))*(((5051:ℚ)+1)/(5051-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 421 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 12 := by omega
        have e : p = 421*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 12, Nat.Prime (421*j.val-1) →
          (1+1/(421:ℚ))*w (421*j.val-1) ≤ w 421) ⟨j,jbound⟩ hp
    by_cases hc487 : c = 487
    · subst c
      by_cases large : 5843 ≤ p
      · calc (1+1/(487:ℚ))*w p ≤ (1+1/(487:ℚ))*(((5843:ℚ)+1)/(5843-1)) := by
               exact mul_le_mul_of_nonneg_left (upper.trans (std_dec (by decide) large)) (by norm_num)
             _ ≤ w 487 := by decide +kernel
      · obtain ⟨j,hj⟩ := hd
        have jbound : j < 12 := by omega
        have e : p = 487*j-1 := by omega
        rw [e] at hp ⊢
        exact (by decide +kernel : ∀ j : Fin 12, Nat.Prime (487*j.val-1) →
          (1+1/(487:ℚ))*w (487*j.val-1) ≤ w 487) ⟨j,jbound⟩ hp
    exact False.elim (changed (by simp [w, h3c, h7c, hc5, hc11, hc23, hc31, hc43, hc47, hc53, hc61, hc71, hc127, hc137, hc191, hc211, hc257, hc281, hc421, hc487]))
  have hb : ∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp =>
    let ⟨hp', _, h3, h7, _⟩ := hQ p hp
    path_bounds hp' h3 h7
  obtain ⟨L, hL, leaf, hmain⟩ := master_gen (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
    bk (by decide) E w hb path_step
  let T := L.filter (fun q => 3 ∣ q + 1)
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hm : ∀ q ∈ M, ∃ i, q + 1 = 2 ^ i := by
    intro q hq
    obtain ⟨hql, hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound w M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [w])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := stripped_three_budget (fun q h => ⟨(hQ q h).1, (hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q + 1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB : ∏ q ∈ T, w q ≤ 28179280429056 / 18725448594125 := by
    let S := T.filter (· ≤ 400)
    let R := T \ S
    have hST : S ⊆ T := filter_subset _ _
    have hsmall : S ⊆ ({5, 11, 23, 47, 53, 71, 107, 191, 383} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqT, hq400⟩ := mem_filter.mp hq
      have hqQ := hQ q (sub hqT)
      exact small_leaves_excl hq400 hqQ.1 hqQ.2.1 hqQ.2.2.2.2 (mem_filter.mp hqT).2
        (fun r hr => or_iff_not_imp_left.mpr (fun hr2 => mem_singleton.mp
          (leaf q (mem_filter.mp hqT).1 r (Nat.prime_of_mem_primeFactors hr) hr2
            (Nat.dvd_of_mem_primeFactors hr))))
    have hrest : ∀ {q}, q ∈ R → q ∈ T ∧ 400 < q := by
      intro q h
      obtain ⟨ht, hn⟩ := mem_sdiff.mp h
      exact ⟨ht, lt_of_not_ge fun hle => hn (mem_filter.mpr ⟨ht, hle⟩)⟩
    have hcost_eq : ∀ q ∈ ({5, 11, 23, 47, 53, 71, 107, 191, 383} : Finset ℕ),
        (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) = (q + 1).factorization 3 := by
      decide +kernel
    have hsumeq : ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) =
        ∑ q ∈ S, (q + 1).factorization 3 :=
      sum_congr rfl fun i hi => hcost_eq i (hsmall hi)
    have hrc : R.card ≤ ∑ q ∈ R, (q + 1).factorization 3 := by
      simpa using sum_le_sum (s := R) (f := fun _ => 1) (g := fun q => (q + 1).factorization 3)
        (fun q h => Nat.prime_three.factorization_pos_of_dvd (by omega)
          (mem_filter.mp (hrest h).1).2)
    have sumsplit := sum_sdiff (f := fun q => (q + 1).factorization 3) hST
    change (∑ q ∈ R, _) + _ = _ at sumsplit
    have hsumcost : R.card + ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) ≤ 8 := by
      omega
    have hnonneg : ∀ q ∈ T, 0 ≤ w q := fun q hq =>
      (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (sub hq)).1
    have hlhs : ∏ q ∈ R, w q ≤ (201 / 200 : ℚ) ^ R.card := by
      have hle : ∀ q ∈ R, w q ≤ (201 / 200 : ℚ) := fun q hq => by
        have h400 := (hrest hq).2
        have lo : (401 : ℚ) ≤ q := by exact_mod_cast (by omega : 401 ≤ q)
        exact (hb q (sub (hrest hq).1)).2.trans ((div_le_iff₀ (by linarith)).2 (by linarith))
      simpa only [prod_const] using prod_le_prod (fun q hq => hnonneg _ (hrest hq).1) hle
    have hw_cap : ∀ q ∈ S, w q = (if q = 5 then (6 / 5 : ℚ)
        else if q = 11 then 1728 / 1541
        else if q = 23 then 96 / 91
        else if q = 47 then 192 / 187
        else if q = 53 then 2592 / 2525
        else if q = 71 then 48 / 47
        else if q = 107 then 54 / 53
        else if q = 191 then 176 / 175
        else if q = 383 then 192 / 191
        else 1) := by
      intro q hq
      have hmem := hsmall hq
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [w]
    have hrhs : ∏ q ∈ S, w q = ∏ q ∈ S, (if q = 5 then (6 / 5 : ℚ)
        else if q = 11 then 1728 / 1541
        else if q = 23 then 96 / 91
        else if q = 47 then 192 / 187
        else if q = 53 then 2592 / 2525
        else if q = 71 then 48 / 47
        else if q = 107 then 54 / 53
        else if q = 191 then 176 / 175
        else if q = 383 then 192 / 191
        else 1) := prod_congr rfl hw_cap
    have hlarge := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 201 / 200)
      (show R.card ≤ 8 - ∑ q ∈ S, (if q = 53 ∨ q = 107 then 3 else if q = 71 then 2 else 1) by omega)
    rw [← prod_sdiff (f := w) hST, mul_comm, hrhs]
    exact (mul_le_mul_of_nonneg_left (hlhs.trans hlarge)
      (prod_nonneg fun q hq => by
        rw [← hw_cap q hq]
        exact hnonneg _ (hST hq))).trans
      (small_product_fin S (mem_powerset.mpr hsmall) (by omega))
  have eq : (∏ q ∈ T, w q) * (∏ q ∈ M, w q) = ∏ q ∈ L, w q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at hmain
  have mpos : 0 ≤ ∏ q ∈ M, w q := prod_nonneg (fun q h =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1)
  have tpos : 0 ≤ ∏ q ∈ T, w q := prod_nonneg (fun q h =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hb q (sub h)).1)
  have powlb : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1 + 1 / (2 : ℚ) ^ a ≤ 4097 / 4096 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1 + 1 / (2 : ℚ) ^ a) * (8192 / 6561) * ((∏ q ∈ T, w q) * (∏ q ∈ M, w q)) ≤
        (4097 / 4096) * (8192 / 6561) * ((28179280429056 / 18725448594125) *
          ((w 3 * w 7 * w 31 * w 127) * (2048 / 2047))) := by gcongr
    _ < 2 := by norm_num [w]
  exact (not_lt_of_ge hmain) upper

theorem excludes_two_mod_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) : padicValNat 2 n % 4 ≠ 2 := by
  intro hmod
  have hn : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn⟩
  obtain ⟨hP, bal⟩ := kernel_balance_one h h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨force, _, _, _, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := 11) (by decide : Nat.Prime 3)) bal
  have E := E1052Strip.strip_eleven (E1052Strip.forced_fixed force seed) bal
  have hlower := ElevenLeaves.twelve_after_strip (fun q hq => hP q (sdiff_subset hq)) E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let Q := P \ {7, 17, 67, 83, 331, 661}
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17 := fun q h => by
    obtain ⟨mem, rem⟩ := mem_sdiff.mp h
    exact ⟨(hP q mem).1, (hP q mem).2, fun eq => (mem_filter.mp mem).2 (by simp [eq]),
      fun eq => rem (by simp [eq]), fun eq => rem (by simp [eq])⟩
  have powFive := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) hmod
  norm_num [Nat.add_comm 1] at powFive
  exact stripped_obstruction hlower hQ E powFive

-- Section 2. Fermat-level exclusions (levels 7..19, 21..23, 25..32, and high levels).

theorem prime_10487 : Nat.Prime 10487 := by
  refine lucas_primality 10487 (5 : ZMod 10487) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 10487 - 1 = [2^1, 7^2, 107^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 107 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_81281 : Nat.Prime 81281 := by
  refine lucas_primality 81281 (3 : ZMod 81281) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 81281 - 1 = [2^7, 5^1, 127^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 127 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_27647 : Nat.Prime 27647 := by
  refine lucas_primality 27647 (5 : ZMod 27647) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 27647 - 1 = [2^1, 23^1, 601^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 601 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_165883 : Nat.Prime 165883 := by
  refine lucas_primality 165883 (2 : ZMod 165883) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 165883 - 1 = [2^1, 3^1, 27647^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 27647 := (Nat.prime_dvd_prime_iff_eq hq prime_27647).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_30091 : Nat.Prime 30091 := by
  refine lucas_primality 30091 (21 : ZMod 30091) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 30091 - 1 = [2^1, 3^1, 5^1, 17^1, 59^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_662003 : Nat.Prime 662003 := by
  refine lucas_primality 662003 (2 : ZMod 662003) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 662003 - 1 = [2^1, 11^1, 30091^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 30091 := (Nat.prime_dvd_prime_iff_eq hq prime_30091).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_3972019 : Nat.Prime 3972019 := by
  refine lucas_primality 3972019 (2 : ZMod 3972019) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 3972019 - 1 = [2^1, 3^1, 662003^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 662003 := (Nat.prime_dvd_prime_iff_eq hq prime_662003).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_16149761 : Nat.Prime 16149761 := by
  refine lucas_primality 16149761 (6 : ZMod 16149761) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 16149761 - 1 = [2^8, 5^1, 11^1, 31^1, 37^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_26114321 : Nat.Prime 26114321 := by
  refine lucas_primality 26114321 (3 : ZMod 26114321) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 26114321 - 1 = [2^4, 5^1, 197^1, 1657^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 197 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1657 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_291271 : Nat.Prime 291271 := by
  refine lucas_primality 291271 (15 : ZMod 291271) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 291271 - 1 = [2^1, 3^1, 5^1, 7^1, 19^1, 73^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 73 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_3495253 : Nat.Prime 3495253 := by
  refine lucas_primality 3495253 (2 : ZMod 3495253) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 3495253 - 1 = [2^2, 3^1, 291271^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 291271 := (Nat.prime_dvd_prime_iff_eq hq prime_291271).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_13981013 : Nat.Prime 13981013 := by
  refine lucas_primality 13981013 (2 : ZMod 13981013) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 13981013 - 1 = [2^2, 3495253^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3495253 := (Nat.prime_dvd_prime_iff_eq hq prime_3495253).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_27962027 : Nat.Prime 27962027 := by
  refine lucas_primality 27962027 (2 : ZMod 27962027) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 27962027 - 1 = [2^1, 13981013^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 13981013 := (Nat.prime_dvd_prime_iff_eq hq prime_13981013).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_167772161 : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 (3 : ZMod 167772161) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 167772161 - 1 = [2^25, 5^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_1685033089 : Nat.Prime 1685033089 := by
  refine lucas_primality 1685033089 (14 : ZMod 1685033089) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1685033089 - 1 = [2^7, 3^1, 19^1, 41^1, 43^1, 131^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 131 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_22807 : Nat.Prime 22807 := by
  refine lucas_primality 22807 (3 : ZMod 22807) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 22807 - 1 = [2^1, 3^2, 7^1, 181^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 181 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_4789471 : Nat.Prime 4789471 := by
  refine lucas_primality 4789471 (6 : ZMod 4789471) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 4789471 - 1 = [2^1, 3^1, 5^1, 7^1, 22807^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 22807 := (Nat.prime_dvd_prime_iff_eq hq prime_22807).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_2404314443 : Nat.Prime 2404314443 := by
  refine lucas_primality 2404314443 (2 : ZMod 2404314443) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 2404314443 - 1 = [2^1, 251^1, 4789471^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 251 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 4789471 := (Nat.prime_dvd_prime_iff_eq hq prime_4789471).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_14425886659 : Nat.Prime 14425886659 := by
  refine lucas_primality 14425886659 (2 : ZMod 14425886659) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 14425886659 - 1 = [2^1, 3^1, 2404314443^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 2404314443 := (Nat.prime_dvd_prime_iff_eq hq prime_2404314443).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_28851773317 : Nat.Prime 28851773317 := by
  refine lucas_primality 28851773317 (5 : ZMod 28851773317) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 28851773317 - 1 = [2^2, 3^1, 2404314443^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 2404314443 := (Nat.prime_dvd_prime_iff_eq hq prime_2404314443).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_4485296422913 : Nat.Prime 4485296422913 := by
  refine lucas_primality 4485296422913 (3 : ZMod 4485296422913) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 4485296422913 - 1 = [2^23, 503^1, 1063^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 503 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1063 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_12704513261569 : Nat.Prime 12704513261569 := by
  refine lucas_primality 12704513261569 (11 : ZMod 12704513261569) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 12704513261569 - 1 = [2^33, 3^1, 17^1, 29^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_27536591 : Nat.Prime 27536591 := by
  refine lucas_primality 27536591 (11 : ZMod 27536591) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 27536591 - 1 = [2^1, 5^1, 431^1, 6389^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 431 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 6389 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_12810187352747 : Nat.Prime 12810187352747 := by
  refine lucas_primality 12810187352747 (2 : ZMod 12810187352747) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 12810187352747 - 1 = [2^1, 7^2, 47^1, 101^1, 27536591^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 101 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 27536591 := (Nat.prime_dvd_prime_iff_eq hq prime_27536591).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_25409026523137 : Nat.Prime 25409026523137 := by
  refine lucas_primality 25409026523137 (5 : ZMod 25409026523137) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 25409026523137 - 1 = [2^34, 3^1, 17^1, 29^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_48413 : Nat.Prime 48413 := by
  refine lucas_primality 48413 (2 : ZMod 48413) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 48413 - 1 = [2^2, 7^2, 13^1, 19^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_25991531462657 : Nat.Prime 25991531462657 := by
  refine lucas_primality 25991531462657 (3 : ZMod 25991531462657) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 25991531462657 - 1 = [2^29, 48413^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 48413 := (Nat.prime_dvd_prime_iff_eq hq prime_48413).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_76861124116481 : Nat.Prime 76861124116481 := by
  refine lucas_primality 76861124116481 (7 : ZMod 76861124116481) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 76861124116481 - 1 = [2^29, 5^1, 11^1, 19^1, 137^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 137 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_30941 : Nat.Prime 30941 := by
  refine lucas_primality 30941 (2 : ZMod 30941) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 30941 - 1 = [2^2, 5^1, 7^1, 13^1, 17^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_38222840587 : Nat.Prime 38222840587 := by
  refine lucas_primality 38222840587 (3 : ZMod 38222840587) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 38222840587 - 1 = [2^1, 3^1, 7^1, 67^1, 439^1, 30941^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 67 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 439 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 30941 := (Nat.prime_dvd_prime_iff_eq hq prime_30941).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_133627050692153 : Nat.Prime 133627050692153 := by
  refine lucas_primality 133627050692153 (3 : ZMod 133627050692153) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 133627050692153 - 1 = [2^3, 19^1, 23^1, 38222840587^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 38222840587 := (Nat.prime_dvd_prime_iff_eq hq prime_38222840587).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_151413703311361 : Nat.Prime 151413703311361 := by
  refine lucas_primality 151413703311361 (33 : ZMod 151413703311361) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 151413703311361 - 1 = [2^30, 3^1, 5^1, 7^1, 17^1, 79^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 79 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_640126220763137 : Nat.Prime 640126220763137 := by
  refine lucas_primality 640126220763137 (3 : ZMod 640126220763137) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 640126220763137 - 1 = [2^32, 103^1, 1447^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 103 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1447 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_2405286912458753 : Nat.Prime 2405286912458753 := by
  refine lucas_primality 2405286912458753 (3 : ZMod 2405286912458753) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 2405286912458753 - 1 = [2^31, 7^1, 53^1, 3019^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 53 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3019 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_274069 : Nat.Prime 274069 := by
  refine lucas_primality 274069 (2 : ZMod 274069) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 274069 - 1 = [2^2, 3^2, 23^1, 331^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 331 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_9318347 : Nat.Prime 9318347 := by
  refine lucas_primality 9318347 (2 : ZMod 9318347) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 9318347 - 1 = [2^1, 17^1, 274069^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 274069 := (Nat.prime_dvd_prime_iff_eq hq prime_274069).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_1766730974551267606529 : Nat.Prime 1766730974551267606529 := by
  refine lucas_primality 1766730974551267606529 (11 : ZMod 1766730974551267606529) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1766730974551267606529 - 1 = [2^36, 31^1, 89^1, 9318347^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 89 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 9318347 := (Nat.prime_dvd_prime_iff_eq hq prime_9318347).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_22433 : Nat.Prime 22433 := by
  refine lucas_primality 22433 (3 : ZMod 22433) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 22433 - 1 = [2^5, 701^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 701 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_314063 : Nat.Prime 314063 := by
  refine lucas_primality 314063 (5 : ZMod 314063) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 314063 - 1 = [2^1, 7^1, 22433^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 22433 := (Nat.prime_dvd_prime_iff_eq hq prime_22433).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_628127 : Nat.Prime 628127 := by
  refine lucas_primality 628127 (5 : ZMod 628127) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 628127 - 1 = [2^1, 314063^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 314063 := (Nat.prime_dvd_prime_iff_eq hq prime_314063).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_5736551 : Nat.Prime 5736551 := by
  refine lucas_primality 5736551 (7 : ZMod 5736551) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 5736551 - 1 = [2^1, 5^2, 31^1, 3701^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3701 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_1009632977 : Nat.Prime 1009632977 := by
  refine lucas_primality 1009632977 (3 : ZMod 1009632977) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1009632977 - 1 = [2^4, 11^1, 5736551^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5736551 := (Nat.prime_dvd_prime_iff_eq hq prime_5736551).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_3352259691276003929527 : Nat.Prime 3352259691276003929527 := by
  refine lucas_primality 3352259691276003929527 (3 : ZMod 3352259691276003929527) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 3352259691276003929527 - 1 = [2^1, 3^1, 7^1, 127^1, 991^1, 628127^1, 1009632977^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 127 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 991 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 628127 := (Nat.prime_dvd_prime_iff_eq hq prime_628127).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1009632977 := (Nat.prime_dvd_prime_iff_eq hq prime_1009632977).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_536699 : Nat.Prime 536699 := by
  refine lucas_primality 536699 (2 : ZMod 536699) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 536699 - 1 = [2^1, 149^1, 1801^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1801 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_140091319777 : Nat.Prime 140091319777 := by
  refine lucas_primality 140091319777 (10 : ZMod 140091319777) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 140091319777 - 1 = [2^5, 3^1, 2719^1, 536699^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 2719 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 536699 := (Nat.prime_dvd_prime_iff_eq hq prime_536699).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  refine lucas_primality 46931635677864055013377 (5 : ZMod 46931635677864055013377) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 46931635677864055013377 - 1 = [2^33, 3^1, 13^1, 140091319777^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 140091319777 := (Nat.prime_dvd_prime_iff_eq hq prime_140091319777).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_2252461 : Nat.Prime 2252461 := by
  refine lucas_primality 2252461 (2 : ZMod 2252461) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 2252461 - 1 = [2^2, 3^1, 5^1, 7^1, 31^1, 173^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 173 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_15377 : Nat.Prime 15377 := by
  refine lucas_primality 15377 (3 : ZMod 15377) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 15377 - 1 = [2^4, 31^2].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_57223 : Nat.Prime 57223 := by
  refine lucas_primality 57223 (3 : ZMod 57223) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 57223 - 1 = [2^1, 3^2, 11^1, 17^2].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_52795084261 : Nat.Prime 52795084261 := by
  refine lucas_primality 52795084261 (11 : ZMod 52795084261) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 52795084261 - 1 = [2^2, 3^1, 5^1, 15377^1, 57223^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 15377 := (Nat.prime_dvd_prime_iff_eq hq prime_15377).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 57223 := (Nat.prime_dvd_prime_iff_eq hq prime_57223).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_295319 : Nat.Prime 295319 := by
  refine lucas_primality 295319 (13 : ZMod 295319) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 295319 - 1 = [2^1, 149^1, 991^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 991 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_1045429261 : Nat.Prime 1045429261 := by
  refine lucas_primality 1045429261 (6 : ZMod 1045429261) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1045429261 - 1 = [2^2, 3^1, 5^1, 59^1, 295319^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 295319 := (Nat.prime_dvd_prime_iff_eq hq prime_295319).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 := by
  refine lucas_primality 64658705994591851009055774868504577 (3 : ZMod 64658705994591851009055774868504577) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 64658705994591851009055774868504577 - 1 = [2^24, 31^1, 2252461^1, 52795084261^1, 1045429261^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 2252461 := (Nat.prime_dvd_prime_iff_eq hq prime_2252461).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 52795084261 := (Nat.prime_dvd_prime_iff_eq hq prime_52795084261).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1045429261 := (Nat.prime_dvd_prime_iff_eq hq prime_1045429261).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem exclude_21 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 4485296422913 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g4485296422913 : 4485296422913 ∈ P := S2 4485296422913 prime_4485296422913 (by norm_num) (hnz (by norm_num)) seed
  have g10487 : 10487 ∈ P := S1 10487 prime_10487 (by norm_num) (hnz (by norm_num)) 4485296422913 g4485296422913 (by norm_num)
  have g81281 : 81281 ∈ P := S1 81281 prime_81281 (by norm_num) (hnz (by norm_num)) 4485296422913 g4485296422913 (by norm_num)
  exact (by norm_num : 10487 ≠ 81281) (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 10487 g10487 81281 g81281 (by norm_num) (by norm_num))

theorem exclude_22 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 64658705994591851009055774868504577 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g64658705994591851009055774868504577 : 64658705994591851009055774868504577 ∈ P := S2 64658705994591851009055774868504577 prime_64658705994591851009055774868504577 (by norm_num) (hnz (by norm_num)) seed
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 64658705994591851009055774868504577 g64658705994591851009055774868504577 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (by norm_num)
  have g16149761 : 16149761 ∈ P := S1 16149761 prime_16149761 (by norm_num) (hnz (by norm_num)) 64658705994591851009055774868504577 g64658705994591851009055774868504577 (by norm_num)
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16149761 g16149761 (by norm_num)
  exact (by norm_num : 19 ≠ 89) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (by norm_num) (by norm_num))

theorem exclude_23 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 167772161 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g167772161 : 167772161 ∈ P := S2 167772161 prime_167772161 (by norm_num) (hnz (by norm_num)) seed
  have g27962027 : 27962027 ∈ P := S1 27962027 prime_27962027 (by norm_num) (hnz (by norm_num)) 167772161 g167772161 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 27962027 g27962027 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  have g7541 : 7541 ∈ P := S1 7541 (by norm_num) (by norm_num) (hnz (by norm_num)) 27962027 g27962027 (by norm_num)
  have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 7541 g7541 (by norm_num)
  exact (by norm_num : 13 ≠ 419) (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 419 g419 (by norm_num) (by norm_num))

theorem exclude_25 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 25991531462657 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g25991531462657 : 25991531462657 ∈ P := S2 25991531462657 prime_25991531462657 (by norm_num) (hnz (by norm_num)) seed
  have g26114321 : 26114321 ∈ P := S1 26114321 prime_26114321 (by norm_num) (hnz (by norm_num)) 25991531462657 g25991531462657 (by norm_num)
  have g165883 : 165883 ∈ P := S1 165883 prime_165883 (by norm_num) (hnz (by norm_num)) 25991531462657 g25991531462657 (by norm_num)
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 165883 g165883 (by norm_num)
  exact (by norm_num : 26114321 ≠ 113) (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 26114321 g26114321 113 g113 (by norm_num) (by norm_num))

theorem exclude_26 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 76861124116481 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g76861124116481 : 76861124116481 ∈ P := S2 76861124116481 prime_76861124116481 (by norm_num) (hnz (by norm_num)) seed
  have g12810187352747 : 12810187352747 ∈ P := S1 12810187352747 prime_12810187352747 (by norm_num) (hnz (by norm_num)) 76861124116481 g76861124116481 (by norm_num)
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 12810187352747 g12810187352747 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
  have g28851773317 : 28851773317 ∈ P := S1 28851773317 prime_28851773317 (by norm_num) (hnz (by norm_num)) 12810187352747 g12810187352747 (by norm_num)
  have g14425886659 : 14425886659 ∈ P := S1 14425886659 prime_14425886659 (by norm_num) (hnz (by norm_num)) 28851773317 g28851773317 (by norm_num)
  exact (by norm_num : 19 ≠ 14425886659) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 14425886659 g14425886659 (by norm_num) (by norm_num))

theorem exclude_27 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 151413703311361 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g151413703311361 : 151413703311361 ∈ P := S2 151413703311361 prime_151413703311361 (by norm_num) (hnz (by norm_num)) seed
  have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 151413703311361 g151413703311361 (by norm_num)
  have g1685033089 : 1685033089 ∈ P := S1 1685033089 prime_1685033089 (by norm_num) (hnz (by norm_num)) 151413703311361 g151413703311361 (by norm_num)
  exact (by norm_num : 179 ≠ 1685033089) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 1685033089 g1685033089 (by norm_num) (by norm_num))

theorem exclude_28 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 1766730974551267606529 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g1766730974551267606529 : 1766730974551267606529 ∈ P := S2 1766730974551267606529 prime_1766730974551267606529 (by norm_num) (hnz (by norm_num)) seed
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 1766730974551267606529 g1766730974551267606529 (by norm_num)
  exact (by norm_num : 1766730974551267606529 ≠ 139) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1766730974551267606529 g1766730974551267606529 139 g139 (by norm_num) (by norm_num))

theorem exclude_29 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 2405286912458753 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g2405286912458753 : 2405286912458753 ∈ P := S2 2405286912458753 prime_2405286912458753 (by norm_num) (hnz (by norm_num)) seed
  have g133627050692153 : 133627050692153 ∈ P := S1 133627050692153 prime_133627050692153 (by norm_num) (hnz (by norm_num)) 2405286912458753 g2405286912458753 (by norm_num)
  have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 133627050692153 g133627050692153 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

theorem exclude_30 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 640126220763137 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g640126220763137 : 640126220763137 ∈ P := S2 640126220763137 prime_640126220763137 (by norm_num) (hnz (by norm_num)) seed
  have g3972019 : 3972019 ∈ P := S1 3972019 prime_3972019 (by norm_num) (hnz (by norm_num)) 640126220763137 g640126220763137 (by norm_num)
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 640126220763137 g640126220763137 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
  exact (by norm_num : 3972019 ≠ 19) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3972019 g3972019 19 g19 (by norm_num) (by norm_num))

theorem exclude_31 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 46931635677864055013377 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g46931635677864055013377 : 46931635677864055013377 ∈ P := S2 46931635677864055013377 prime_46931635677864055013377 (by norm_num) (hnz (by norm_num)) seed
  have g3352259691276003929527 : 3352259691276003929527 ∈ P := S1 3352259691276003929527 prime_3352259691276003929527 (by norm_num) (hnz (by norm_num)) 46931635677864055013377 g46931635677864055013377 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3352259691276003929527 g3352259691276003929527 (by norm_num)
  exact (by norm_num : 46931635677864055013377 ≠ 41) (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 46931635677864055013377 g46931635677864055013377 41 g41 (by norm_num) (by norm_num))

theorem exclude_32 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 25409026523137 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g25409026523137 : 25409026523137 ∈ P := S2 25409026523137 prime_25409026523137 (by norm_num) (hnz (by norm_num)) seed
  have g12704513261569 : 12704513261569 ∈ P := S1 12704513261569 prime_12704513261569 (by norm_num) (hnz (by norm_num)) 25409026523137 g25409026523137 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 12704513261569 g12704513261569 (by norm_num)
  have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 12704513261569 g12704513261569 (by norm_num)
  exact (by norm_num : 13 ≠ 167) (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 167 g167 (by norm_num) (by norm_num))

theorem odd_multiple {d m : ℕ} (h : m % (2*d) = d) :
    2^d+1 ∣ 2^m+1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = d*(2*t+1) := ⟨m/(2*d), by
    have hdiv := Nat.div_add_mod m (2*d)
    rw [h] at hdiv
    nlinarith [hdiv]⟩
  simpa [← pow_mul] using (show Odd (2*t+1) from ⟨t,rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1

theorem iter_sq_mod (p k : ℕ) :
    (fun r => r ^ 2 % p)^[k] (2 % p) = 2 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

theorem dvd_of_iter (p n : ℕ)
    (h : (fun r => r ^ 2 % p)^[n] (2 % p) + 1 = p) :
    p ∣ 2 ^ (2 ^ n) + 1 := by
  rw [iter_sq_mod] at h
  have split := Nat.div_add_mod (2 ^ (2 ^ n)) p
  refine ⟨2 ^ (2 ^ n) / p + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

theorem excluded_levels {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p) :
    ∀ level ∈ ({21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), m % (2 * 2^level) ≠ 2^level := by
  intro level mem h
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply exclude_21 hP E
    have divisor : 4485296422913 ∣ 2 ^ (2^21) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_22 hP E
    have divisor : 64658705994591851009055774868504577 ∣ 2 ^ (2^22) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_23 hP E
    have divisor : 167772161 ∣ 2 ^ (2^23) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_25 hP E
    have divisor : 25991531462657 ∣ 2 ^ (2^25) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_26 hP E
    have divisor : 76861124116481 ∣ 2 ^ (2^26) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_27 hP E
    have divisor : 151413703311361 ∣ 2 ^ (2^27) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_28 hP E
    have divisor : 1766730974551267606529 ∣ 2 ^ (2^28) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_29 hP E
    have divisor : 2405286912458753 ∣ 2 ^ (2^29) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_30 hP E
    have divisor : 640126220763137 ∣ 2 ^ (2^30) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_31 hP E
    have divisor : 46931635677864055013377 ∣ 2 ^ (2^31) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_32 hP E
    have divisor : 25409026523137 ∣ 2 ^ (2^32) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]
    reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]
    reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]
    reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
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
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_611065913 : Nat.Prime 611065913 := by
  refine lucas_primality 611065913 (3 : ZMod 611065913) ?_ (fun q hq hd => ?_)
  · rw [show 611065913 - 1 = 611065912 from by norm_num]
    reduce_mod_char
  · have e : 611065913 - 1 = [2 ^ 3, 1013 ^ 1, 75403 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 2 = 305532956 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 305532956 = ((611065912 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 1013 = 603224 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 603224 = ((340408484 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 75403 = 8104 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 8104 = ((306963438 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  refine lucas_primality 206487726925483 (2 : ZMod 206487726925483) ?_ (fun q hq hd => ?_)
  · rw [show 206487726925483 - 1 = 206487726925482 from by norm_num]
    reduce_mod_char
  · have e : 206487726925483 - 1 = [2 ^ 1, 3 ^ 2, 18773 ^ 1, 611065913 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 2 = 103243863462741 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 103243863462741 = ((206487726925482 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 3 = 68829242308494 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 68829242308494 = ((2152959480421 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 18773 = 10999186434 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 10999186434 = ((204828111120102 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_611065913).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 611065913 = 337914 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 337914 = ((51630314293860 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_45592577 : Nat.Prime 45592577 := by
  refine lucas_primality 45592577 (3 : ZMod 45592577) ?_ (fun q hq hd => ?_)
  · rw [show 45592577 - 1 = 45592576 from by norm_num]
    reduce_mod_char
  · have e : 45592577 - 1 = [2 ^ 12, 11131 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45592577 - 1) / 2 = 22796288 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 22796288 = ((45592576 : ℕ) : ZMod 45592577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45592577 - 1) / 11131 = 4096 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 4096 = ((6181419 : ℕ) : ZMod 45592577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1069660739759 : Nat.Prime 1069660739759 := by
  refine lucas_primality 1069660739759 (17 : ZMod 1069660739759) ?_ (fun q hq hd => ?_)
  · rw [show 1069660739759 - 1 = 1069660739758 from by norm_num]
    reduce_mod_char
  · have e : 1069660739759 - 1 = [2 ^ 1, 13 ^ 1, 73 ^ 1, 563 ^ 1, 1001017 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 2 = 534830369879 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 534830369879 = ((1069660739758 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 13 = 82281595366 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 82281595366 = ((1144950070 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 73 = 14652886846 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 14652886846 = ((1061627935906 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 563 = 1899930266 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 1899930266 = ((368040485674 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069660739759 - 1) / 1001017 = 1068574 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 1068574 = ((50491089679 : ℕ) : ZMod 1069660739759) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  refine lucas_primality 2663848877152141313 (3 : ZMod 2663848877152141313) ?_ (fun q hq hd => ?_)
  · rw [show 2663848877152141313 - 1 = 2663848877152141312 from by norm_num]
    reduce_mod_char
  · have e : 2663848877152141313 - 1 = [2 ^ 17, 19 ^ 1, 1069660739759 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 2 = 1331924438576070656 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 1331924438576070656 = ((2663848877152141312 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 19 = 140202572481691648 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 140202572481691648 = ((1712054958658763820 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1069660739759).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2663848877152141313 - 1) / 1069660739759 = 2490368 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 2490368 = ((2177351900160986599 : ℕ) : ZMod 2663848877152141313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  refine lucas_primality 643620696810643 (2 : ZMod 643620696810643) ?_ (fun q hq hd => ?_)
  · rw [show 643620696810643 - 1 = 643620696810642 from by norm_num]
    reduce_mod_char
  · have e : 643620696810643 - 1 = [2 ^ 1, 3 ^ 2, 127 ^ 1, 50153 ^ 1, 5613799 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 2 = 321810348405321 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 321810348405321 = ((643620696810642 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 3 = 214540232270214 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 214540232270214 = ((11262356464105 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 127 = 5067879502446 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 5067879502446 = ((371599021910739 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 50153 = 12833144514 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 12833144514 = ((250277297141578 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (643620696810643 - 1) / 5613799 = 114649758 from by norm_num]
      have h2 : (2 : ZMod 643620696810643) ^ 114649758 = ((497809978569278 : ℕ) : ZMod 643620696810643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  refine lucas_primality 8717008205877092841673 (10 : ZMod 8717008205877092841673) ?_ (fun q hq hd => ?_)
  · rw [show 8717008205877092841673 - 1 = 8717008205877092841672 from by norm_num]
    reduce_mod_char
  · have e : 8717008205877092841673 - 1 = [2 ^ 3, 3 ^ 2, 188107 ^ 1, 643620696810643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 2 = 4358504102938546420836 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 4358504102938546420836 = ((8717008205877092841672 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 3 = 2905669401959030947224 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 2905669401959030947224 = ((7343390186032111538464 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 188107 = 46340690170366296 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 46340690170366296 = ((2202464808706072287353 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_643620696810643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8717008205877092841673 - 1) / 643620696810643 = 13543704 from by norm_num]
      have h2 : (10 : ZMod 8717008205877092841673) ^ 13543704 = ((7313602266967842624858 : ℕ) : ZMod 8717008205877092841673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2937316727 : Nat.Prime 2937316727 := by
  refine lucas_primality 2937316727 (5 : ZMod 2937316727) ?_ (fun q hq hd => ?_)
  · rw [show 2937316727 - 1 = 2937316726 from by norm_num]
    reduce_mod_char
  · have e : 2937316727 - 1 = [2 ^ 1, 2833 ^ 1, 518411 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 2 = 1468658363 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 1468658363 = ((2937316726 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 2833 = 1036822 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 1036822 = ((559649464 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2937316727 - 1) / 518411 = 5666 from by norm_num]
      have h2 : (5 : ZMod 2937316727) ^ 5666 = ((1096917264 : ℕ) : ZMod 2937316727) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  refine lucas_primality 761145015334071629 (2 : ZMod 761145015334071629) ?_ (fun q hq hd => ?_)
  · rw [show 761145015334071629 - 1 = 761145015334071628 from by norm_num]
    reduce_mod_char
  · have e : 761145015334071629 - 1 = [2 ^ 2, 13 ^ 1, 1439 ^ 1, 3463 ^ 1, 2937316727 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 2 = 380572507667035814 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 380572507667035814 = ((761145015334071628 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 13 = 58549616564159356 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 58549616564159356 = ((338322455532595746 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 1439 = 528940246931252 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 528940246931252 = ((329189789386551514 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 3463 = 219793536047956 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 219793536047956 = ((294223303145502828 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2937316727).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (761145015334071629 - 1) / 2937316727 = 259129364 from by norm_num]
      have h2 : (2 : ZMod 761145015334071629) ^ 259129364 = ((48063209786497848 : ℕ) : ZMod 761145015334071629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  refine lucas_primality 116928085873074369829035993834596371340386703423373313 (5 : ZMod 116928085873074369829035993834596371340386703423373313) ?_ (fun q hq hd => ?_)
  · rw [show 116928085873074369829035993834596371340386703423373313 - 1 = 116928085873074369829035993834596371340386703423373312 from by norm_num]
    reduce_mod_char
  · have e : 116928085873074369829035993834596371340386703423373313 - 1 = [2 ^ 16, 3 ^ 3, 9959563 ^ 1, 761145015334071629 ^ 1, 8717008205877092841673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 2 = 58464042936537184914517996917298185670193351711686656 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 58464042936537184914517996917298185670193351711686656 = ((116928085873074369829035993834596371340386703423373312 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 3 = 38976028624358123276345331278198790446795567807791104 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 38976028624358123276345331278198790446795567807791104 = ((49067573676489472842253551286141007228252506114172807 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 9959563 = 11740282768739388447970658334567126222343962624 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 11740282768739388447970658334567126222343962624 = ((42667818912291893027423909550891575419819132189033998 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_761145015334071629).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 761145015334071629 = 153621298855585163717133222561251328 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 153621298855585163717133222561251328 = ((113675781698961535315298001192578299458232658608361774 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_8717008205877092841673).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116928085873074369829035993834596371340386703423373313 - 1) / 8717008205877092841673 = 13413786371594821026416520658944 from by norm_num]
      have h2 : (5 : ZMod 116928085873074369829035993834596371340386703423373313) ^ 13413786371594821026416520658944 = ((88896328563985109771361010271091762988159944350705466 : ℕ) : ZMod 116928085873074369829035993834596371340386703423373313) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_5209282751 : Nat.Prime 5209282751 := by
  refine lucas_primality 5209282751 (7 : ZMod 5209282751) ?_ (fun q hq hd => ?_)
  · rw [show 5209282751 - 1 = 5209282750 from by norm_num]
    reduce_mod_char
  · have e : 5209282751 - 1 = [2 ^ 1, 5 ^ 3, 7 ^ 1, 2976733 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5209282751 - 1) / 2 = 2604641375 from by norm_num]
      have h2 : (7 : ZMod 5209282751) ^ 2604641375 = ((5209282750 : ℕ) : ZMod 5209282751) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5209282751 - 1) / 5 = 1041856550 from by norm_num]
      have h2 : (7 : ZMod 5209282751) ^ 1041856550 = ((2916606904 : ℕ) : ZMod 5209282751) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5209282751 - 1) / 7 = 744183250 from by norm_num]
      have h2 : (7 : ZMod 5209282751) ^ 744183250 = ((4224756034 : ℕ) : ZMod 5209282751) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5209282751 - 1) / 2976733 = 1750 from by norm_num]
      have h2 : (7 : ZMod 5209282751) ^ 1750 = ((2197998515 : ℕ) : ZMod 5209282751) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_78068824171447136188657471 : Nat.Prime 78068824171447136188657471 := by
  refine lucas_primality 78068824171447136188657471 (3 : ZMod 78068824171447136188657471) ?_ (fun q hq hd => ?_)
  · rw [show 78068824171447136188657471 - 1 = 78068824171447136188657470 from by norm_num]
    reduce_mod_char
  · have e : 78068824171447136188657471 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 13 ^ 1, 109 ^ 1, 25741 ^ 1, 13695667 ^ 1, 5209282751 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78068824171447136188657471 - 1) / 2 = 39034412085723568094328735 from by norm_num]
      have h2 : (3 : ZMod 78068824171447136188657471) ^ 39034412085723568094328735 = ((78068824171447136188657470 : ℕ) : ZMod 78068824171447136188657471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78068824171447136188657471 - 1) / 3 = 26022941390482378729552490 from by norm_num]
      have h2 : (3 : ZMod 78068824171447136188657471) ^ 26022941390482378729552490 = ((12575755819311775742793908 : ℕ) : ZMod 78068824171447136188657471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78068824171447136188657471 - 1) / 5 = 15613764834289427237731494 from by norm_num]
      have h2 : (3 : ZMod 78068824171447136188657471) ^ 15613764834289427237731494 = ((6671610913403589376691810 : ℕ) : ZMod 78068824171447136188657471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78068824171447136188657471 - 1) / 13 = 6005294167034395091435190 from by norm_num]
      have h2 : (3 : ZMod 78068824171447136188657471) ^ 6005294167034395091435190 = ((20967338033158950684450606 : ℕ) : ZMod 78068824171447136188657471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78068824171447136188657471 - 1) / 109 = 716227744692175561363830 from by norm_num]
      have h2 : (3 : ZMod 78068824171447136188657471) ^ 716227744692175561363830 = ((69982863744249685193923038 : ℕ) : ZMod 78068824171447136188657471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78068824171447136188657471 - 1) / 25741 = 3032859025346611871670 from by norm_num]
      have h2 : (3 : ZMod 78068824171447136188657471) ^ 3032859025346611871670 = ((66419757672515866513209297 : ℕ) : ZMod 78068824171447136188657471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78068824171447136188657471 - 1) / 13695667 = 5700257181446302410 from by norm_num]
      have h2 : (3 : ZMod 78068824171447136188657471) ^ 5700257181446302410 = ((3461793783568778776369833 : ℕ) : ZMod 78068824171447136188657471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_5209282751).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78068824171447136188657471 - 1) / 5209282751 = 14986482382139970 from by norm_num]
      have h2 : (3 : ZMod 78068824171447136188657471) ^ 14986482382139970 = ((16902179292308980897130870 : ℕ) : ZMod 78068824171447136188657471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1214251009 : Nat.Prime 1214251009 := by
  refine lucas_primality 1214251009 (7 : ZMod 1214251009) ?_ (fun q hq hd => ?_)
  · rw [show 1214251009 - 1 = 1214251008 from by norm_num]
    reduce_mod_char
  · have e : 1214251009 - 1 = [2 ^ 21, 3 ^ 1, 193 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 2 = 607125504 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 607125504 = ((1214251008 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 3 = 404750336 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 404750336 = ((1178454085 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1214251009 - 1) / 193 = 6291456 from by norm_num]
      have h2 : (7 : ZMod 1214251009) ^ 6291456 = ((566651089 : ℕ) : ZMod 1214251009) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_825753601 : Nat.Prime 825753601 := by
  refine lucas_primality 825753601 (23 : ZMod 825753601) ?_ (fun q hq hd => ?_)
  · rw [show 825753601 - 1 = 825753600 from by norm_num]
    reduce_mod_char
  · have e : 825753601 - 1 = [2 ^ 19, 3 ^ 2, 5 ^ 2, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 2 = 412876800 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 412876800 = ((825753600 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 3 = 275251200 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 275251200 = ((769286199 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 5 = 165150720 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 165150720 = ((50952529 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (825753601 - 1) / 7 = 117964800 from by norm_num]
      have h2 : (23 : ZMod 825753601) ^ 117964800 = ((709772069 : ℕ) : ZMod 825753601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_31065037602817 : Nat.Prime 31065037602817 := by
  refine lucas_primality 31065037602817 (5 : ZMod 31065037602817) ?_ (fun q hq hd => ?_)
  · rw [show 31065037602817 - 1 = 31065037602816 from by norm_num]
    reduce_mod_char
  · have e : 31065037602817 - 1 = [2 ^ 19, 3 ^ 1, 7 ^ 1, 2821517 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 2 = 15532518801408 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 15532518801408 = ((31065037602816 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 3 = 10355012534272 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 10355012534272 = ((8563864821674 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 7 = 4437862514688 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 4437862514688 = ((8857347445025 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31065037602817 - 1) / 2821517 = 11010048 from by norm_num]
      have h2 : (5 : ZMod 31065037602817) ^ 11010048 = ((23804604093954 : ℕ) : ZMod 31065037602817) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_70525124609 : Nat.Prime 70525124609 := by
  refine lucas_primality 70525124609 (3 : ZMod 70525124609) ?_ (fun q hq hd => ?_)
  · rw [show 70525124609 - 1 = 70525124608 from by norm_num]
    reduce_mod_char
  · have e : 70525124609 - 1 = [2 ^ 21, 33629 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70525124609 - 1) / 2 = 35262562304 from by norm_num]
      have h2 : (3 : ZMod 70525124609) ^ 35262562304 = ((70525124608 : ℕ) : ZMod 70525124609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70525124609 - 1) / 33629 = 2097152 from by norm_num]
      have h2 : (3 : ZMod 70525124609) ^ 2097152 = ((41758406289 : ℕ) : ZMod 70525124609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem k_d128 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 128 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5704689200685129054721 : 5704689200685129054721 ∈ P := S2 5704689200685129054721 prime_5704689200685129054721 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 5704689200685129054721 ∣ 2 ^ 128 + 1).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5704689200685129054721 g5704689200685129054721 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d256 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 256 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1238926361552897 : 1238926361552897 ∈ P := S2 1238926361552897 prime_1238926361552897 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1238926361552897 ∣ 2 ^ 256 + 1).trans hd)
  have g206487726925483 : 206487726925483 ∈ P := S1 206487726925483 prime_206487726925483 (by norm_num) (hnz (by norm_num)) 1238926361552897 g1238926361552897 (by norm_num)
  have g11621 : 11621 ∈ P := S1 11621 (by norm_num) (by norm_num) (hnz (by norm_num)) 206487726925483 g206487726925483 (by norm_num)
  have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 11621 g11621 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)

theorem k_d512 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 9) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2424833 : 2424833 ∈ P := S2 2424833 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 2424833 9 (by decide +kernel)).trans hd)
  have g1259 : 1259 ∈ P := S1 1259 (by norm_num) (by norm_num) (hnz (by norm_num)) 2424833 g2424833 (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1259 g1259 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1024 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 10) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g45592577 : 45592577 ∈ P := S2 45592577 prime_45592577 (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 45592577 10 (by decide +kernel)).trans hd)
  have g36709 : 36709 ∈ P := S1 36709 (by norm_num) (by norm_num) (hnz (by norm_num)) 45592577 g45592577 (by norm_num)
  have g3671 : 3671 ∈ P := S1 3671 (by norm_num) (by norm_num) (hnz (by norm_num)) 36709 g36709 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 3671 g3671 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d2048 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 11) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g974849 : 974849 ∈ P := S2 974849 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 974849 11 (by decide +kernel)).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 974849 g974849 (by norm_num)

theorem k_d4096 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 12) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g26017793 : 26017793 ∈ P := S2 26017793 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 26017793 12 (by decide +kernel)).trans hd)
  have g43801 : 43801 ∈ P := S1 43801 (by norm_num) (by norm_num) (hnz (by norm_num)) 26017793 g26017793 (by norm_num)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43801 g43801 (by norm_num)

theorem k_d8192 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 13) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g2663848877152141313 : 2663848877152141313 ∈ P := S2 2663848877152141313 prime_2663848877152141313 (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 2663848877152141313 13 (by decide +kernel)).trans hd)
  have g18257 : 18257 ∈ P := S1 18257 (by norm_num) (by norm_num) (hnz (by norm_num)) 2663848877152141313 g2663848877152141313 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 18257 g18257 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d16384 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 14) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g116928085873074369829035993834596371340386703423373313 : 116928085873074369829035993834596371340386703423373313 ∈ P := S2 116928085873074369829035993834596371340386703423373313 prime_116928085873074369829035993834596371340386703423373313 (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 116928085873074369829035993834596371340386703423373313 14 (by decide +kernel)).trans hd)
  have g78068824171447136188657471 : 78068824171447136188657471 ∈ P := S1 78068824171447136188657471 prime_78068824171447136188657471 (by norm_num) (hnz (by norm_num)) 116928085873074369829035993834596371340386703423373313 g116928085873074369829035993834596371340386703423373313 (by norm_num)
  have g1621 : 1621 ∈ P := S1 1621 (by norm_num) (by norm_num) (hnz (by norm_num)) 78068824171447136188657471 g78068824171447136188657471 (by norm_num)
  have g811 : 811 ∈ P := S1 811 (by norm_num) (by norm_num) (hnz (by norm_num)) 1621 g1621 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 811 g811 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d32768 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 15) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1214251009 : 1214251009 ∈ P := S2 1214251009 prime_1214251009 (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 1214251009 15 (by decide +kernel)).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1214251009 g1214251009 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d65536 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 16) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g825753601 : 825753601 ∈ P := S2 825753601 prime_825753601 (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 825753601 16 (by decide +kernel)).trans hd)
  have g3653777 : 3653777 ∈ P := S1 3653777 (by norm_num) (by norm_num) (hnz (by norm_num)) 825753601 g825753601 (by norm_num)
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 3653777 g3653777 (by norm_num)

theorem k_d131072 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 17) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g31065037602817 : 31065037602817 ∈ P := S2 31065037602817 prime_31065037602817 (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 31065037602817 17 (by decide +kernel)).trans hd)
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 31065037602817 g31065037602817 (by norm_num)

theorem k_d262144 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 18) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g13631489 : 13631489 ∈ P := S2 13631489 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 13631489 18 (by decide +kernel)).trans hd)
  have g16829 : 16829 ∈ P := S1 16829 (by norm_num) (by norm_num) (hnz (by norm_num)) 13631489 g13631489 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13631489 g13631489 16829 g16829 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d524288 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 ^ 19) + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g70525124609 : 70525124609 ∈ P := S2 70525124609 prime_70525124609 (by norm_num) (hnz (by norm_num))
    ((dvd_of_iter 70525124609 19 (by decide +kernel)).trans hd)
  have g3467 : 3467 ∈ P := S1 3467 (by norm_num) (by norm_num) (hnz (by norm_num)) 70525124609 g70525124609 (by norm_num)
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3467 g3467 (by norm_num)



theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  refine lucas_primality 2748779069441 (3 : ZMod 2748779069441) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 2748779069441 - 1 = [2 ^ 39, 5 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  refine lucas_primality 6597069766657 (5 : ZMod 6597069766657) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 6597069766657 - 1 = [2 ^ 41, 3 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 (11 : ZMod 46179488366593) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 46179488366593 - 1 = [2 ^ 41, 3 ^ 1, 7 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_4179340454199820289 : Nat.Prime 4179340454199820289 := by
  refine lucas_primality 4179340454199820289 (3 : ZMod 4179340454199820289) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 4179340454199820289 - 1 = [2 ^ 57, 29 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_219055085875300925441 : Nat.Prime 219055085875300925441 := by
  refine lucas_primality 219055085875300925441 (3 : ZMod 219055085875300925441) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 219055085875300925441 - 1 = [2 ^ 61, 5 ^ 1, 19 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_188894659314785808547841 : Nat.Prime 188894659314785808547841 := by
  refine lucas_primality 188894659314785808547841 (3 : ZMod 188894659314785808547841) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 188894659314785808547841 - 1 = [2 ^ 75, 5 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_256896736668108699625062401 : Nat.Prime 256896736668108699625062401 := by
  refine lucas_primality 256896736668108699625062401 (3 : ZMod 256896736668108699625062401) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 256896736668108699625062401 - 1 = [2 ^ 79, 5 ^ 2, 17 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_5241902353849032101525979137 : Nat.Prime 5241902353849032101525979137 := by
  refine lucas_primality 5241902353849032101525979137 (3 : ZMod 5241902353849032101525979137) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 5241902353849032101525979137 - 1 = [2 ^ 84, 271 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 271 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide


theorem hK_three : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
  prime_dvd_prime_pow (by norm_num)

theorem not_mem_three {c : ℕ} (h : c ≠ 3) : c ∉ ({3} : Finset ℕ) :=
  fun h' => h (Finset.mem_singleton.mp h')

theorem exclude_36 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q)
    (seed : 2748779069441 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 2748779069441 ∈ P := S2 2748779069441 prime_2748779069441 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 1847 ∈ P := S1 1847 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 2748779069441 gp (by norm_num)
  exact (by norm_num : 2748779069441 ≠ 1847) (S3 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 2748779069441 gp 1847 g1 (by norm_num) (by norm_num))

theorem exclude_38 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q)
    (seed : 6597069766657 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 6597069766657 ∈ P := S2 6597069766657 prime_6597069766657 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 10243 ∈ P := S1 10243 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 6597069766657 gp (by norm_num)
  have g2 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 10243 g1 (by norm_num)
  exact (by norm_num : 6597069766657 ≠ 13) (S3 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 6597069766657 gp 13 g2 (by norm_num) (by norm_num))

theorem exclude_39 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q)
    (seed : 46179488366593 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 46179488366593 ∈ P := S2 46179488366593 prime_46179488366593 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 46179488366593 gp (by norm_num)
  exact (by norm_num : 46179488366593 ≠ 263) (S3 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 46179488366593 gp 263 g1 (by norm_num) (by norm_num))

theorem exclude_55 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q)
    (seed : 4179340454199820289 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 4179340454199820289 ∈ P := S2 4179340454199820289 prime_4179340454199820289 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 11299 ∈ P := S1 11299 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 4179340454199820289 gp (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 11299 g1 (by norm_num)

theorem exclude_58 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q)
    (seed : 219055085875300925441 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 219055085875300925441 ∈ P := S2 219055085875300925441 prime_219055085875300925441 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 1667 ∈ P := S1 1667 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 219055085875300925441 gp (by norm_num)
  exact (by norm_num : 219055085875300925441 ≠ 1667) (S3 139 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 219055085875300925441 gp 1667 g1 (by norm_num) (by norm_num))

theorem exclude_73 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q)
    (seed : 188894659314785808547841 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP hK_three E
  have gp : 188894659314785808547841 ∈ P := S2 188894659314785808547841 prime_188894659314785808547841 (by norm_num) (not_mem_three (by norm_num)) seed
  exact S6 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 188894659314785808547841 gp (by norm_num)

theorem exclude_77 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q)
    (seed : 256896736668108699625062401 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP hK_three E
  have gp : 256896736668108699625062401 ∈ P := S2 256896736668108699625062401 prime_256896736668108699625062401 (by norm_num) (not_mem_three (by norm_num)) seed
  exact S6 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 256896736668108699625062401 gp (by norm_num)

theorem exclude_81 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q)
    (seed : 5241902353849032101525979137 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 5241902353849032101525979137 ∈ P := S2 5241902353849032101525979137 prime_5241902353849032101525979137 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 5241902353849032101525979137 gp (by norm_num)
  exact (by norm_num : 5241902353849032101525979137 ≠ 13) (S3 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 5241902353849032101525979137 gp 13 g1 (by norm_num) (by norm_num))


theorem excluded_high_levels {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ q ∈ P, q) :
    ∀ k ∈ ({36, 38, 39, 55, 58, 73, 77, 81} : Finset ℕ), m % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro k hk hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_36 hP E ((dvd_of_iter 2748779069441 36 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_38 hP E ((dvd_of_iter 6597069766657 38 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_39 hP E ((dvd_of_iter 46179488366593 39 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_55 hP E ((dvd_of_iter 4179340454199820289 55 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_58 hP E ((dvd_of_iter 219055085875300925441 58 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_73 hP E ((dvd_of_iter 188894659314785808547841 73 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_77 hP E ((dvd_of_iter 256896736668108699625062401 77 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_81 hP E ((dvd_of_iter 5241902353849032101525979137 81 (by decide +kernel)).trans (odd_multiple hmod))

-- Section 3. Source saturation, Fermat root, 3-adic budgets, and main theorem.

theorem dbl {m k : ℕ} (hk : 0 < k) (h : m % k = 0) (h2 : m % (2 * k) ≠ k) : m % (2 * k) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · rw [show k * (2 * s) = 2 * k * s from by ring]
    exact Nat.mul_mod_right _ _
  · exfalso
    apply h2
    rw [show k * (2 * s + 1) = 2 * k * s + k from by ring, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)

theorem forced_f6_sat {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ({7, 17, 67, 83, 331, 661} : Finset ℕ) ⊆ P ∧
      ∀ q ∈ P \ {7, 17, 67, 83, 331, 661},
        ∀ r ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ r ∣ q + 1 := by
  obtain ⟨S1, -, S3, -, -, -, S7, S8⟩ := facts hP hK_three E
  have h67 := S7 67 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num)
  have h661 := S7 661 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num)
  have h331 := S1 331 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 661 h661 (by norm_num)
  have h83 := S1 83 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 331 h331 (by norm_num)
  have h7 := S1 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 83 h83 (by norm_num)
  have h17 := S1 17 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 67 h67 (by norm_num)
  refine ⟨E1052Strip.forced_fixed S1 S7, fun q hq r hr hrd => ?_⟩
  obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · have := S3 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 83 h83 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 17 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 67 h67 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · exact S8 67 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num) q hqP hrd
  · have := S3 83 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 331 h331 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 331 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 661 h661 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · exact S8 661 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num) q hqP hrd

theorem full_three_budget {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∑ p ∈ P, (p + 1).factorization 3 ≤ 11 := by
  have dn : (∏ p ∈ P, (p + 1)) ∣ 2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hnp : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ P, p + 1 ≠ 0 := fun _ _ => by omega
  have v := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 : ∀ q ∈ P, q.factorization 3 = 0 := fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp h
      rw [heq] at h3
      exact h3 hq)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hkernel : (3 ^ 11 : ℕ).factorization 3 = 11 := Nat.factorization_pow_self Nat.prime_three
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ P, q.factorization 3 = 0 := Finset.sum_eq_zero hq0
  simpa [hz] using v

theorem fermat_witness {m : ℕ} (hm : 4 ∣ m) (hm0 : m ≠ 0) :
    ∃ t u z k : ℕ, 2 ≤ t ∧ Odd u ∧ m = 2 ^ t * u ∧
      z.Prime ∧ z % 3 = 2 ∧ z ∣ Nat.fermatNumber t ∧
      z = k * 2 ^ (t + 2) + 1 ∧ z ∣ 2 ^ m + 1 := by
  obtain ⟨t, u, hu, ht⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have ht2 : 2 ≤ t := by
    by_contra! hlt
    obtain ⟨v, hv⟩ := hu
    rw [ht, hv] at hm
    interval_cases t <;> norm_num at hm <;> omega
  have hmod : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hpow := h4.pow (2 ^ s)
    change (2 ^ (2 ^ (s + 1)) + 1) % 3 = 2
    rw [pow_succ', pow_mul]
    change (4 ^ (2 ^ s) + 1) % 3 = 2
    change 4 ^ (2 ^ s) + 1 ≡ 2 [MOD 3]
    simpa using hpow.add_right 1
  obtain ⟨z, hz, hzd, hz3⟩ := exists_prime_mod3 _ hmod
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) hz hzd
  refine ⟨t, u, z, k, ht2, hu, ht, hz, hz3, hzd, hk, hzd.trans ?_⟩
  simpa [Nat.fermatNumber, ht, pow_mul] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1

theorem fermat_root {m s : ℕ} (hs : 2 ≤ s) (hm : 2 ^ s ∣ m) (hm0 : m ≠ 0) :
    ∃ R : ℕ, R.Prime ∧ R % 3 = 2 ∧ 2 ^ (s + 2) + 1 ≤ R ∧ R ∣ 2 ^ m + 1 := by
  have h4 : 4 ∣ m := (pow_dvd_pow 2 hs).trans hm
  obtain ⟨t, u, z, k, -, hu, hmu, hz, hz3, -, hk, hzd⟩ := fermat_witness h4 hm0
  have hst : s ≤ t := by
    by_contra hlt
    have hdiv : 2 ^ (t + 1) ∣ m := (pow_dvd_pow 2 (by omega)).trans hm
    rw [hmu, pow_succ] at hdiv
    have h2u : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv
    obtain ⟨v, hv⟩ := hu
    omega
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, zero_mul, zero_add] at hk
      exact absurd hk hz.ne_one
    · exact h0
  have hpow : 2 ^ (s + 2) ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : 2 ^ (t + 2) ≤ k * 2 ^ (t + 2) := Nat.le_mul_of_pos_left _ hk0
  exact ⟨z, hz, hz3, by omega, hzd⟩

theorem fermat_mid_to_twenty {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (c8 : m % 8 = 0) (l8 : m % 16 ≠ 8)
    (h16 : m % 32 ≠ 16) (h32 : m % 64 ≠ 32) (h64 : m % 128 ≠ 64) :
    m % 1048576 = 0 := by
  have c16 : m % 16 = 0 := dbl (k := 8) (by norm_num) c8 l8
  have c32 : m % 32 = 0 := dbl (k := 16) (by norm_num) c16 h16
  have c64 : m % 64 = 0 := dbl (k := 32) (by norm_num) c32 h32
  have c128 : m % 128 = 0 := dbl (k := 64) (by norm_num) c64 h64
  have c256 : m % 256 = 0 := dbl (k := 128) (by norm_num) c128 (fun h => k_d128 hP E (odd_multiple h))
  have c512 : m % 512 = 0 := dbl (k := 256) (by norm_num) c256 (fun h => k_d256 hP E (odd_multiple h))
  have c1024 : m % 1024 = 0 := dbl (k := 512) (by norm_num) c512 (fun h => k_d512 hP E (odd_multiple (d := 2 ^ 9) h))
  have c2048 : m % 2048 = 0 := dbl (k := 1024) (by norm_num) c1024 (fun h => k_d1024 hP E (odd_multiple (d := 2 ^ 10) h))
  have c4096 : m % 4096 = 0 := dbl (k := 2048) (by norm_num) c2048 (fun h => k_d2048 hP E (odd_multiple (d := 2 ^ 11) h))
  have c8192 : m % 8192 = 0 := dbl (k := 4096) (by norm_num) c4096 (fun h => k_d4096 hP E (odd_multiple (d := 2 ^ 12) h))
  have c16384 : m % 16384 = 0 := dbl (k := 8192) (by norm_num) c8192 (fun h => k_d8192 hP E (odd_multiple (d := 2 ^ 13) h))
  have c32768 : m % 32768 = 0 := dbl (k := 16384) (by norm_num) c16384 (fun h => k_d16384 hP E (odd_multiple (d := 2 ^ 14) h))
  have c65536 : m % 65536 = 0 := dbl (k := 32768) (by norm_num) c32768 (fun h => k_d32768 hP E (odd_multiple (d := 2 ^ 15) h))
  have c131072 : m % 131072 = 0 := dbl (k := 65536) (by norm_num) c65536 (fun h => k_d65536 hP E (odd_multiple (d := 2 ^ 16) h))
  have c262144 : m % 262144 = 0 := dbl (k := 131072) (by norm_num) c131072 (fun h => k_d131072 hP E (odd_multiple (d := 2 ^ 17) h))
  have c524288 : m % 524288 = 0 := dbl (k := 262144) (by norm_num) c262144 (fun h => k_d262144 hP E (odd_multiple (d := 2 ^ 18) h))
  exact dbl (k := 524288) (by norm_num) c524288 (fun h => k_d524288 hP E (odd_multiple (d := 2 ^ 19) h))

theorem fermat_pkg {m s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (hF6 : ({7, 17, 67, 83, 331, 661} : Finset ℕ) ⊆ P)
    (hbud : ∑ p ∈ P, (p + 1).factorization 3 ≤ 11)
    (hs : 20 ≤ s) (hsm : 2 ^ s ∣ m) (hm0 : m ≠ 0) :
    ∃ R ∈ P, R % 3 = 2 ∧ 2 ^ (s + 2) + 1 ≤ R ∧ R ∣ 2 ^ m + 1 ∧
      ∑ q ∈ P \ {R, 5, 7, 17, 67, 83, 331, 661}, (q + 1).factorization 3 ≤ 6 := by
  obtain ⟨-, S2, -, -, -, -, -, -⟩ := facts hP hK_three E
  obtain ⟨R, hR, hR3, hRge, hRd⟩ := fermat_root (le_trans (by decide : 2 ≤ 20) hs) hsm hm0
  have h22 : 4194304 ≤ 2 ^ (s + 2) := by
    calc (4194304 : ℕ) = 2 ^ 22 := by norm_num
      _ ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRP : R ∈ P := S2 R hR (by omega)
    (fun hm3 => by have := Finset.mem_singleton.mp hm3; omega) hRd
  have hRF7 : R ∉ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have hsub7 : ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ) ⊆ P := Finset.insert_subset_iff.mpr ⟨h5P, hF6⟩
  have hsub8 : ({R, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ) ⊆ P :=
    Finset.insert_subset_iff.mpr ⟨hRP, hsub7⟩
  have hsplit := Finset.sum_sdiff hsub8 (f := fun q => (q + 1).factorization 3)
  rw [Finset.sum_insert hRF7] at hsplit
  have hv7 : ∑ q ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), (q + 1).factorization 3 = 4 := by decide +kernel
  have hR1 : 1 ≤ (R + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  exact ⟨R, hRP, hR3, hRge, hRd, by omega⟩

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨A1, hH1⟩ ⟨A2, hH2⟩ ⟨A3, hH3⟩ ⟨A4, hH4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), fun n hn hiff he old1 old2 _ h5 hbig _ hev => ?_⟩
  have hnot2 : padicValNat 2 n % 4 ≠ 2 := excludes_two_mod_four hn hiff he
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := fun hm3 => (Finset.mem_filter.mp hm3).2 (Finset.mem_singleton_self 3)
  have hPe : (n.primeFactors.erase 2).erase 3 = P := by
    ext x
    simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton]
    tauto
  obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP hK_three E
  obtain ⟨hF6, hF6sat⟩ := forced_f6_sat hP E
  have h5P : 5 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩⟩, by decide⟩
  have hbud := full_three_budget hP h3P E
  have hdvdP : ∀ {r : ℕ}, r ∈ P → r ∣ n := fun hr =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  have hF7dvd : ∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n := fun p hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | hmem
    · exact h5
    · exact hdvdP (hF6 (by simpa using hmem))
  have h_blk := excluded_levels hP E
  have h_high := excluded_high_levels hP E
  set m := padicValNat 2 n
  have c4 : m % 4 = 0 := by omega
  have c8 : m % 8 = 0 := dbl (k := 4) (by norm_num) c4 (old2 4 (by simp))
  by_cases l8 : m % 16 = 8
  · have h257d : 257 ∣ 2 ^ m + 1 := by
      have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) l8
      norm_num [Nat.add_comm 1] at hd
      exact hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) h257d
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 43 g43 (by norm_num)
    have hF10dvd : ∀ p ∈ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), p ∣ n := fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h5
      · exact hF7dvd 7 (by simp)
      · exact hdvdP g11
      · exact hF7dvd 17 (by simp)
      · exact hdvdP g43
      · exact hF7dvd 67 (by simp)
      · exact hF7dvd 83 (by simp)
      · exact hdvdP g257
      · exact hF7dvd 331 (by simp)
      · exact hF7dvd 661 (by simp)
    have hF10sat : ∀ q ∈ P \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661},
        ∀ r ∈ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), ¬ r ∣ q + 1 := by
      intro q hq r hr hrd
      obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
      have hqF6 : q ∈ P \ {7, 17, 67, 83, 331, 661} := Finset.mem_sdiff.mpr ⟨hqP, fun hm => hqF (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hF6sat q hqF6 7 (by simp) hrd
      · exact hqF (by have := S3 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 43 g43 hrd (by norm_num); subst this; simp)
      · exact hF6sat q hqF6 17 (by simp) hrd
      · exact hqF (by have := S3 43 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) q hqP 257 g257 hrd (by norm_num); subst this; simp)
      · exact hF6sat q hqF6 67 (by simp) hrd
      · exact hF6sat q hqF6 83 (by simp) hrd
      · exact S4 257 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) h257d q hqP hrd
      · exact hF6sat q hqF6 331 (by simp) hrd
      · exact hF6sat q hqF6 661 (by simp) hrd
    have hsub10 : ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h5P
      · exact hF6 (by simp)
      · exact g11
      · exact hF6 (by simp)
      · exact g43
      · exact hF6 (by simp)
      · exact hF6 (by simp)
      · exact g257
      · exact hF6 (by simp)
      · exact hF6 (by simp)
    have hbud10 : ∑ q ∈ P \ {5, 7, 11, 17, 43, 67, 83, 257, 331, 661}, (q + 1).factorization 3 ≤ 5 := by
      have hs := Finset.sum_sdiff hsub10 (f := fun q => (q + 1).factorization 3)
      have hv10 : ∑ q ∈ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ), (q + 1).factorization 3 = 6 := by decide +kernel
      omega
    rw [← hPe] at hF10sat hbud10
    exact (hH1 n hn hiff he l8 hbig hF10dvd hF10sat hbud10).trans (le_max_left _ _)
  have c20 : m % 1048576 = 0 := fermat_mid_to_twenty hP E c8 l8
    (old2 16 (by simp)) (old1 32 (by simp)) (old1 64 (by simp))
  have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hbig)
  have pkg : ∀ s : ℕ, 20 ≤ s → 2 ^ s ∣ m →
      ∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ (s + 2) + 1 ≤ R ∧
        R ∣ 2 ^ m + 1 ∧
        ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 17, 67, 83, 331, 661},
          (q + 1).factorization 3 ≤ 6 := fun s hs hsm => by
    obtain ⟨R, hRP, hR3, hRge, hRd, hsub_bud⟩ := fermat_pkg hP E h5P hF6 hbud hs hsm hm0
    exact ⟨R, by rw [hPe]; exact hRP, hR3, hRge, hRd, by rw [hPe]; exact hsub_bud⟩
  rw [← hPe] at hF6sat
  by_cases l20 : m % 2 ^ 21 = 2 ^ 20
  · exact (hH2 n hn hiff he l20 hF7dvd hF6sat (pkg 20 le_rfl (Nat.dvd_of_mod_eq_zero c20))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have c21 : m % 2 ^ 21 = 0 := dbl (k := 2 ^ 20) (by norm_num) c20 l20
  have c22 : m % 2 ^ 22 = 0 := dbl (k := 2 ^ 21) (by norm_num) c21 (by simpa using h_blk 21 (by decide))
  have c23 : m % 2 ^ 23 = 0 := dbl (k := 2 ^ 22) (by norm_num) c22 (by simpa using h_blk 22 (by decide))
  have c24 : m % 2 ^ 24 = 0 := dbl (k := 2 ^ 23) (by norm_num) c23 (by simpa using h_blk 23 (by decide))
  by_cases l24 : m % 2 ^ 25 = 2 ^ 24
  · exact (hH3 n hn hiff he l24 hF7dvd hF6sat (pkg 24 (by norm_num) (Nat.dvd_of_mod_eq_zero c24))).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have c25 : m % 2 ^ 25 = 0 := dbl (k := 2 ^ 24) (by norm_num) c24 l24
  have c26 : m % 2 ^ 26 = 0 := dbl (k := 2 ^ 25) (by norm_num) c25 (by simpa using h_blk 25 (by decide))
  have c27 : m % 2 ^ 27 = 0 := dbl (k := 2 ^ 26) (by norm_num) c26 (by simpa using h_blk 26 (by decide))
  have c28 : m % 2 ^ 28 = 0 := dbl (k := 2 ^ 27) (by norm_num) c27 (by simpa using h_blk 27 (by decide))
  have c29 : m % 2 ^ 29 = 0 := dbl (k := 2 ^ 28) (by norm_num) c28 (by simpa using h_blk 28 (by decide))
  have c30 : m % 2 ^ 30 = 0 := dbl (k := 2 ^ 29) (by norm_num) c29 (by simpa using h_blk 29 (by decide))
  have c31 : m % 2 ^ 31 = 0 := dbl (k := 2 ^ 30) (by norm_num) c30 (by simpa using h_blk 30 (by decide))
  have c32 : m % 2 ^ 32 = 0 := dbl (k := 2 ^ 31) (by norm_num) c31 (by simpa using h_blk 31 (by decide))
  have c33 : m % 2 ^ 33 = 0 := dbl (k := 2 ^ 32) (by norm_num) c32 (by simpa using h_blk 32 (by decide))
  have hd33 : 2 ^ 33 ∣ m := Nat.dvd_of_mod_eq_zero c33
  exact (hH4 n hn hiff he hd33 (by omega) h_high hF7dvd hF6sat (pkg 33 (by norm_num) hd33)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2
