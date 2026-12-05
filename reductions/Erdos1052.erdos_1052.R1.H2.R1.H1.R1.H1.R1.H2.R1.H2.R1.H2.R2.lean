import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Stripped Graham-weight reduction for the three-adic exponent-thirteen branch
with two-adic exponent congruent to 8 modulo 16 in Erdos problem 1052.
Forces the 11 simple primes {5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581},
proves source saturation and lower-bound pair/triple exclusions, rules out
the case where none of {23, 31, 47} divides n via stripped Graham path weights,
and partitions the remaining frontier into H1, H2, H3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one
  master_gen two_pow_of_no_odd_prime one_add_le_B one_add_pow_dvd_of_odd_mul mersenne_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- H1: 23 divides n (hence 31 does not, and 47 cannot co-occur with 53, 71, or 127).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n → ¬ (47 ∣ n ∧ 53 ∣ n) → ¬ (47 ∣ n ∧ 71 ∣ n) → ¬ (47 ∣ n ∧ 127 ∣ n) →
    padicValNat 2 n ≤ A

-- H2: 31 divides n and 23 does not divide n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 47 divides n and neither 23 nor 31 divides n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    47 ∣ n → ¬ 23 ∣ n → ¬ 31 ∣ n →
    padicValNat 2 n ≤ A

theorem forced_eleven {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (ha : a % 16 = 8) :
    ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ) ⊆ P ∧
      ∀ r ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ),
        ∀ q ∈ P \ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), ¬ r ∣ q + 1 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, _, _, S7, S8⟩ := facts hP hK E
  have h257_dvd : 257 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) ha
    norm_num [Nat.add_comm 1] at hd
    exact hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  have g7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 (by norm_num)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 (by norm_num)
  have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) h257_dvd
  have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨g5, g7, g11, g13, g17, g19, g43, g103, g257, g617, g398581⟩
  · intro r hr q hq hd
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hq' := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 19 g19 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 13 g13 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 43 g43 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 103 g103 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 398581 g398581 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 398581 g398581 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 257 g257 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 617 g617 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) h257_dvd q hqP hd
    · have hq' := S3 617 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 398581 g398581 hd (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · exact S8 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) q hqP hd

theorem strip_thirteen {a : ℕ} {P : Finset ℕ}
    (hF : ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ) ⊆ P)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 1048576 * ∏ p ∈ P \ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), (p + 1) =
      2 ^ (a + 1) * 562059 * ∏ p ∈ P \ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hL : (1 + 3 ^ 13) * ∏ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), (p + 1) =
      1048576 * 1283635056199929488055 := by decide
  have hR : 3 ^ 13 * ∏ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p =
      562059 * 1283635056199929488055 := by decide
  have hbal' : (2 ^ a + 1) * ((1 + 3 ^ 13) * ∏ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), (p + 1)) *
      ∏ p ∈ P \ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), (p + 1) =
      2 ^ (a + 1) * (3 ^ 13 * ∏ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p) *
      ∏ p ∈ P \ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p := by
    nlinarith only [hbal]
  rw [hL, hR] at hbal'
  nlinarith only [hbal']

theorem stripped_lower_kill {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * 1048576 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 562059 * ∏ p ∈ Q, p)
    {S : Finset ℕ} (hS : S ⊆ Q)
    (hineq : 2 * 562059 * ∏ p ∈ S, p ≤ 1048576 * ∏ p ∈ S, (p + 1)) : False := by
  have hpos : ∀ p ∈ Q, 0 < p := fun p hp => (hQ p hp).1.pos
  rw [← Finset.prod_sdiff hS, ← Finset.prod_sdiff hS (f := fun p => p)] at E
  have hle : ∏ p ∈ Q \ S, p ≤ ∏ p ∈ Q \ S, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hYD : 0 < ∏ p ∈ Q \ S, p := Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  have hXA : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have h1 : 2 ^ (a + 1) * 562059 * ((∏ p ∈ Q \ S, p) * ∏ p ∈ S, p) ≤
      2 ^ a * 1048576 * ((∏ p ∈ Q \ S, (p + 1)) * ∏ p ∈ S, (p + 1)) := by
    rw [pow_succ]
    calc 2 ^ a * 2 * 562059 * ((∏ p ∈ Q \ S, p) * ∏ p ∈ S, p)
        = 2 ^ a * ((∏ p ∈ Q \ S, p) * (2 * 562059 * ∏ p ∈ S, p)) := by ring
      _ ≤ 2 ^ a * ((∏ p ∈ Q \ S, (p + 1)) * (1048576 * ∏ p ∈ S, (p + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hineq)
      _ = 2 ^ a * 1048576 * ((∏ p ∈ Q \ S, (p + 1)) * ∏ p ∈ S, (p + 1)) := by ring
  have h2 : 2 ^ a * 1048576 * ((∏ p ∈ Q \ S, (p + 1)) * ∏ p ∈ S, (p + 1)) <
      (2 ^ a + 1) * 1048576 * ((∏ p ∈ Q \ S, (p + 1)) * ∏ p ∈ S, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by norm_num))
      (Nat.mul_pos (lt_of_lt_of_le hYD hle) hXA)
  omega

theorem stripped_three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 1048576 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 562059 * ∏ p ∈ Q, p) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 7 := by
  have dn : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ (a + 1) * 562059 * ∏ p ∈ Q, p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 562059 3 = 7 := by decide +kernel
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

theorem standard_decreasing {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    ((p : ℚ) + 1) / (p - 1) ≤ ((k : ℚ) + 1) / (k - 1) := by
  have h1 : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℚ) ≤ p := by exact_mod_cast hkp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem small_leaves_excl_fin : ∀ q : Fin 401, q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → q.val ≠ 11 →
    q.val ≠ 17 → q.val ≠ 23 → q.val ≠ 47 → 3 ∣ q.val + 1 → q.val + 1 ∣ 373248 →
    q.val ∈ ({53, 71, 107, 191, 383} : Finset ℕ) := by decide +kernel

theorem small_leaves_excl {q : ℕ} (h : q ≤ 400) (hp : q.Prime) (h2 : q ≠ 2)
    (h5 : q ≠ 5) (h11 : q ≠ 11) (h17 : q ≠ 17) (h23 : q ≠ 23) (h47 : q ≠ 47)
    (hd : 3 ∣ q + 1) (hfac : ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3) :
    q ∈ ({53, 71, 107, 191, 383} : Finset ℕ) := by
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
  exact small_leaves_excl_fin ⟨q, by omega⟩ hp h2 h5 h11 h17 h23 h47 hd (by simpa using hdvd)

theorem leaf_401_1200_bound : ∀ q : Fin 1201, 401 ≤ q.val → q.val.Prime → 3 ∣ q.val + 1 →
    (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3) →
    ((q.val : ℚ) + 1) / ((q.val : ℚ) - 1) ≤ (601 / 600 : ℚ) ^ ((q.val + 1).factorization 3) := by
  decide +kernel

theorem small_32_product : ∀ S ∈ ({53, 71, 107, 191, 383} : Finset ℕ).powerset,
    (∑ q ∈ S, (q + 1).factorization 3 ≤ 7) →
    (∏ q ∈ S, (if q = 53 then (10818 / 10525 : ℚ)
      else if q = 71 then (7212 / 7075 : ℚ)
      else if q = 107 then (81 / 80 : ℚ)
      else if q = 191 then (4808 / 4775 : ℚ)
      else if q = 383 then (9616 / 9575 : ℚ)
      else 1)) * (601 / 600 : ℚ) ^ (7 - ∑ q ∈ S, (q + 1).factorization 3) ≤
      (971278 / 916700 : ℚ) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem kill_no_23_31_47 {a : ℕ} {Q : Finset ℕ} (ha : 262 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hF : ∀ r ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ),
      ∀ q ∈ Q, ¬ r ∣ q + 1)
    (hn5 : 5 ∉ Q) (hn7 : 7 ∉ Q) (hn11 : 11 ∉ Q) (hn17 : 17 ∉ Q)
    (hn23 : 23 ∉ Q) (hn31 : 31 ∉ Q) (hn47 : 47 ∉ Q)
    (E : (2 ^ a + 1) * 1048576 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 562059 * ∏ p ∈ Q, p) :
    False := by
  let w : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 7 then 1 else if p = 31 then 1 else
    if p = 421 then (422 / 421 : ℚ) * (601 / 600) else
    if p = 211 then (212 / 211 : ℚ) * ((422 / 421 : ℚ) * (601 / 600)) else
    if p = 283 then (284 / 283 : ℚ) * (601 / 600) else
    if p = 53 then (54 / 53 : ℚ) * ((212 / 211 : ℚ) * ((422 / 421 : ℚ) * (601 / 600))) else
    if p = 71 then (72 / 71 : ℚ) * ((284 / 283 : ℚ) * (601 / 600)) else
    if p = 107 then (81 / 80 : ℚ) else
    if p = 127 then (96 / 95 : ℚ) else
    if p = 191 then (4808 / 4775 : ℚ) else
    if p = 383 then (9616 / 9575 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hw_bounds : ∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hpp := (hQ p hp).1
    have hp2 := (hQ p hp).2.1
    have hp3 := (hQ p hp).2.2
    have hp7 : p ≠ 7 := fun h => hn7 (h ▸ hp)
    have hp31 : p ≠ 31 := fun h => hn31 (h ▸ hp)
    have hlow := one_add_le_B hpp.two_le
    by_cases hsmall : p < 422
    · have htest : ∀ x : Fin 422, x.val.Prime → x.val ≠ 2 → x.val ≠ 3 → x.val ≠ 7 → x.val ≠ 31 →
          1 + 1 / (x.val : ℚ) ≤ w x.val ∧ w x.val ≤ ((x.val : ℚ) + 1) / ((x.val : ℚ) - 1) := by
        decide +kernel
      exact htest ⟨p, hsmall⟩ hpp hp2 hp3 hp7 hp31
    · have hw_eq : w p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        dsimp only [w]
        simp [show p ≠ 3 by omega, show p ≠ 7 by omega, show p ≠ 31 by omega,
          show p ≠ 421 by omega, show p ≠ 211 by omega, show p ≠ 283 by omega,
          show p ≠ 53 by omega, show p ≠ 71 by omega, show p ≠ 107 by omega,
          show p ≠ 127 by omega, show p ≠ 191 by omega, show p ≠ 383 by omega]
      rw [hw_eq]
      exact ⟨hlow, le_rfl⟩
  have hstep : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({3, 257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hp c hc hd _ hne
    have hpp := (hQ p hp).1
    have hp2 := (hQ p hp).2.1
    have hp3 := (hQ p hp).2.2
    have hc3 := (hQ c hc).2.2
    have hup := (hw_bounds p hp).2
    have hnoF : ∀ r ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), ¬ r ∣ p + 1 :=
      fun r hr => hF r hr p hp
    have hno_small : p ≠ 23 ∧ p ≠ 31 ∧ p ≠ 47 ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 11 ∣ p + 1 ∧
        ¬ 13 ∣ p + 1 ∧ ¬ 17 ∣ p + 1 ∧ ¬ 19 ∣ p + 1 ∧ ¬ 43 ∣ p + 1 ∧ ¬ 103 ∣ p + 1 ∧
        ¬ 257 ∣ p + 1 ∧ ¬ 617 ∣ p + 1 ∧ ¬ 398581 ∣ p + 1 :=
      ⟨fun h => hn23 (h ▸ hp), fun h => hn31 (h ▸ hp), fun h => hn47 (h ▸ hp),
        hnoF 5 (by simp), hnoF 7 (by simp), hnoF 11 (by simp), hnoF 13 (by simp),
        hnoF 17 (by simp), hnoF 19 (by simp), hnoF 43 (by simp), hnoF 103 (by simp),
        hnoF 257 (by simp), hnoF 617 (by simp), hnoF 398581 (by simp)⟩
    have hc_not7 : c ≠ 7 := fun h => hF 7 (by simp) p hp (h ▸ hd)
    have hc_not31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h_large_step : ∀ {c0 : ℕ}, 1201 ≤ p →
        (1 + 1 / (c0 : ℚ)) * (601 / 600 : ℚ) ≤ w c0 → (1 + 1 / (c0 : ℚ)) * w p ≤ w c0 := by
      intro c0 hp1201 hc0
      have hpos : (0 : ℚ) ≤ 1 + 1 / (c0 : ℚ) := by positivity
      have hle : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (601 / 600 : ℚ) := by
        simpa using standard_decreasing (by decide : 2 ≤ 1201) hp1201 |>.trans (by norm_num)
      exact (mul_le_mul_of_nonneg_left (hup.trans hle) hpos).trans hc0
    by_cases hc421 : c = 421
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 4 := by omega
        have heq : p = 421 * j - 1 := by omega
        have hcheck : ∀ j : Fin 4, Nat.Prime (421 * j.val - 1) →
            ¬ 5 ∣ 421 * j.val → ¬ 7 ∣ 421 * j.val → ¬ 11 ∣ 421 * j.val → ¬ 13 ∣ 421 * j.val →
            (1 + 1 / (421 : ℚ)) * w (421 * j.val - 1) ≤ w 421 := by decide +kernel
        simpa [← heq] using hcheck ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
    by_cases hc211 : c = 211
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 6 := by omega
        have heq : p = 211 * j - 1 := by omega
        have hcheck : ∀ j : Fin 6, Nat.Prime (211 * j.val - 1) →
            ¬ 5 ∣ 211 * j.val → ¬ 7 ∣ 211 * j.val → ¬ 11 ∣ 211 * j.val → ¬ 13 ∣ 211 * j.val →
            (1 + 1 / (211 : ℚ)) * w (211 * j.val - 1) ≤ w 211 := by decide +kernel
        simpa [← heq] using hcheck ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
    by_cases hc283 : c = 283
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 6 := by omega
        have heq : p = 283 * j - 1 := by omega
        have hcheck : ∀ j : Fin 6, Nat.Prime (283 * j.val - 1) →
            ¬ 5 ∣ 283 * j.val → ¬ 7 ∣ 283 * j.val → ¬ 11 ∣ 283 * j.val → ¬ 13 ∣ 283 * j.val →
            (1 + 1 / (283 : ℚ)) * w (283 * j.val - 1) ≤ w 283 := by decide +kernel
        simpa [← heq] using hcheck ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
    by_cases hc53 : c = 53
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 24 := by omega
        have heq : p = 53 * j - 1 := by omega
        have hsurv : ∀ k : Fin 24, Nat.Prime (53 * k.val - 1) →
            ¬ 5 ∣ 53 * k.val → ¬ 7 ∣ 53 * k.val → ¬ 11 ∣ 53 * k.val → ¬ 13 ∣ 53 * k.val →
            k.val = 4 ∨ k.val = 6 ∨ k.val = 18 := by decide +kernel
        have hcases := hsurv ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
        rcases hcases with rfl | rfl | rfl <;> rw [heq] <;> norm_num [w]
    by_cases hc71 : c = 71
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 18 := by omega
        have heq : p = 71 * j - 1 := by omega
        have hsurv : ∀ k : Fin 18, Nat.Prime (71 * k.val - 1) →
            ¬ 5 ∣ 71 * k.val → ¬ 7 ∣ 71 * k.val → ¬ 11 ∣ 71 * k.val → ¬ 13 ∣ 71 * k.val →
            k.val = 4 := by decide +kernel
        have hcase := hsurv ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
        dsimp at hcase
        subst hcase
        rw [heq]
        norm_num [w]
    by_cases hc107 : c = 107
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 12 := by omega
        have heq : p = 107 * j - 1 := by omega
        have hcheck : ∀ j : Fin 12, Nat.Prime (107 * j.val - 1) →
            ¬ 5 ∣ 107 * j.val → ¬ 7 ∣ 107 * j.val → ¬ 11 ∣ 107 * j.val → ¬ 13 ∣ 107 * j.val →
            (1 + 1 / (107 : ℚ)) * w (107 * j.val - 1) ≤ w 107 := by decide +kernel
        simpa [← heq] using hcheck ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
    by_cases hc127 : c = 127
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 10 := by omega
        have heq : p = 127 * j - 1 := by omega
        have hcheck : ∀ j : Fin 10, Nat.Prime (127 * j.val - 1) →
            ¬ 5 ∣ 127 * j.val → ¬ 7 ∣ 127 * j.val → ¬ 11 ∣ 127 * j.val → ¬ 13 ∣ 127 * j.val →
            (1 + 1 / (127 : ℚ)) * w (127 * j.val - 1) ≤ w 127 := by decide +kernel
        simpa [← heq] using hcheck ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
    by_cases hc191 : c = 191
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 8 := by omega
        have heq : p = 191 * j - 1 := by omega
        have hcheck : ∀ j : Fin 8, Nat.Prime (191 * j.val - 1) →
            ¬ 5 ∣ 191 * j.val → ¬ 7 ∣ 191 * j.val → ¬ 11 ∣ 191 * j.val → ¬ 13 ∣ 191 * j.val →
            (1 + 1 / (191 : ℚ)) * w (191 * j.val - 1) ≤ w 191 := by decide +kernel
        simpa [← heq] using hcheck ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
    by_cases hc383 : c = 383
    · subst c
      by_cases hp1201 : 1201 ≤ p
      · exact h_large_step hp1201 (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j < 4 := by omega
        have heq : p = 383 * j - 1 := by omega
        have hcheck : ∀ j : Fin 4, Nat.Prime (383 * j.val - 1) →
            ¬ 5 ∣ 383 * j.val → ¬ 7 ∣ 383 * j.val → ¬ 11 ∣ 383 * j.val → ¬ 13 ∣ 383 * j.val →
            (1 + 1 / (383 : ℚ)) * w (383 * j.val - 1) ≤ w 383 := by decide +kernel
        simpa [← heq] using hcheck ⟨j, hjlt⟩ (heq ▸ hpp)
          (hj ▸ hno_small.2.2.2.1) (hj ▸ hno_small.2.2.2.2.1)
          (hj ▸ hno_small.2.2.2.2.2.1) (hj ▸ hno_small.2.2.2.2.2.2.1)
    exact False.elim (hne (by
      dsimp only [w]
      simp [hc3, hc_not7, hc_not31, hc421, hc211, hc283, hc53, hc71, hc107, hc127, hc191, hc383]))
  have bk : ∀ c : ℕ, c.Prime → c ∣ 562059 → c ∈ ({3, 257} : Finset ℕ) := by
    intro c hcp hcd
    have heq : (562059 : ℕ) = 3 ^ 7 * 257 := by decide
    rw [heq] at hcd
    rcases (Nat.Prime.dvd_mul hcp).mp hcd with h | h
    · have hc3 : c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num) c hcp h
      rw [Finset.mem_singleton.mp hc3]
      decide
    · have hc257 := (Nat.prime_dvd_prime_iff_eq hcp (by decide : Nat.Prime 257)).mp h
      rw [hc257]
      decide
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) bk
    (by decide) E w hw_bounds hstep
  let L2 := L.filter (fun q => 3 ∣ q + 1)
  let L1 := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hsplit : (∏ q ∈ L2, w q) * (∏ q ∈ L1, w q) = ∏ q ∈ L, w q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) w
  have hm_L1 : ∀ q ∈ L1, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    obtain ⟨hqL, hnd⟩ := Finset.mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hcd
    have hmem := hleaf q hqL c hcp hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hnd hcd
    · exact hF 257 (by simp) q (hLP hqL) hcd
  have hM_bound : ∏ q ∈ L1, w q ≤ (w 3 * w 7 * w 31 * w 127) * (2048 / 2047) :=
    mersenne_bound w L1 (fun q hq => (hQ q (hLP (Finset.mem_filter.mp hq).1)).1) hm_L1
      (fun q hq => by
        have hqQ := hLP (Finset.mem_filter.mp hq).1
        have hpos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        exact ⟨lt_of_lt_of_le (by linarith) (hw_bounds q hqQ).1, (hw_bounds q hqQ).2⟩)
      (by norm_num [w])
  have hL2Q : L2 ⊆ Q := (Finset.filter_subset _ _).trans hLP
  have hfac_L2 : ∀ q ∈ L2, ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3 := by
    intro q hq r hr
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · right
      have hmem := hleaf q (Finset.mem_filter.mp hq).1 r
        (Nat.prime_of_mem_primeFactors hr) hr2 (Nat.dvd_of_mem_primeFactors hr)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · exact False.elim (hF 257 (by simp) q (hL2Q hq) (Nat.dvd_of_mem_primeFactors hr))
  let L2s := L2.filter (fun q => q ≤ 400)
  let L2l := L2.filter (fun q => ¬ q ≤ 400)
  have hL2_split : (∏ q ∈ L2s, w q) * (∏ q ∈ L2l, w q) = ∏ q ∈ L2, w q :=
    Finset.prod_filter_mul_prod_filter_not L2 (fun q => q ≤ 400) w
  have hL2s_sub : L2s ⊆ ({53, 71, 107, 191, 383} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqL2, hq400⟩ := Finset.mem_filter.mp hq
    have hqQ := hL2Q hqL2
    exact small_leaves_excl hq400 (hQ q hqQ).1 (hQ q hqQ).2.1
      (fun h => hn5 (h ▸ hqQ)) (fun h => hn11 (h ▸ hqQ)) (fun h => hn17 (h ▸ hqQ))
      (fun h => hn23 (h ▸ hqQ)) (fun h => hn47 (h ▸ hqQ))
      (Finset.mem_filter.mp hqL2).2 (hfac_L2 q hqL2)
  have htb := stripped_three_budget (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2⟩) E
  have hdisj : Disjoint L2s L2l := Finset.disjoint_filter.mpr (fun _ _ h hn => hn h)
  have hL2sl_sub : L2s ∪ L2l ⊆ Q :=
    Finset.union_subset ((Finset.filter_subset _ _).trans hL2Q)
      ((Finset.filter_subset _ _).trans hL2Q)
  have hsum_both : (∑ q ∈ L2s, (q + 1).factorization 3) +
      ∑ q ∈ L2l, (q + 1).factorization 3 ≤ 7 := by
    rw [← Finset.sum_union hdisj]
    exact (Finset.sum_le_sum_of_subset hL2sl_sub).trans htb
  have hL2l_bound : ∏ q ∈ L2l, w q ≤
      (601 / 600 : ℚ) ^ (7 - ∑ q ∈ L2s, (q + 1).factorization 3) := by
    have hle_each : ∀ q ∈ L2l, w q ≤ (601 / 600 : ℚ) ^ ((q + 1).factorization 3) := by
      intro q hq
      obtain ⟨hqL2, hqgt⟩ := Finset.mem_filter.mp hq
      have h401 : 401 ≤ q := Nat.lt_of_not_ge hqgt
      have hqQ := hL2Q hqL2
      have h3q := (Finset.mem_filter.mp hqL2).2
      have hup := (hw_bounds q hqQ).2
      by_cases hq1200 : q ≤ 1200
      · exact hup.trans (leaf_401_1200_bound ⟨q, by omega⟩ (by simpa using h401)
          (hQ q hqQ).1 h3q (hfac_L2 q hqL2))
      · have hstd : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (601 / 600 : ℚ) := by
          simpa using (standard_decreasing (by decide : 2 ≤ 1201) (by omega)).trans (by norm_num)
        have hv1 : 1 ≤ (q + 1).factorization 3 :=
          Nat.prime_three.factorization_pos_of_dvd (by omega) h3q
        exact (hup.trans hstd).trans (le_self_pow₀ (by norm_num) (by omega))
    have hprod_le : ∏ q ∈ L2l, w q ≤ ∏ q ∈ L2l, (601 / 600 : ℚ) ^ ((q + 1).factorization 3) :=
      Finset.prod_le_prod (fun q hq => by
        have hqQ := hL2Q (Finset.mem_filter.mp hq).1
        exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1)
        hle_each
    rw [Finset.prod_pow_eq_pow_sum] at hprod_le
    exact hprod_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hL2s_eq : ∏ q ∈ L2s, w q = ∏ q ∈ L2s,
      (if q = 53 then (10818 / 10525 : ℚ)
      else if q = 71 then (7212 / 7075 : ℚ)
      else if q = 107 then (81 / 80 : ℚ)
      else if q = 191 then (4808 / 4775 : ℚ)
      else if q = 383 then (9616 / 9575 : ℚ)
      else 1) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hmem := hL2s_sub hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num [w]
  have hL2_bound : ∏ q ∈ L2, w q ≤ (971278 / 916700 : ℚ) := by
    rw [← hL2_split]
    have hL2s_nonneg : (0 : ℚ) ≤ ∏ q ∈ L2s, w q := Finset.prod_nonneg fun q hq => by
      have hqQ := hL2Q (Finset.mem_filter.mp hq).1
      exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1
    have hL2l_nonneg : (0 : ℚ) ≤ ∏ q ∈ L2l, w q := Finset.prod_nonneg fun q hq => by
      have hqQ := hL2Q (Finset.mem_filter.mp hq).1
      exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1
    calc (∏ q ∈ L2s, w q) * (∏ q ∈ L2l, w q)
        ≤ (∏ q ∈ L2s, w q) * (601 / 600 : ℚ) ^ (7 - ∑ q ∈ L2s, (q + 1).factorization 3) :=
          mul_le_mul_of_nonneg_left hL2l_bound hL2s_nonneg
      _ ≤ (971278 / 916700 : ℚ) := by
          rw [hL2s_eq]
          exact small_32_product L2s (Finset.mem_powerset.mpr hL2s_sub) (by omega)
  have hL1_nonneg : (0 : ℚ) ≤ ∏ q ∈ L1, w q := Finset.prod_nonneg fun q hq => by
    have hqQ := hLP (Finset.mem_filter.mp hq).1
    exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1
  have hL2_nonneg : (0 : ℚ) ≤ ∏ q ∈ L2, w q := Finset.prod_nonneg fun q hq => by
    have hqQ := hL2Q hq
    exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1
  have hpow : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
  have ha_ub : 1 + 1 / (2 : ℚ) ^ a ≤ (4097 / 4096 : ℚ) := by
    have : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 12 := one_div_le_one_div_of_le (by positivity) hpow
    norm_num at this ⊢
    linarith
  have hw_mersenne : (w 3 * w 7 * w 31 * w 127) * (2048 / 2047) = (96 / 95 : ℚ) * (2048 / 2047) := by
    norm_num [w]
  rw [hw_mersenne] at hM_bound
  have hupper : (1 + 1 / (2 : ℚ) ^ a) * (1048576 / 562059 : ℚ) * ∏ q ∈ L, w q < 2 := by
    rw [← hsplit]
    calc (1 + 1 / (2 : ℚ) ^ a) * (1048576 / 562059 : ℚ) * ((∏ q ∈ L2, w q) * ∏ q ∈ L1, w q)
        ≤ (4097 / 4096 : ℚ) * (1048576 / 562059 : ℚ) *
            ((971278 / 916700 : ℚ) * ((96 / 95 : ℚ) * (2048 / 2047))) := by
          gcongr
      _ < 2 := by norm_num
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * (1048576 / 562059 : ℚ) * ∏ q ∈ L, w q := by
    simpa using hmain
  linarith

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hup hiff he ha16 ha262 hsieve => ?_⟩
  have hn0 : n ≠ 0 := hup.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he2 =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one hup h3pf (by norm_num) hs
  rw [he, ha] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set F11 : Finset ℕ := {5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581}
  obtain ⟨hFsub, hFsat⟩ := forced_eleven hP E ha16
  have hFdvd : ∀ p ∈ F11, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hFsub hp)).1)
  set Q := P \ F11
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := by
    intro q hq
    have hqP := Finset.sdiff_subset hq
    have hqpf := Finset.mem_filter.mp hqP
    exact ⟨(hP q hqP).1, (hP q hqP).2, fun h => hqpf.2 (Finset.mem_singleton.mpr h)⟩
  have hQ2 : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩
  have hmemQ : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → p ∉ F11 → p ∣ n → p ∈ Q := by
    intro p hpp hp2 hp3 hpF hpd
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, hpd, hn0⟩⟩, fun h => hp3 (Finset.mem_singleton.mp h)⟩, hpF⟩
  have hnmemQ : ∀ {p : ℕ}, ¬ p ∣ n → p ∉ Q := fun hnd hq =>
    hnd (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.sdiff_subset hq)).1))
  have E' := strip_thirteen hFsub E
  by_cases h23 : 23 ∣ n
  · have hn31 : ¬ 31 ∣ n := by
      intro h31
      have hsub : ({23, 31} : Finset ℕ) ⊆ Q := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h23
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h31
      exact stripped_lower_kill hQ2 E' hsub (by decide)
    have hn47_53 : ¬ (47 ∣ n ∧ 53 ∣ n) := by
      rintro ⟨h47, h53⟩
      have hsub : ({23, 47, 53} : Finset ℕ) ⊆ Q := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h23
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h47
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h53
      exact stripped_lower_kill hQ2 E' hsub (by decide)
    have hn47_71 : ¬ (47 ∣ n ∧ 71 ∣ n) := by
      rintro ⟨h47, h71⟩
      have hsub : ({23, 47, 71} : Finset ℕ) ⊆ Q := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h23
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h47
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h71
      exact stripped_lower_kill hQ2 E' hsub (by decide)
    have hn47_127 : ¬ (47 ∣ n ∧ 127 ∣ n) := by
      rintro ⟨h47, h127⟩
      have hsub : ({23, 47, 127} : Finset ℕ) ⊆ Q := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h23
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h47
        · exact hmemQ (by decide) (by decide) (by decide) (by decide) h127
      exact stripped_lower_kill hQ2 E' hsub (by decide)
    exact (hA1 n hup hiff he ha16 ha262 hsieve hFdvd h23 hn31 hn47_53 hn47_71 hn47_127).trans
      (le_max_left _ _)
  · by_cases h31 : 31 ∣ n
    · exact (hA2 n hup hiff he ha16 ha262 hsieve hFdvd h31 h23).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases h47 : 47 ∣ n
      · exact (hA3 n hup hiff he ha16 ha262 hsieve hFdvd h47 h23 h31).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact False.elim (kill_no_23_31_47 ha262 hQ hFsat
          (fun h => (Finset.mem_sdiff.mp h).2 (by decide))
          (fun h => (Finset.mem_sdiff.mp h).2 (by decide))
          (fun h => (Finset.mem_sdiff.mp h).2 (by decide))
          (fun h => (Finset.mem_sdiff.mp h).2 (by decide))
          (hnmemQ h23) (hnmemQ h31) (hnmemQ h47) E')

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2
