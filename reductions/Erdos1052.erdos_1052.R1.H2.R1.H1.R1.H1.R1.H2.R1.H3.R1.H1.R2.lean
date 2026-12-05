import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1 (where 3 is the sole
repeated odd prime of the unitary perfect number n, n.factorization 3 = 19, and padicValNat 2 n is
odd) by stripping all ten forced simple primes
F10 = {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} from 1 + 3^19, proving 17 | n
unconditionally via a weighted Graham leaf bound on Q = P \ F10, and partitioning the residual
leaf frontier:
  1. Forces F10 inside P, derives the pure three-power stripped balance with numerator factor
     8388608 and denominator factor 4782969 = 3^14 on Q, uses 3 | 2^a + 1 (from Odd a) to tighten
     the residual three-adic budget on Q to at most 13, eliminates eighteen non-leaf primes below
     150, and proves not (67 | n and 101 | n).
  2. Proves not (9 | padicValNat 2 n), restricts every prime divisor q | padicValNat 2 n to
     {3, 269, 347, 353, 383} or q >= 401, and upgrades the lower bound to 269 <= padicValNat 2 n
     (and 807 <= padicValNat 2 n whenever 3 | padicValNat 2 n).
  3. Proves 17 in Q unconditionally (so all eleven primes of F11 divide n) and eliminates 46 of
     the 64 truth-table cells on {17, 47, 53, 71, 107, 127}, adds pure-Nat abundancy exclusions
     ruling out 67 and all extra primes q <= 302 on the dense branch, and partitions the remaining
     18 cells cleanly into H1, H2, H3, H4.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow
  kernel_balance_one master_gen mersenne_bound two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq three_dvd_two_pow_add_one)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    269 ≤ padicValNat 2 n →
    ¬ 9 ∣ padicValNat 2 n →
    (3 ∣ padicValNat 2 n → 807 ≤ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ)) →
    ¬ (67 ∣ n ∧ 101 ∣ n) →
    47 ∣ n → ¬ 53 ∣ n → (71 ∣ n ∨ (107 ∣ n ∧ 127 ∣ n)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    269 ≤ padicValNat 2 n →
    ¬ 9 ∣ padicValNat 2 n →
    (3 ∣ padicValNat 2 n → 807 ≤ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ)) →
    ¬ (67 ∣ n ∧ 101 ∣ n) →
    ¬ 47 ∣ n → 53 ∣ n → (71 ∣ n ∨ (107 ∣ n ∧ 127 ∣ n)) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    269 ≤ padicValNat 2 n →
    ¬ 9 ∣ padicValNat 2 n →
    (3 ∣ padicValNat 2 n → 807 ≤ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ)) →
    ¬ (67 ∣ n ∧ 101 ∣ n) →
    47 ∣ n → 53 ∣ n → ¬ 71 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    269 ≤ padicValNat 2 n →
    ¬ 9 ∣ padicValNat 2 n →
    (3 ∣ padicValNat 2 n → 807 ≤ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ)) →
    ¬ (67 ∣ n ∧ 101 ∣ n) →
    47 ∣ n → 53 ∣ n → 71 ∣ n →
    ((107 ∣ n ∨ 127 ∣ n) → ¬ 67 ∣ n) →
    (107 ∣ n → 127 ∣ n → ∀ q : ℕ, q.Prime → q ≤ 302 → q ∣ n → q ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ)) →
    padicValNat 2 n ≤ A

-- Section 1. Forced F10 primes, stripped three-power balance, small-prime exclusions, and odd-a sieve.

theorem standard_decreasing {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((k : ℚ) + 1) / ((k : ℚ) - 1) := by
  have h1 : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℚ) ≤ p := by exact_mod_cast hkp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem forced_f10_and_saturation {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ P ∧
      ¬ (67 ∈ P ∧ 101 ∈ P) ∧
      (∀ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, ∀ r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), ¬ r ∣ q + 1) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, -, S7, S8⟩ := facts hP hK E
  have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 (by norm_num)
  have g31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 (by norm_num)
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
  have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 (by norm_num)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
  have g7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 (by norm_num)
  have hsub : ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h67_101 : ¬ (67 ∈ P ∧ 101 ∈ P) := by
    rintro ⟨h67, h101⟩
    have := S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 h67 101 h101 (by norm_num) (by norm_num)
    omega
  refine ⟨hsub, h67_101, fun q hq r hr hrd => ?_⟩
  obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 389 g389 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 13 g13 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 131 g131 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 389 g389 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 2851 g2851 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 2851 g2851 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 101917 g101917 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 101917 g101917 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · exact S8 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) q hqP hrd
  · exact S8 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) q hqP hrd

theorem strip_f10 {a : ℕ} {P : Finset ℕ}
    (hF : ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 8388608 * ∏ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, (q + 1) =
      2 ^ (a + 1) * 4782969 * ∏ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, q := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at E
  have hnum : (∏ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), (p + 1)) = 92672459919914434560 := by decide
  have hden : (∏ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p) = 52839458385951682445 := by decide
  rw [hnum, hden, show 1 + 3 ^ 19 = 1162261468 from by norm_num,
      show 3 ^ 19 = 1162261467 from by norm_num] at E
  have hmul : ((2 ^ a + 1) * 8388608 * ∏ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, (q + 1)) * 12839988387786258834135 =
      (2 ^ (a + 1) * 4782969 * ∏ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, q) * 12839988387786258834135 := by
    calc ((2 ^ a + 1) * 8388608 * ∏ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, (q + 1)) * 12839988387786258834135
        = (2 ^ a + 1) * 1162261468 * ((∏ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, (q + 1)) * 92672459919914434560) := by ring
      _ = 2 ^ (a + 1) * 1162261467 * ((∏ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, q) * 52839458385951682445) := E
      _ = (2 ^ (a + 1) * 4782969 * ∏ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, q) * 12839988387786258834135 := by ring
  exact Nat.mul_right_cancel (by norm_num : 0 < 12839988387786258834135) hmul

theorem factorization_three_eq (m : ℕ) {n k : ℕ} (hm0 : m ≠ 0) (hm3 : ¬ 3 ∣ m)
    (hn : n = 3 ^ k * m) : n.factorization 3 = k := by
  subst hn
  rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd hm3, add_zero]

theorem stripped_three_budget_odd {a : ℕ} {Q : Finset ℕ} (ha2 : a % 2 = 1)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 8388608 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 4782969 * ∏ q ∈ Q, q) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 13 := by
  have dn : ((2 ^ a + 1) * ∏ q ∈ Q, (q + 1)) ∣ 2 ^ (a + 1) * 4782969 * ∏ q ∈ Q, q := by
    refine ⟨8388608, ?_⟩
    calc 2 ^ (a + 1) * 4782969 * ∏ q ∈ Q, q
        = (2 ^ a + 1) * 8388608 * ∏ q ∈ Q, (q + 1) := E.symm
      _ = ((2 ^ a + 1) * ∏ q ∈ Q, (q + 1)) * 8388608 := by ring
  have hnq : ∀ q ∈ Q, q ≠ 0 := fun q hq => (hQ q hq).1.ne_zero
  have hnp : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have hd : ∀ q ∈ Q, q + 1 ≠ 0 := fun _ _ => by omega
  have hp1_nz : (∏ q ∈ Q, (q + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd
  have h2a_nz : 2 ^ a + 1 ≠ 0 := by positivity
  have v := (Nat.factorization_le_iff_dvd (mul_ne_zero h2a_nz hp1_nz) (by positivity)).mpr dn 3
  have hq0 : ∀ q ∈ Q, q.factorization 3 = 0 := fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 4782969 3 = 14 :=
    factorization_three_eq 1 (by norm_num) (by norm_num) (by norm_num)
  have h3d : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_add_one ha2
  have h2a_v3 : 1 ≤ (2 ^ a + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd h2a_nz h3d
  rw [Nat.factorization_mul h2a_nz hp1_nz, Finsupp.add_apply, Nat.factorization_prod_apply hd,
      Nat.factorization_mul (by positivity) hnp, Nat.factorization_mul (by positivity) (by norm_num),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := Finset.sum_eq_zero hq0
  rw [hz] at v
  omega

theorem dead_primes_lt_150 {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 19 * ∏ p ∈ P, p)
    (hnoF : ∀ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, ∀ r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), ¬ r ∣ q + 1) :
    ∀ p ∈ ({19, 29, 37, 41, 43, 59, 61, 73, 79, 83, 89, 97, 103, 109, 113, 137, 139, 149} : Finset ℕ), p ∉ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h19 : 19 ∉ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} := fun h => hnoF 19 h 5 (by simp) (by norm_num)
  have h37 : 37 ∉ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} := fun h =>
    h19 (Finset.mem_sdiff.mpr ⟨S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 (Finset.mem_sdiff.mp h).1 (by norm_num), by decide⟩)
  intro p hp hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h19 hmem
  · exact hnoF 29 hmem 5 (by simp) (by norm_num)
  · exact h37 hmem
  · exact hnoF 41 hmem 7 (by simp) (by norm_num)
  · exact hnoF 43 hmem 11 (by simp) (by norm_num)
  · exact hnoF 59 hmem 5 (by simp) (by norm_num)
  · exact hnoF 61 hmem 31 (by simp) (by norm_num)
  · exact h37 (Finset.mem_sdiff.mpr ⟨S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 (Finset.mem_sdiff.mp hmem).1 (by norm_num), by decide⟩)
  · exact hnoF 79 hmem 5 (by simp) (by norm_num)
  · exact hnoF 83 hmem 7 (by simp) (by norm_num)
  · exact hnoF 89 hmem 5 (by simp) (by norm_num)
  · exact hnoF 97 hmem 7 (by simp) (by norm_num)
  · exact hnoF 103 hmem 13 (by simp) (by norm_num)
  · exact hnoF 109 hmem 5 (by simp) (by norm_num)
  · exact h19 (Finset.mem_sdiff.mpr ⟨S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 (Finset.mem_sdiff.mp hmem).1 (by norm_num), by decide⟩)
  · exact hnoF 137 hmem 23 (by simp) (by norm_num)
  · exact hnoF 139 hmem 5 (by simp) (by norm_num)
  · exact hnoF 149 hmem 5 (by simp) (by norm_num)

theorem classify_primes_lt_150 {p : ℕ} {P : Finset ℕ}
    (hdead : ∀ r ∈ ({19, 29, 37, 41, 43, 59, 61, 73, 79, 83, 89, 97, 103, 109, 113, 137, 139, 149} : Finset ℕ), r ∉ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917})
    (hp : p.Prime) (hlt : p < 150) (hmem : p = 2 ∨ p = 3 ∨ p ∈ P) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ) := by
  have hall : ∀ q < 150, q.Prime →
      q ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ) ∨
      q ∈ ({19, 29, 37, 41, 43, 59, 61, 73, 79, 83, 89, 97, 103, 109, 113, 137, 139, 149} : Finset ℕ) := by
    decide +kernel
  rcases hall p hlt hp with hgood | hbad
  · exact hgood
  · rcases hmem with rfl | rfl | hpP
    · simp at hbad
    · simp at hbad
    · have hpF : p ∉ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
        intro hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf hbad
        omega
      exact absurd (Finset.mem_sdiff.mpr ⟨hpP, hpF⟩) (hdead p hbad)

theorem odd_mul_of_odd_dvd {a d : ℕ} (ha2 : a % 2 = 1) (hd0 : 0 < d) (hdd : d ∣ a) :
    a % (2 * d) = d := by
  obtain ⟨k, hk⟩ := hdd
  have hk2 : k % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [hk, Nat.mul_mod, h0] at ha2; simp at ha2
    · exact h1
  obtain ⟨s, hs⟩ : ∃ s, k = 2 * s + 1 := ⟨k / 2, by omega⟩
  rw [hk, hs, show d * (2 * s + 1) = (2 * d) * s + d from by ring, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem odd_a_restrictions {a : ℕ} (ha2 : a % 2 = 1) (ha262 : 262 ≤ a)
    (hsieve : ∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) → a % (2 * d) ≠ d) :
    ¬ 9 ∣ a ∧
      (∀ q : ℕ, q.Prime → q ∣ a → q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) ∧
      269 ≤ a ∧
      (3 ∣ a → 807 ≤ a) := by
  have hno9 : ¬ 9 ∣ a := fun h9 =>
    hsieve 9 (by norm_num) (by norm_num) (by decide) (odd_mul_of_odd_dvd ha2 (by norm_num) h9)
  have hq_cls : ∀ q : ℕ, q.Prime → q ∣ a → q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q := by
    intro q hqp hqd
    by_cases hle : q ≤ 400
    · left
      have h2 := hqp.two_le
      have hne2 : q ≠ 2 := by
        rintro rfl
        have : a % 2 = 0 := Nat.mod_eq_zero_of_dvd hqd
        omega
      have hne4 : q ≠ 4 := by
        rintro rfl
        norm_num at hqp
      have hne292 : q ≠ 292 := by
        rintro rfl
        norm_num at hqp
      by_contra hnot
      refine hsieve q (by omega) hle ?_ (odd_mul_of_odd_dvd ha2 hqp.pos hqd)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot ⊢
      omega
    · exact Or.inr (by omega)
  have h3_807 : 3 ∣ a → 807 ≤ a := by
    intro h3d
    have hu_eq : a = 3 * (a / 3) := by omega
    have hu_gt1 : a / 3 ≠ 1 := by omega
    have hmf_p : (a / 3).minFac.Prime := Nat.minFac_prime hu_gt1
    have hmf_d : (a / 3).minFac ∣ a / 3 := Nat.minFac_dvd (a / 3)
    have hmf_a : (a / 3).minFac ∣ a := by
      obtain ⟨k, hk⟩ := hmf_d
      exact ⟨3 * k, by linarith⟩
    have hmf_ne3 : (a / 3).minFac ≠ 3 := by
      intro heq
      have h3u : 3 ∣ a / 3 := by rwa [heq] at hmf_d
      exact hno9 ⟨(a / 3) / 3, by omega⟩
    have hmf_269 : 269 ≤ (a / 3).minFac := by
      rcases hq_cls _ hmf_p hmf_a with hmem | hge
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega
      · omega
    have hu269 : 269 ≤ a / 3 := hmf_269.trans (Nat.le_of_dvd (by omega) hmf_d)
    omega
  have ha269 : 269 ≤ a := by
    by_cases h3d : 3 ∣ a
    · have := h3_807 h3d; omega
    · have ha1 : a ≠ 1 := by omega
      have hmf_p : a.minFac.Prime := Nat.minFac_prime ha1
      have hmf_d : a.minFac ∣ a := Nat.minFac_dvd a
      have hmf_ne3 : a.minFac ≠ 3 := fun e => h3d (e ▸ hmf_d)
      have hmf_269 : 269 ≤ a.minFac := by
        rcases hq_cls _ hmf_p hmf_d with hmem | hge
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          omega
        · omega
      exact hmf_269.trans (Nat.le_of_dvd (by omega) hmf_d)
  exact ⟨hno9, hq_cls, ha269, h3_807⟩

-- Section 2. Pure-Nat abundancy kills on Q = P \ F10.

theorem abundancy_kill {a : ℕ} {Q S : Finset ℕ} (hQ : ∀ q ∈ Q, 0 < q)
    (E : (2 ^ a + 1) * 8388608 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 4782969 * ∏ q ∈ Q, q)
    (hS : S ⊆ Q)
    (hab : 2 * 4782969 * ∏ q ∈ S, q ≤ 8388608 * ∏ q ∈ S, (q + 1)) : False := by
  rw [← Finset.prod_sdiff (f := fun q => q + 1) hS,
      ← Finset.prod_sdiff (f := fun q => q) hS] at E
  have hrem_pos : 0 < ∏ q ∈ Q \ S, q :=
    Finset.prod_pos fun q hq => hQ q (Finset.mem_sdiff.mp hq).1
  have hrem_le : ∏ q ∈ Q \ S, q ≤ ∏ q ∈ Q \ S, (q + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have hS_pos : 0 < 2 * 4782969 * ∏ q ∈ S, q :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos fun q hq => hQ q (hS hq))
  have h1 : (2 * 4782969 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q ≤
      (8388608 * ∏ q ∈ S, (q + 1)) * ∏ q ∈ Q \ S, (q + 1) := Nat.mul_le_mul hab hrem_le
  have h2 : 2 ^ a * ((2 * 4782969 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q) <
      (2 ^ a + 1) * ((8388608 * ∏ q ∈ S, (q + 1)) * ∏ q ∈ Q \ S, (q + 1)) := by
    calc 2 ^ a * ((2 * 4782969 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q)
        < (2 ^ a + 1) * ((2 * 4782969 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q) := by
          nlinarith [Nat.mul_pos hS_pos hrem_pos]
      _ ≤ (2 ^ a + 1) * ((8388608 * ∏ q ∈ S, (q + 1)) * ∏ q ∈ Q \ S, (q + 1)) :=
          Nat.mul_le_mul_left _ h1
  have hE : (2 ^ a + 1) * ((8388608 * ∏ q ∈ S, (q + 1)) * ∏ q ∈ Q \ S, (q + 1)) =
      2 ^ a * ((2 * 4782969 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q) := by
    rw [pow_succ] at E
    linarith
  omega

theorem core6_kills_le_302 {a q : ℕ} {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * 8388608 * ∏ r ∈ Q, (r + 1) = 2 ^ (a + 1) * 4782969 * ∏ r ∈ Q, r)
    (hcore : ({17, 47, 53, 71, 107, 127} : Finset ℕ) ⊆ Q)
    (hqQ : q ∈ Q) (hq_not : q ∉ ({17, 47, 53, 71, 107, 127} : Finset ℕ)) (_hq302 : q ≤ 302) :
    False := by
  refine abundancy_kill (fun r hr => (hQ r hr).1.pos) E (Finset.insert_subset hqQ hcore) ?_
  rw [Finset.prod_insert hq_not, Finset.prod_insert hq_not]
  have hp1 : (∏ r ∈ ({17, 47, 53, 71, 107, 127} : Finset ℕ), r) = 40857190193 := by decide
  have hp2 : (∏ r ∈ ({17, 47, 53, 71, 107, 127} : Finset ℕ), (r + 1)) = 46438023168 := by decide
  rw [hp1, hp2]
  omega

-- Section 3. Global inline path-weight existence and excess-ratio leaf contradiction on Q = P \ F10.

set_option maxHeartbeats 2000000 in
theorem exists_path_weight :
    ∃ w : ℕ → ℚ,
      w 3 = 1 ∧ w 7 = 1 ∧ w 31 = 1 ∧ w 127 = 108 / 107 ∧
      w 17 = 5184 / 4811 ∧ w 47 = 192 / 187 ∧ w 53 = 2592 / 2525 ∧ w 71 = 54 / 53 ∧
      w 107 = 3888 / 3845 ∧ w 191 = 2304 / 2291 ∧ w 383 = 256 / 255 ∧ w 431 = 288 / 287 ∧
      (∀ p : ℕ, p ∉ ({3, 7, 31, 17, 47, 53, 67, 71, 101, 107, 127, 191, 211, 271, 281, 283, 317, 383, 401, 421, 431, 541, 563, 641, 761} : Finset ℕ) →
        w p = ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 7 → p ≠ 31 →
        1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 7 → p ≠ 31 →
        c ≠ 3 → c ≠ 7 → c ≠ 31 → c ∣ p + 1 →
        (∀ r ∈ ({5, 7, 11, 13, 23, 31} : Finset ℕ), ¬ r ∣ p + 1) →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * w p ≤ w c) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ p : ℕ, w p = if p = 3 then (1 / 1 : ℚ) else if p = 7 then (1 / 1 : ℚ) else if p = 31 then (1 / 1 : ℚ) else if p = 17 then (5184 / 4811 : ℚ) else if p = 47 then (192 / 187 : ℚ) else if p = 53 then (2592 / 2525 : ℚ) else if p = 67 then (288 / 283 : ℚ) else if p = 71 then (54 / 53 : ℚ) else if p = 101 then (1224 / 1211 : ℚ) else if p = 107 then (3888 / 3845 : ℚ) else if p = 127 then (108 / 107 : ℚ) else if p = 191 then (2304 / 2291 : ℚ) else if p = 211 then (2544 / 2525 : ℚ) else if p = 271 then (2176 / 2163 : ℚ) else if p = 281 then (188 / 187 : ℚ) else if p = 283 then (213 / 212 : ℚ) else if p = 317 then (477 / 475 : ℚ) else if p = 383 then (256 / 255 : ℚ) else if p = 401 then (4824 / 4811 : ℚ) else if p = 421 then (2532 / 2525 : ℚ) else if p = 431 then (288 / 287 : ℚ) else if p = 541 then (2168 / 2163 : ℚ) else if p = 563 then (376 / 375 : ℚ) else if p = 641 then (3852 / 3845 : ℚ) else if p = 761 then (3429 / 3424 : ℚ) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) := ⟨_, fun _ => rfl⟩
  have hw_out : ∀ p : ℕ, p ∉ ({3, 7, 31, 17, 47, 53, 67, 71, 101, 107, 127, 191, 211, 271, 281, 283, 317, 383, 401, 421, 431, 541, 563, 641, 761} : Finset ℕ) →
      w p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24⟩ := hp
    rw [hw p]
    simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, if_false]
  have hbounds : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 7 → p ≠ 31 →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp _ hp3 hp7 hp31
    by_cases hmem : p ∈ ({3, 7, 31, 17, 47, 53, 67, 71, 101, 107, 127, 191, 211, 271, 281, 283, 317, 383, 401, 421, 431, 541, 563, 641, 761} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hp3
      · exact absurd rfl hp7
      · exact absurd rfl hp31
      all_goals (rw [hw]; norm_num)
    · rw [hw_out p hmem]
      exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  refine ⟨w, by rw [hw]; norm_num, by rw [hw]; norm_num, by rw [hw]; norm_num, by rw [hw]; norm_num,
    by rw [hw]; norm_num, by rw [hw]; norm_num, by rw [hw]; norm_num, by rw [hw]; norm_num,
    by rw [hw]; norm_num, by rw [hw]; norm_num, by rw [hw]; norm_num, by rw [hw]; norm_num,
    hw_out, hbounds, ?_⟩
  intro p c hp hp2 hp3 hp7 hp31 _hc3 _hc7 _hc31 hd hno hchg
  by_cases hc_mem : c ∈ ({17, 47, 53, 67, 71, 101, 107, 127, 191, 211, 271, 281, 283, 317, 383, 401, 421, 431, 541, 563, 641, 761} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
    rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- c = 17
      by_cases hlarge : 118 ≤ p
      · have hub : w p ≤ ((118 : ℚ) + 1) / ((118 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (17 : ℚ)) * w p ≤ (1 + 1 / (17 : ℚ)) * (((118 : ℚ) + 1) / ((118 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 17 := by rw [hw 17]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 6 := by omega
        interval_cases j
        · have hp_eq : p = 16 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 33 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 50 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 67 := by omega
          subst hp_eq
          rw [hw 67, hw 17]
          norm_num
        · have hp_eq : p = 84 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 101 := by omega
          subst hp_eq
          rw [hw 101, hw 17]
          norm_num
    · -- c = 47
      by_cases hlarge : 375 ≤ p
      · have hub : w p ≤ ((375 : ℚ) + 1) / ((375 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (47 : ℚ)) * w p ≤ (1 + 1 / (47 : ℚ)) * (((375 : ℚ) + 1) / ((375 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 47 := by rw [hw 47]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 7 := by omega
        interval_cases j
        · have hp_eq : p = 46 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 93 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 140 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 187 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 234 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 281 := by omega
          subst hp_eq
          rw [hw 281, hw 47]
          norm_num
        · have hp_eq : p = 328 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 53
      by_cases hlarge : 317 ≤ p
      · have hub : w p ≤ ((317 : ℚ) + 1) / ((317 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (53 : ℚ)) * w p ≤ (1 + 1 / (53 : ℚ)) * (((317 : ℚ) + 1) / ((317 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 53 := by rw [hw 53]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 5 := by omega
        interval_cases j
        · have hp_eq : p = 52 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 105 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 158 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 211 := by omega
          subst hp_eq
          rw [hw 211, hw 53]
          norm_num
        · have hp_eq : p = 264 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 67
      by_cases hlarge : 803 ≤ p
      · have hub : w p ≤ ((803 : ℚ) + 1) / ((803 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (67 : ℚ)) * w p ≤ (1 + 1 / (67 : ℚ)) * (((803 : ℚ) + 1) / ((803 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 67 := by rw [hw 67]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 11 := by omega
        interval_cases j
        · have hp_eq : p = 66 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 133 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 200 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 267 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 334 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 401 := by omega
          subst hp_eq
          rw [hw 401, hw 67]
          norm_num
        · have hp_eq : p = 468 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 535 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 602 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 669 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 736 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 71
      by_cases hlarge : 425 ≤ p
      · have hub : w p ≤ ((425 : ℚ) + 1) / ((425 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (71 : ℚ)) * w p ≤ (1 + 1 / (71 : ℚ)) * (((425 : ℚ) + 1) / ((425 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 71 := by rw [hw 71]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 5 := by omega
        interval_cases j
        · have hp_eq : p = 70 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 141 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 212 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 283 := by omega
          subst hp_eq
          rw [hw 283, hw 71]
          norm_num
        · have hp_eq : p = 354 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 101
      by_cases hlarge : 2423 ≤ p
      · have hub : w p ≤ ((2423 : ℚ) + 1) / ((2423 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (101 : ℚ)) * w p ≤ (1 + 1 / (101 : ℚ)) * (((2423 : ℚ) + 1) / ((2423 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 101 := by rw [hw 101]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 23 := by omega
        interval_cases j
        · have hp_eq : p = 100 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 201 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 302 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 403 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 504 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 605 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 706 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 807 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 908 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1009 := by omega
          subst hp_eq
          exact absurd (by norm_num : 5 ∣ 1009 + 1) (hno 5 (by simp))
        · have hp_eq : p = 1110 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1211 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1312 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1413 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1514 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1615 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1716 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1817 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1918 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2019 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2120 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2221 := by omega
          subst hp_eq
          exact absurd (by norm_num : 11 ∣ 2221 + 1) (hno 11 (by simp))
        · have hp_eq : p = 2322 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 107
      by_cases hlarge : 1176 ≤ p
      · have hub : w p ≤ ((1176 : ℚ) + 1) / ((1176 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (107 : ℚ)) * w p ≤ (1 + 1 / (107 : ℚ)) * (((1176 : ℚ) + 1) / ((1176 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 107 := by rw [hw 107]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 10 := by omega
        interval_cases j
        · have hp_eq : p = 106 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 213 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 320 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 427 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 534 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 641 := by omega
          subst hp_eq
          rw [hw 641, hw 107]
          norm_num
        · have hp_eq : p = 748 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 855 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 962 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1069 := by omega
          subst hp_eq
          exact absurd (by norm_num : 5 ∣ 1069 + 1) (hno 5 (by simp))
    · -- c = 127
      by_cases hlarge : 1396 ≤ p
      · have hub : w p ≤ ((1396 : ℚ) + 1) / ((1396 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (127 : ℚ)) * w p ≤ (1 + 1 / (127 : ℚ)) * (((1396 : ℚ) + 1) / ((1396 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 127 := by rw [hw 127]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 10 := by omega
        interval_cases j
        · have hp_eq : p = 126 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 253 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 380 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 507 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 634 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 761 := by omega
          subst hp_eq
          rw [hw 761, hw 127]
          norm_num
        · have hp_eq : p = 888 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1015 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1142 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1269 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 191
      by_cases hlarge : 4583 ≤ p
      · have hub : w p ≤ ((4583 : ℚ) + 1) / ((4583 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (191 : ℚ)) * w p ≤ (1 + 1 / (191 : ℚ)) * (((4583 : ℚ) + 1) / ((4583 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 191 := by rw [hw 191]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 23 := by omega
        interval_cases j
        · have hp_eq : p = 190 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 381 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 572 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 763 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 954 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1145 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1336 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1527 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1718 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1909 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2100 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2291 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2482 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2673 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2864 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3055 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3246 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3437 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3628 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3819 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4010 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4201 := by omega
          subst hp_eq
          exact absurd (by norm_num : 11 ∣ 4201 + 1) (hno 11 (by simp))
        · have hp_eq : p = 4392 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 211
      by_cases hlarge : 843 ≤ p
      · have hub : w p ≤ ((843 : ℚ) + 1) / ((843 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (211 : ℚ)) * w p ≤ (1 + 1 / (211 : ℚ)) * (((843 : ℚ) + 1) / ((843 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 211 := by rw [hw 211]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 3 := by omega
        interval_cases j
        · have hp_eq : p = 210 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 421 := by omega
          subst hp_eq
          rw [hw 421, hw 211]
          norm_num
        · have hp_eq : p = 632 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 271
      by_cases hlarge : 1083 ≤ p
      · have hub : w p ≤ ((1083 : ℚ) + 1) / ((1083 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (271 : ℚ)) * w p ≤ (1 + 1 / (271 : ℚ)) * (((1083 : ℚ) + 1) / ((1083 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 271 := by rw [hw 271]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 3 := by omega
        interval_cases j
        · have hp_eq : p = 270 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 541 := by omega
          subst hp_eq
          rw [hw 541, hw 271]
          norm_num
        · have hp_eq : p = 812 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 281
      by_cases hlarge : 1123 ≤ p
      · have hub : w p ≤ ((1123 : ℚ) + 1) / ((1123 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (281 : ℚ)) * w p ≤ (1 + 1 / (281 : ℚ)) * (((1123 : ℚ) + 1) / ((1123 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 281 := by rw [hw 281]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 3 := by omega
        interval_cases j
        · have hp_eq : p = 280 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 561 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 842 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 283
      by_cases hlarge : 1697 ≤ p
      · have hub : w p ≤ ((1697 : ℚ) + 1) / ((1697 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (283 : ℚ)) * w p ≤ (1 + 1 / (283 : ℚ)) * (((1697 : ℚ) + 1) / ((1697 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 283 := by rw [hw 283]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 5 := by omega
        interval_cases j
        · have hp_eq : p = 282 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 565 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 848 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1131 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1414 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 317
      by_cases hlarge : 1901 ≤ p
      · have hub : w p ≤ ((1901 : ℚ) + 1) / ((1901 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (317 : ℚ)) * w p ≤ (1 + 1 / (317 : ℚ)) * (((1901 : ℚ) + 1) / ((1901 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 317 := by rw [hw 317]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 5 := by omega
        interval_cases j
        · have hp_eq : p = 316 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 633 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 950 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1267 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1584 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 383
      by_cases hlarge : 1531 ≤ p
      · have hub : w p ≤ ((1531 : ℚ) + 1) / ((1531 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (383 : ℚ)) * w p ≤ (1 + 1 / (383 : ℚ)) * (((1531 : ℚ) + 1) / ((1531 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 383 := by rw [hw 383]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 3 := by omega
        interval_cases j
        · have hp_eq : p = 382 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 765 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1148 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 401
      by_cases hlarge : 9623 ≤ p
      · have hub : w p ≤ ((9623 : ℚ) + 1) / ((9623 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (401 : ℚ)) * w p ≤ (1 + 1 / (401 : ℚ)) * (((9623 : ℚ) + 1) / ((9623 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 401 := by rw [hw 401]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 23 := by omega
        interval_cases j
        · have hp_eq : p = 400 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 801 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1202 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1603 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2004 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2405 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2806 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3207 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3608 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4009 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4410 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4811 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 5212 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 5613 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 6014 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 6415 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 6816 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 7217 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 7618 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 8019 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 8420 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 8821 := by omega
          subst hp_eq
          exact absurd (by norm_num : 11 ∣ 8821 + 1) (hno 11 (by simp))
        · have hp_eq : p = 9222 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 421
      by_cases hlarge : 5051 ≤ p
      · have hub : w p ≤ ((5051 : ℚ) + 1) / ((5051 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (421 : ℚ)) * w p ≤ (1 + 1 / (421 : ℚ)) * (((5051 : ℚ) + 1) / ((5051 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 421 := by rw [hw 421]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 11 := by omega
        interval_cases j
        · have hp_eq : p = 420 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 841 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1262 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1683 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2104 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2525 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2946 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3367 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3788 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4209 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4630 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 431
      by_cases hlarge : 1723 ≤ p
      · have hub : w p ≤ ((1723 : ℚ) + 1) / ((1723 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (431 : ℚ)) * w p ≤ (1 + 1 / (431 : ℚ)) * (((1723 : ℚ) + 1) / ((1723 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 431 := by rw [hw 431]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 3 := by omega
        interval_cases j
        · have hp_eq : p = 430 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 861 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1292 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 541
      by_cases hlarge : 4327 ≤ p
      · have hub : w p ≤ ((4327 : ℚ) + 1) / ((4327 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (541 : ℚ)) * w p ≤ (1 + 1 / (541 : ℚ)) * (((4327 : ℚ) + 1) / ((4327 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 541 := by rw [hw 541]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 7 := by omega
        interval_cases j
        · have hp_eq : p = 540 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1081 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1622 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2163 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2704 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3245 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3786 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 563
      by_cases hlarge : 2251 ≤ p
      · have hub : w p ≤ ((2251 : ℚ) + 1) / ((2251 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (563 : ℚ)) * w p ≤ (1 + 1 / (563 : ℚ)) * (((2251 : ℚ) + 1) / ((2251 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 563 := by rw [hw 563]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 3 := by omega
        interval_cases j
        · have hp_eq : p = 562 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1125 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1688 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 641
      by_cases hlarge : 7691 ≤ p
      · have hub : w p ≤ ((7691 : ℚ) + 1) / ((7691 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (641 : ℚ)) * w p ≤ (1 + 1 / (641 : ℚ)) * (((7691 : ℚ) + 1) / ((7691 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 641 := by rw [hw 641]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 11 := by omega
        interval_cases j
        · have hp_eq : p = 640 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1281 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1922 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2563 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3204 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3845 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4486 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 5127 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 5768 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 6409 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 7050 := by omega
          subst hp_eq
          norm_num at hp
    · -- c = 761
      by_cases hlarge : 13697 ≤ p
      · have hub : w p ≤ ((13697 : ℚ) + 1) / ((13697 : ℚ) - 1) := (hbounds p hp hp2 hp3 hp7 hp31).2.trans (standard_decreasing (by norm_num) hlarge)
        calc (1 + 1 / (761 : ℚ)) * w p ≤ (1 + 1 / (761 : ℚ)) * (((13697 : ℚ) + 1) / ((13697 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ ≤ w 761 := by rw [hw 761]; norm_num
      · obtain ⟨j, hj⟩ := hd
        have hj1 : 1 ≤ j := by omega
        have hjhi : j ≤ 17 := by omega
        interval_cases j
        · have hp_eq : p = 760 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 1521 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 2282 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3043 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 3804 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 4565 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 5326 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 6087 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 6848 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 7609 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 8370 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 9131 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 9892 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 10653 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 11414 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 12175 := by omega
          subst hp_eq
          norm_num at hp
        · have hp_eq : p = 12936 := by omega
          subst hp_eq
          norm_num at hp
  · exfalso
    apply hchg
    apply hw_out c
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem ⊢
    tauto

set_option maxHeartbeats 1500000 in
theorem small_leaves_2300 {q : ℕ} (_hq2300 : q ≤ 2300) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqF : q ∉ ({5, 11, 23} : Finset ℕ)) (h3 : 3 ∣ q + 1)
    (honly3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    q ∈ ({17, 47, 53, 71, 107, 191, 383, 431, 647, 863, 971, 1151} : Finset ℕ) := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 3) (by omega : q + 1 ≠ 0) honly3
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · have hodd : Odd q := hq.odd_of_ne_two hq2
      have h3odd : Odd (3 ^ j) := Odd.pow (by decide)
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := h3odd
      omega
    · omega
  have hj1 : 1 ≤ j := by
    rcases j with _ | j
    · simp only [pow_zero, mul_one] at hkj
      rw [hkj] at h3
      exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by decide)
    · omega
  have h2le : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hj6 : j ≤ 6 := by
    by_contra! hgt
    have h3pow : 3 ^ 7 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hgt
    have : 2 * 3 ^ 7 ≤ 2 ^ k * 3 ^ j := Nat.mul_le_mul h2le h3pow
    omega
  interval_cases j
  · have hkhi : k ≤ 9 := by
      by_contra! hgt
      have hpow : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    interval_cases k
    · have hq_eq : q = 5 := by omega
      subst hq_eq
      exact absurd (by simp) hqF
    · have hq_eq : q = 11 := by omega
      subst hq_eq
      exact absurd (by simp) hqF
    · have hq_eq : q = 23 := by omega
      subst hq_eq
      exact absurd (by simp) hqF
    · have hq_eq : q = 47 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 95 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 191 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 383 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 767 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 1535 := by omega
      subst hq_eq
      norm_num at hq
  · have hkhi : k ≤ 7 := by
      by_contra! hgt
      have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    interval_cases k
    · have hq_eq : q = 17 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 35 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 71 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 143 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 287 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 575 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 1151 := by omega
      subst hq_eq
      simp
  · have hkhi : k ≤ 6 := by
      by_contra! hgt
      have hpow : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    interval_cases k
    · have hq_eq : q = 53 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 107 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 215 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 431 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 863 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 1727 := by omega
      subst hq_eq
      norm_num at hq
  · have hkhi : k ≤ 4 := by
      by_contra! hgt
      have hpow : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    interval_cases k
    · have hq_eq : q = 161 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 323 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 647 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 1295 := by omega
      subst hq_eq
      norm_num at hq
  · have hkhi : k ≤ 3 := by
      by_contra! hgt
      have hpow : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    interval_cases k
    · have hq_eq : q = 485 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 971 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 1943 := by omega
      subst hq_eq
      norm_num at hq
  · have hkhi : k ≤ 1 := by
      by_contra! hgt
      have hpow : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    interval_cases k
    · have hq_eq : q = 1457 := by omega
      subst hq_eq
      norm_num at hq

set_option maxHeartbeats 1500000 in
theorem stripped_clause_kill {a : ℕ} {Q out_set : Finset ℕ} (ha : 20 ≤ a) (ha2 : a % 2 = 1)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ))
    (hnoF : ∀ q ∈ Q, ∀ r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), ¬ r ∣ q + 1)
    (hdisj : ∀ x ∈ out_set, x ∉ Q)
    (E : (2 ^ a + 1) * 8388608 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 4782969 * ∏ q ∈ Q, q)
    (hub_lt :
      ((1048577 / 1048576 : ℚ) * (8388608 / 4782969 : ℚ)) *
        ((∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set,
            (if q = 17 then (6855840000 / 6373617611 : ℚ) else if q = 47 then (220800 / 215237 : ℚ) else if q = 53 then (157684320000 / 154009441051 : ℚ) else if q = 71 then (71415000 / 70214453 : ℚ) else if q = 107 then (1182632400000 / 1172606536319 : ℚ) else if q = 191 then (2649600 / 2636941 : ℚ) else if q = 383 then (58880 / 58701 : ℚ) else if q = 431 then (438012000000 / 437630787937 : ℚ) else (1 : ℚ))) *
          (1151 / 1150 : ℚ) ^ 13) *
        ((if 127 ∈ out_set then (1 : ℚ) else (108 / 107 : ℚ)) * (2048 / 2047 : ℚ)) < 2) :
    False := by
  classical
  obtain ⟨w, hw3, hw7, hw31, hw127, hw17, hw47, hw53, hw71, hw107, hw191, hw383, hw431,
    hw_out, hbounds, hstep⟩ := exists_path_weight
  have hK : ∀ c : ℕ, c.Prime → c ∣ 4782969 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    rw [show (4782969 : ℕ) = 3 ^ 14 from by norm_num] at hd
    have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [this]
  have hQ_not731 : ∀ q ∈ Q, q ≠ 7 ∧ q ≠ 31 := fun q hq => by
    have h := (hQ q hq).2.2.2
    exact ⟨fun e => h (by subst e; simp), fun e => h (by subst e; simp)⟩
  have hbQ : ∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp =>
    hbounds p (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1 (hQ_not731 p hp).1 (hQ_not731 p hp).2
  obtain ⟨L, hLQ, hleaf, hmain⟩ := master_gen (N := {3})
    (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) hK (by norm_num) E w hbQ
    (fun p hp c hc hd _ hchg => by
      refine hstep p c (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1 (hQ_not731 p hp).1
        (hQ_not731 p hp).2 (hQ c hc).2.2.1 (hQ_not731 c hc).1 (hQ_not731 c hc).2 hd ?_ hchg
      intro r hr
      refine hnoF p hp r ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
      omega)
  have honly3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := fun q hq c hc hc2 hcd =>
    Finset.mem_singleton.mp (hleaf q hq c hc hc2 hcd)
  let T := L.filter (fun q => 3 ∣ q + 1)
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hsplit : (∏ q ∈ T, w q) * (∏ q ∈ M, w q) = ∏ q ∈ L, w q :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hm_pow : ∀ q ∈ M, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    obtain ⟨hqL, hn3⟩ := Finset.mem_filter.mp hq
    exact two_pow_of_no_odd_prime fun c hc hc2 hcd => hn3 ((honly3 q hqL c hc hc2 hcd) ▸ hcd)
  have hmers : ∏ q ∈ M, w q ≤
      (if 127 ∈ out_set then (1 : ℚ) else (108 / 107 : ℚ)) * (2048 / 2047 : ℚ) := by
    by_cases h127 : 127 ∈ out_set
    · simp only [h127, if_true]
      let w' : ℕ → ℚ := fun q => if q = 127 then 1 else w q
      have hMw : ∏ q ∈ M, w q = ∏ q ∈ M, w' q := Finset.prod_congr rfl fun q hq => by
        have hqQ : q ∈ Q := hLQ (Finset.mem_filter.mp hq).1
        have hne : q ≠ 127 := fun e => hdisj 127 h127 (e ▸ hqQ)
        simp [w', hne]
      rw [hMw]
      have mb := mersenne_bound w' M
        (fun q hq => (hQ q (hLQ (Finset.mem_filter.mp hq).1)).1) hm_pow
        (fun q hq => by
          have hqQ := hLQ (Finset.mem_filter.mp hq).1
          have hne : q ≠ 127 := fun e => hdisj 127 h127 (e ▸ hqQ)
          simp only [w', hne, if_false]
          have hpos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
          exact ⟨lt_of_lt_of_le (by linarith) (hbQ q hqQ).1, (hbQ q hqQ).2⟩)
        (by simp only [w']; norm_num [hw3, hw7, hw31])
      have hw'prod : w' 3 * w' 7 * w' 31 * w' 127 * (2048 / 2047) = 1 * (2048 / 2047) := by
        simp only [w']; norm_num [hw3, hw7, hw31]
      rw [hw'prod] at mb
      exact mb
    · simp only [h127, if_false]
      have mb := mersenne_bound w M
        (fun q hq => (hQ q (hLQ (Finset.mem_filter.mp hq).1)).1) hm_pow
        (fun q hq => by
          have hqQ := hLQ (Finset.mem_filter.mp hq).1
          have hpos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
          exact ⟨lt_of_lt_of_le (by linarith) (hbQ q hqQ).1, (hbQ q hqQ).2⟩)
        (by norm_num [hw3, hw7, hw31, hw127])
      exact mb.trans (by norm_num [hw3, hw7, hw31, hw127])
  let ex : ℕ → ℚ := fun q => if q = 17 then (6855840000 / 6373617611 : ℚ) else if q = 47 then (220800 / 215237 : ℚ) else if q = 53 then (157684320000 / 154009441051 : ℚ) else if q = 71 then (71415000 / 70214453 : ℚ) else if q = 107 then (1182632400000 / 1172606536319 : ℚ) else if q = 191 then (2649600 / 2636941 : ℚ) else if q = 383 then (58880 / 58701 : ℚ) else if q = 431 then (438012000000 / 437630787937 : ℚ) else (1 : ℚ)
  have hex_one : ∀ q : ℕ, q ∉ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) → ex q = 1 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := hq
    simp only [ex, n0, n1, n2, n3, n4, n5, n6, n7, if_false]
  have hex_ge_one : ∀ q : ℕ, 1 ≤ ex q := by
    intro q
    by_cases hq : q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [ex]; norm_num)
    · rw [hex_one q hq]
  have hTq_bound : ∀ q ∈ T, w q ≤ ex q * (1151 / 1150 : ℚ) ^ ((q + 1).factorization 3) := by
    intro q hq
    obtain ⟨hqL, h3q⟩ := Finset.mem_filter.mp hq
    have hqQ := hLQ hqL
    by_cases hle : q ≤ 2300
    · have hmem12 := small_leaves_2300 hle (hQ q hqQ).1 (hQ q hqQ).2.1
        (fun hf => (hQ q hqQ).2.2.2 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢; omega))
        h3q (honly3 q hqL)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem12
      rcases hmem12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hf : Nat.factorization (17 + 1) 3 = 2 := factorization_three_eq 2 (by norm_num) (by norm_num) (by norm_num)
        rw [hw17, hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (47 + 1) 3 = 1 := factorization_three_eq 16 (by norm_num) (by norm_num) (by norm_num)
        rw [hw47, hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (53 + 1) 3 = 3 := factorization_three_eq 2 (by norm_num) (by norm_num) (by norm_num)
        rw [hw53, hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (71 + 1) 3 = 2 := factorization_three_eq 8 (by norm_num) (by norm_num) (by norm_num)
        rw [hw71, hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (107 + 1) 3 = 3 := factorization_three_eq 4 (by norm_num) (by norm_num) (by norm_num)
        rw [hw107, hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (191 + 1) 3 = 1 := factorization_three_eq 64 (by norm_num) (by norm_num) (by norm_num)
        rw [hw191, hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (383 + 1) 3 = 1 := factorization_three_eq 128 (by norm_num) (by norm_num) (by norm_num)
        rw [hw383, hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (431 + 1) 3 = 3 := factorization_three_eq 16 (by norm_num) (by norm_num) (by norm_num)
        rw [hw431, hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (647 + 1) 3 = 4 := factorization_three_eq 8 (by norm_num) (by norm_num) (by norm_num)
        rw [hw_out 647 (by decide), hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (863 + 1) 3 = 3 := factorization_three_eq 32 (by norm_num) (by norm_num) (by norm_num)
        rw [hw_out 863 (by decide), hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (971 + 1) 3 = 5 := factorization_three_eq 4 (by norm_num) (by norm_num) (by norm_num)
        rw [hw_out 971 (by decide), hf]; simp only [ex]; norm_num
      · have hf : Nat.factorization (1151 + 1) 3 = 2 := factorization_three_eq 128 (by norm_num) (by norm_num) (by norm_num)
        rw [hw_out 1151 (by decide), hf]; simp only [ex]; norm_num
    · have hgt : 2301 ≤ q := by omega
      have hex1 : ex q = 1 := hex_one q (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      have hf1 : 1 ≤ (q + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by omega) h3q
      have hq_rat : (2301 : ℚ) ≤ q := by exact_mod_cast hgt
      have hw_hi : w q ≤ 1151 / 1150 :=
        (hbQ q hqQ).2.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
      have hpow_ge : (1151 / 1150 : ℚ) ≤ (1151 / 1150 : ℚ) ^ ((q + 1).factorization 3) := by
        calc (1151 / 1150 : ℚ) = (1151 / 1150 : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (1151 / 1150 : ℚ) ^ ((q + 1).factorization 3) := pow_le_pow_right₀ (by norm_num) hf1
      rw [hex1, one_mul]
      exact hw_hi.trans hpow_ge
  have hT_sub : T ⊆ Q := (Finset.filter_subset _ _).trans hLQ
  have hT_cost : ∑ q ∈ T, (q + 1).factorization 3 ≤ 13 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun _ _ _ => Nat.zero_le _)).trans
      (stripped_three_budget_odd ha2 (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2.1⟩) E)
  have hex_prod : ∏ q ∈ T, ex q ≤ ∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set, ex q := by
    let S8 := ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set
    have heq_filt : ∏ q ∈ T.filter (fun q => q ∈ S8), ex q = ∏ q ∈ T, ex q := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro q hqT hnot
      rw [Finset.mem_filter, not_and] at hnot
      have hnotin : q ∉ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) := by
        intro hmem8
        exact hnot hqT (Finset.mem_sdiff.mpr ⟨hmem8, fun hout => hdisj q hout (hT_sub hqT)⟩)
      exact hex_one q hnotin
    rw [← heq_filt]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q _ => by linarith [hex_ge_one q])
      (fun q _ _ => hex_ge_one q)
  have hT_prod : ∏ q ∈ T, w q ≤
      (∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set, ex q) * (1151 / 1150 : ℚ) ^ 13 := by
    calc ∏ q ∈ T, w q
        ≤ ∏ q ∈ T, (ex q * (1151 / 1150 : ℚ) ^ ((q + 1).factorization 3)) :=
          Finset.prod_le_prod (fun q hq => (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hbQ q (hT_sub hq)).1) hTq_bound
      _ = (∏ q ∈ T, ex q) * (∏ q ∈ T, (1151 / 1150 : ℚ) ^ ((q + 1).factorization 3)) := Finset.prod_mul_distrib
      _ = (∏ q ∈ T, ex q) * (1151 / 1150 : ℚ) ^ (∑ q ∈ T, (q + 1).factorization 3) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ (∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set, ex q) * (1151 / 1150 : ℚ) ^ 13 := by
          exact mul_le_mul hex_prod (pow_le_pow_right₀ (by norm_num) hT_cost) (by positivity)
            (Finset.prod_nonneg fun q _ => by linarith [hex_ge_one q])
  have ha_pow : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ha_fac : 1 + 1 / (2 : ℚ) ^ a ≤ 1048577 / 1048576 := by
    have h1 : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) ha_pow
    norm_num at h1 ⊢
    linarith
  have hT_nonneg : 0 ≤ ∏ q ∈ T, w q := Finset.prod_nonneg fun q hq =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hbQ q (hT_sub hq)).1
  have hM_nonneg : 0 ≤ ∏ q ∈ M, w q := Finset.prod_nonneg fun q hq =>
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hbQ q (hLQ (Finset.mem_filter.mp hq).1)).1
  rw [← hsplit] at hmain
  have hLM : (∏ q ∈ T, w q) * (∏ q ∈ M, w q) ≤
      ((∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set, ex q) * (1151 / 1150 : ℚ) ^ 13) *
      ((if 127 ∈ out_set then (1 : ℚ) else (108 / 107 : ℚ)) * (2048 / 2047 : ℚ)) :=
    mul_le_mul hT_prod hmers hM_nonneg
      (mul_nonneg (Finset.prod_nonneg fun q _ => by linarith [hex_ge_one q]) (by positivity))
  have hcoef : (1 + 1 / (2 : ℚ) ^ a) * ((8388608 : ℕ) / (4782969 : ℕ)) ≤
      (1048577 / 1048576 : ℚ) * (8388608 / 4782969 : ℚ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right ha_fac (by norm_num)
  have htot : (2 : ℚ) ≤
      ((1048577 / 1048576 : ℚ) * (8388608 / 4782969 : ℚ)) *
        ((∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set, ex q) * (1151 / 1150 : ℚ) ^ 13) *
        ((if 127 ∈ out_set then (1 : ℚ) else (108 / 107 : ℚ)) * (2048 / 2047 : ℚ)) := by
    have hmul := mul_le_mul hcoef hLM (mul_nonneg hT_nonneg hM_nonneg) (by norm_num)
    linarith [hmain, show ((1048577 / 1048576 : ℚ) * (8388608 / 4782969 : ℚ)) *
      (((∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set, ex q) * (1151 / 1150 : ℚ) ^ 13) *
      ((if 127 ∈ out_set then (1 : ℚ) else (108 / 107 : ℚ)) * (2048 / 2047 : ℚ))) =
      ((1048577 / 1048576 : ℚ) * (8388608 / 4782969 : ℚ)) *
        ((∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ out_set, ex q) * (1151 / 1150 : ℚ) ^ 13) *
        ((if 127 ∈ out_set then (1 : ℚ) else (108 / 107 : ℚ)) * (2048 / 2047 : ℚ)) from by ring]
  exact not_lt_of_ge htot hub_lt

set_option maxHeartbeats 1500000 in
theorem six_clauses {a : ℕ} {Q : Finset ℕ} (ha : 20 ≤ a) (ha2 : a % 2 = 1)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ))
    (hnoF : ∀ q ∈ Q, ∀ r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), ¬ r ∣ q + 1)
    (E : (2 ^ a + 1) * 8388608 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 4782969 * ∏ q ∈ Q, q) :
    17 ∈ Q ∧
    (47 ∈ Q ∨ 53 ∈ Q) ∧
    (¬ 47 ∈ Q → 71 ∈ Q ∨ (107 ∈ Q ∧ 127 ∈ Q)) ∧
    (¬ 53 ∈ Q → 71 ∈ Q ∨ (107 ∈ Q ∧ 127 ∈ Q)) := by
  have c17 : 17 ∈ Q := by
    by_contra h17
    refine stripped_clause_kill (out_set := {17}) ha ha2 hQ hnoF
      (fun x hx => by rw [Finset.mem_singleton] at hx; subst hx; exact h17) E ?_
    rw [show ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ {17} = {47, 53, 71, 107, 191, 383, 431} from by decide]
    norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
  have c47_53 : 47 ∈ Q ∨ 53 ∈ Q := by
    by_contra! h
    refine stripped_clause_kill (out_set := {47, 53}) ha ha2 hQ hnoF
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact h.1; exact h.2)
      E ?_
    rw [show ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ {47, 53} = {17, 71, 107, 191, 383, 431} from by decide]
    norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
  have kill_triple : ∀ u v w0 : ℕ, u ∉ Q → v ∉ Q → w0 ∉ Q →
      ((1048577 / 1048576 : ℚ) * (8388608 / 4782969 : ℚ)) *
        ((∏ q ∈ ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ {u, v, w0},
            (if q = 17 then (6855840000 / 6373617611 : ℚ) else if q = 47 then (220800 / 215237 : ℚ) else if q = 53 then (157684320000 / 154009441051 : ℚ) else if q = 71 then (71415000 / 70214453 : ℚ) else if q = 107 then (1182632400000 / 1172606536319 : ℚ) else if q = 191 then (2649600 / 2636941 : ℚ) else if q = 383 then (58880 / 58701 : ℚ) else if q = 431 then (438012000000 / 437630787937 : ℚ) else (1 : ℚ))) *
          (1151 / 1150 : ℚ) ^ 13) *
        ((if 127 ∈ ({u, v, w0} : Finset ℕ) then (1 : ℚ) else (108 / 107 : ℚ)) * (2048 / 2047 : ℚ)) < 2 →
      False := fun u v w0 hu hv hw0 hlt =>
    stripped_clause_kill (out_set := {u, v, w0}) ha ha2 hQ hnoF
      (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      E hlt
  have c47_rest : ¬ 47 ∈ Q → 71 ∈ Q ∨ (107 ∈ Q ∧ 127 ∈ Q) := by
    intro h47
    by_cases h71 : 71 ∈ Q
    · exact Or.inl h71
    · right
      refine ⟨?_, ?_⟩
      · by_contra h107
        refine kill_triple 47 71 107 h47 h71 h107 ?_
        rw [show ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ {47, 71, 107} = {17, 53, 191, 383, 431} from by decide]
        norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
      · by_contra h127
        refine kill_triple 47 71 127 h47 h71 h127 ?_
        rw [show ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ {47, 71, 127} = {17, 53, 107, 191, 383, 431} from by decide]
        norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
  have c53_rest : ¬ 53 ∈ Q → 71 ∈ Q ∨ (107 ∈ Q ∧ 127 ∈ Q) := by
    intro h53
    by_cases h71 : 71 ∈ Q
    · exact Or.inl h71
    · right
      refine ⟨?_, ?_⟩
      · by_contra h107
        refine kill_triple 53 71 107 h53 h71 h107 ?_
        rw [show ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ {53, 71, 107} = {17, 47, 191, 383, 431} from by decide]
        norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
      · by_contra h127
        refine kill_triple 53 71 127 h53 h71 h127 ?_
        rw [show ({17, 47, 53, 71, 107, 191, 383, 431} : Finset ℕ) \ {53, 71, 127} = {17, 47, 107, 191, 383, 431} from by decide]
        norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨c17, c47_53, c47_rest, c53_rest⟩

-- Section 4. Main reduction theorem.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n hn hiff he ha2 ha262 hsieve hcard13 => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) =
    2 ^ (padicValNat 2 n + 1) * 3 ^ 19 * ∏ p ∈ P, p at E
  obtain ⟨hF10_sub, h67_101P, hnoF⟩ := forced_f10_and_saturation hP E
  have Estrip := strip_f10 hF10_sub E
  have hdead := dead_primes_lt_150 hP E hnoF
  obtain ⟨hno9, hq_cls, ha269, h3_807⟩ := odd_a_restrictions ha2 ha262 hsieve
  let Q := P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}
  have hQ_props : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    exact ⟨(hP q hqP).1, (hP q hqP).2,
      fun e => (Finset.mem_filter.mp hqP).2 (by simp [e]), hqF⟩
  have memQ_iff_dvd : ∀ {p : ℕ}, p.Prime → p ∉ ({2, 3, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) →
      (p ∈ Q ↔ p ∣ n) := by
    intro p hp hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨hn2, hn3, hrest⟩ := hnot
    have hnF : p ∉ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact hrest
    constructor
    · intro hpQ
      exact Nat.dvd_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpQ).1).1)
    · intro hpd
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2,
        Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩⟩, by simp [hn3]⟩, hnF⟩
  obtain ⟨h17Q, c47_53, c47_rest, c53_rest⟩ := six_clauses (by omega) ha2 hQ_props hnoF Estrip
  have iff17 : 17 ∈ Q ↔ 17 ∣ n := memQ_iff_dvd (by norm_num) (by decide)
  have iff47 : 47 ∈ Q ↔ 47 ∣ n := memQ_iff_dvd (by norm_num) (by decide)
  have iff53 : 53 ∈ Q ↔ 53 ∣ n := memQ_iff_dvd (by norm_num) (by decide)
  have iff67 : 67 ∈ Q ↔ 67 ∣ n := memQ_iff_dvd (by norm_num) (by decide)
  have iff71 : 71 ∈ Q ↔ 71 ∣ n := memQ_iff_dvd (by norm_num) (by decide)
  have iff101 : 101 ∈ Q ↔ 101 ∣ n := memQ_iff_dvd (by norm_num) (by decide)
  have iff107 : 107 ∈ Q ↔ 107 ∣ n := memQ_iff_dvd (by norm_num) (by decide)
  have iff127 : 127 ∈ Q ↔ 127 ∣ n := memQ_iff_dvd (by norm_num) (by decide)
  have hF11_dvd : ∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n := by
    intro p hp
    by_cases hp17 : p = 17
    · subst hp17; exact iff17.mp h17Q
    · have hp10 : p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        omega
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hF10_sub hp10)).1)
  have hp150 : ∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ) := by
    intro p hp hlt hpd
    refine classify_primes_lt_150 hdead hp hlt ?_
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    by_cases hp3 : p = 3
    · exact Or.inr (Or.inl hp3)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩⟩, by simp [hp3]⟩))
  have hnot67_101 : ¬ (67 ∣ n ∧ 101 ∣ n) := fun ⟨d67, d101⟩ =>
    h67_101P ⟨(Finset.mem_sdiff.mp (iff67.mpr d67)).1, (Finset.mem_sdiff.mp (iff101.mpr d101)).1⟩
  by_cases h47Q : 47 ∈ Q
  · by_cases h53Q : 53 ∈ Q
    · by_cases h71Q : 71 ∈ Q
      · have hno67 : (107 ∣ n ∨ 127 ∣ n) → ¬ 67 ∣ n := by
          intro h107_127 h67d
          have h67Q : 67 ∈ Q := iff67.mpr h67d
          rcases h107_127 with h107d | h127d
          · have h107Q : 107 ∈ Q := iff107.mpr h107d
            have hsub : ({17, 47, 53, 67, 71, 107} : Finset ℕ) ⊆ Q := by
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
            exact abundancy_kill (fun r hr => (hQ_props r hr).1.pos) Estrip hsub (by decide)
          · have h127Q : 127 ∈ Q := iff127.mpr h127d
            have hsub : ({17, 47, 53, 67, 71, 127} : Finset ℕ) ⊆ Q := by
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
            exact abundancy_kill (fun r hr => (hQ_props r hr).1.pos) Estrip hsub (by decide)
        have h302 : 107 ∣ n → 127 ∣ n → ∀ q : ℕ, q.Prime → q ≤ 302 → q ∣ n →
            q ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ) := by
          intro h107d h127d q hqp hqle hqd
          have hcore : ({17, 47, 53, 71, 107, 127} : Finset ℕ) ⊆ Q := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
            · exact h17Q
            · exact h47Q
            · exact h53Q
            · exact h71Q
            · exact iff107.mpr h107d
            · exact iff127.mpr h127d
          by_cases hlt150 : q < 150
          · have hmem := hp150 q hqp hlt150 hqd
            by_cases hq67 : q = 67
            · subst hq67
              exfalso
              exact core6_kills_le_302 (fun r hr => ⟨(hQ_props r hr).1, (hQ_props r hr).2.1⟩)
                Estrip hcore (iff67.mpr hqd) (by decide) hqle
            by_cases hq101 : q = 101
            · subst hq101
              exfalso
              exact core6_kills_le_302 (fun r hr => ⟨(hQ_props r hr).1, (hQ_props r hr).2.1⟩)
                Estrip hcore (iff101.mpr hqd) (by decide) hqle
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            omega
          · exfalso
            have hq_not_base : q ∉ ({2, 3, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              have hne2851 : q ≠ 2851 := by omega
              have hne101917 : q ≠ 101917 := by omega
              have hne389 : q ≠ 389 := by omega
              omega
            have hqQ : q ∈ Q := (memQ_iff_dvd hqp hq_not_base).mpr hqd
            exact core6_kills_le_302 (fun r hr => ⟨(hQ_props r hr).1, (hQ_props r hr).2.1⟩)
              Estrip hcore hqQ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hqle
        exact (h4 n hn hiff he ha2 ha269 hno9 h3_807 hsieve hq_cls hcard13 hF11_dvd hp150 hnot67_101
          (iff47.mp h47Q) (iff53.mp h53Q) (iff71.mp h71Q) hno67 h302).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (h3 n hn hiff he ha2 ha269 hno9 h3_807 hsieve hq_cls hcard13 hF11_dvd hp150 hnot67_101
          (iff47.mp h47Q) (iff53.mp h53Q) (fun hd => h71Q (iff71.mpr hd))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    · have hrest : 71 ∣ n ∨ (107 ∣ n ∧ 127 ∣ n) := by
        rcases c53_rest h53Q with h71 | ⟨h107, h127⟩
        · exact Or.inl (iff71.mp h71)
        · exact Or.inr ⟨iff107.mp h107, iff127.mp h127⟩
      exact (h1 n hn hiff he ha2 ha269 hno9 h3_807 hsieve hq_cls hcard13 hF11_dvd hp150 hnot67_101
        (iff47.mp h47Q) (fun hd => h53Q (iff53.mpr hd)) hrest).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  · have h53Q : 53 ∈ Q := c47_53.resolve_left h47Q
    have hrest : 71 ∣ n ∨ (107 ∣ n ∧ 127 ∣ n) := by
      rcases c47_rest h47Q with h71 | ⟨h107, h127⟩
      · exact Or.inl (iff71.mp h71)
      · exact Or.inr ⟨iff107.mp h107, iff127.mp h127⟩
    exact (h2 n hn hiff he ha2 ha269 hno9 h3_807 hsieve hq_cls hcard13 hF11_dvd hp150 hnot67_101
      (fun hd => h47Q (iff47.mpr hd)) (iff53.mp h53Q) hrest).trans
      ((le_max_right _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2
