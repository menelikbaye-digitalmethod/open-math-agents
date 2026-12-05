import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R2

Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1_R1.H2.R1.H2.R1.H1.R1 (where 5 is the sole
repeated odd prime of the unitary perfect number n, n.factorization 5 = 4, padicValNat 2 n is
2 mod 4, and neither 3 nor 5 divides padicValNat 2 n) by telescoping the forced chain
{79, 157, 313} from 1 + 5^4 = 626 and applying a weighted Graham leaf analysis on the residual
simple primes Q = P \ {79, 157, 313}:
  1. Forces {79, 157, 313} inside P, derives the pure five-power stripped balance with numerator
     factor 128 and denominator factor 125 = 5^3 on Q, uses 5 | 2^a + 1 (from a = 2 mod 4) to bound
     the residual five-adic budget across Q by at most 2, consolidates the prime sieve to exclude
     all odd primes q <= 600 from dividing padicValNat 2 n, and upgrades the lower bound to
     1202 <= padicValNat 2 n.
  2. Proves 3 | n and 7 | n unconditionally via a 12-override minimal-child path-weight bound on Q,
     exhibits the unique simple prime supplier q3 in Q with 3 | q3 + 1 (so every other simple prime
     divisor outside {2, 3, 5, q3} is 1 mod 3), and proves q3 <= 317 (leaving at most 23 primes).
  3. Collapses the 19-absent branch completely to q3 = 11 with 13 | n and 31 | n forced (H1), adds
     pure-Nat abundancy exclusions on the Wall-core branch 19 | n and 11 | n ruling out all extra
     primes q <= 108 under 13 | n and 37 | n and all extra primes q <= 246 under 13 | n and 31 | n
     (H2), and partitions the remaining 22 bounded suppliers q3 into H3 and H4.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (one_add_le_B B_anti)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow
  kernel_balance_one master_gen mersenne_bound two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq five_dvd_two_pow_add_one prod_le_pow_of_card)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    1202 ≤ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 79, 157, 313} : Finset ℕ), p ∣ n) →
    (∑ q ∈ ((n.primeFactors.erase 2).erase 5) \ {79, 157, 313}, (q + 1).factorization 5 ≤ 2) →
    ¬ 19 ∣ n →
    11 ∣ n → 13 ∣ n → 31 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 11} : Finset ℕ) → p % 3 = 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    1202 ≤ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 79, 157, 313} : Finset ℕ), p ∣ n) →
    (∑ q ∈ ((n.primeFactors.erase 2).erase 5) \ {79, 157, 313}, (q + 1).factorization 5 ≤ 2) →
    19 ∣ n → 11 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 11} : Finset ℕ) → p % 3 = 1) →
    (13 ∣ n → 37 ∣ n → ∀ q : ℕ, q.Prime → q ≤ 108 → q ∣ n → q ∈ ({2, 3, 5, 7, 11, 13, 19, 37, 79} : Finset ℕ)) →
    (13 ∣ n → 31 ∣ n → ∀ q : ℕ, q.Prime → q ≤ 246 → q ∣ n → q ∈ ({2, 3, 5, 7, 11, 13, 19, 31, 79, 157} : Finset ℕ)) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    1202 ≤ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 79, 157, 313} : Finset ℕ), p ∣ n) →
    (∑ q ∈ ((n.primeFactors.erase 2).erase 5) \ {79, 157, 313}, (q + 1).factorization 5 ≤ 2) →
    19 ∣ n →
    (∃ q3 ∈ ({23, 29, 41, 47, 59, 83} : Finset ℕ), q3 ∣ n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, q3} : Finset ℕ) → p % 3 = 1) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    1202 ≤ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 79, 157, 313} : Finset ℕ), p ∣ n) →
    (∑ q ∈ ((n.primeFactors.erase 2).erase 5) \ {79, 157, 313}, (q + 1).factorization 5 ≤ 2) →
    19 ∣ n →
    (∃ q3 ∈ ({101, 113, 131, 137, 149, 167, 173, 191, 227, 239, 257, 263, 281, 293, 311, 317} : Finset ℕ), q3 ∣ n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, q3} : Finset ℕ) → p % 3 = 1) →
    padicValNat 2 n ≤ A

-- Section 1. Forced {79, 157, 313} chain, stripped 128/125 balance, five-adic budget, and 1202 bound.

theorem forced_f3_and_saturation {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    ({79, 157, 313} : Finset ℕ) ⊆ P ∧
      (∀ q ∈ P \ {79, 157, 313}, ∀ r ∈ ({79, 157, 313} : Finset ℕ), ¬ r ∣ q + 1) ∧
      (∀ q ∈ P \ {79, 157, 313}, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ¬ c * c ∣ q + 1) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ 4 → c ∈ ({5} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ := facts hP hK E
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
  have hsub : ({79, 157, 313} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  refine ⟨hsub, fun q hq r hr hrd => ?_, fun q hq c hc hc2 hc5 => S6 c hc hc2 (hnz hc5) q (Finset.mem_sdiff.mp hq).1⟩
  obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · have := S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 157 g157 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 313 g313 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) q hqP hrd

theorem strip_f3 {a : ℕ} {P : Finset ℕ}
    (hF : ({79, 157, 313} : Finset ℕ) ⊆ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 128 * ∏ q ∈ P \ {79, 157, 313}, (q + 1) =
      2 ^ (a + 1) * 125 * ∏ q ∈ P \ {79, 157, 313}, q := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at E
  have hnum : (∏ p ∈ ({79, 157, 313} : Finset ℕ), (p + 1)) = 3968960 := by decide
  have hden : (∏ p ∈ ({79, 157, 313} : Finset ℕ), p) = 3882139 := by decide
  rw [hnum, hden, show 1 + 5 ^ 4 = 626 from by norm_num,
      show 5 ^ 4 = 625 from by norm_num] at E
  have hmul : ((2 ^ a + 1) * 128 * ∏ q ∈ P \ {79, 157, 313}, (q + 1)) * 19410695 =
      (2 ^ (a + 1) * 125 * ∏ q ∈ P \ {79, 157, 313}, q) * 19410695 := by
    calc ((2 ^ a + 1) * 128 * ∏ q ∈ P \ {79, 157, 313}, (q + 1)) * 19410695
        = (2 ^ a + 1) * 626 * ((∏ q ∈ P \ {79, 157, 313}, (q + 1)) * 3968960) := by ring
      _ = 2 ^ (a + 1) * 625 * ((∏ q ∈ P \ {79, 157, 313}, q) * 3882139) := E
      _ = (2 ^ (a + 1) * 125 * ∏ q ∈ P \ {79, 157, 313}, q) * 19410695 := by ring
  exact Nat.mul_right_cancel (by norm_num : 0 < 19410695) hmul

theorem factorization_five_eq (m : ℕ) {n k : ℕ} (hm0 : m ≠ 0) (hm5 : ¬ 5 ∣ m)
    (hn : n = 5 ^ k * m) : n.factorization 5 = k := by
  subst hn
  rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.factorization_pow_self (by norm_num : Nat.Prime 5),
      Nat.factorization_eq_zero_of_not_dvd hm5, add_zero]

theorem stripped_five_budget {a : ℕ} {Q : Finset ℕ} (ha4 : a % 4 = 2)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 5)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 125 * ∏ q ∈ Q, q) :
    ∑ q ∈ Q, (q + 1).factorization 5 ≤ 2 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have dn : ((2 ^ a + 1) * ∏ q ∈ Q, (q + 1)) ∣ 2 ^ (a + 1) * 125 * ∏ q ∈ Q, q := by
    refine ⟨128, ?_⟩
    calc 2 ^ (a + 1) * 125 * ∏ q ∈ Q, q
        = (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) := E.symm
      _ = ((2 ^ a + 1) * ∏ q ∈ Q, (q + 1)) * 128 := by ring
  have hnq : ∀ q ∈ Q, q ≠ 0 := fun q hq => (hQ q hq).1.ne_zero
  have hnp : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have hd : ∀ q ∈ Q, q + 1 ≠ 0 := fun _ _ => by omega
  have hp1_nz : (∏ q ∈ Q, (q + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd
  have h2a_nz : 2 ^ a + 1 ≠ 0 := by positivity
  have v := (Nat.factorization_le_iff_dvd (mul_ne_zero h2a_nz hp1_nz) (by positivity)).mpr dn 5
  have hq0 : ∀ q ∈ Q, q.factorization 5 = 0 := fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq hp5 (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 5 ∣ 2) (hp5.dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 125 5 = 3 :=
    factorization_five_eq 1 (by norm_num) (by norm_num) (by norm_num)
  have h5d : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one ha4
  have h2a_v5 : 1 ≤ (2 ^ a + 1).factorization 5 := hp5.factorization_pos_of_dvd h2a_nz h5d
  rw [Nat.factorization_mul h2a_nz hp1_nz, Finsupp.add_apply, Nat.factorization_prod_apply hd,
      Nat.factorization_mul (by positivity) hnp, Nat.factorization_mul (by positivity) (by norm_num),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 5 = 0 := Finset.sum_eq_zero hq0
  rw [hz] at v
  omega

theorem a_sieve_and_lower_1202 {a : ℕ} (ha4 : a % 4 = 2) (ha128 : 128 ≤ a)
    (hsv : ∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ a)
    (hns : ∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ a)
    (hno3 : ¬ 3 ∣ a) (hno5 : ¬ 5 ∣ a) :
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → ¬ q ∣ a) ∧
      (∀ q ∈ ({607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ a) ∧
      1202 ≤ a := by
  have h600 : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → ¬ q ∣ a := by
    intro q hqp hq3 hq600
    by_cases hq420 : q ≤ 420
    · by_cases hq7 : 7 ≤ q
      · exact hsv q hqp hq7 hq420
      · have hq35 : q = 3 ∨ q = 5 := by
          have : q ≠ 4 := by rintro rfl; norm_num at hqp
          have : q ≠ 6 := by rintro rfl; norm_num at hqp
          omega
        rcases hq35 with rfl | rfl
        · exact hno3
        · exact hno5
    · have hmem_hi : ∀ r : ℕ, 421 ≤ r → r ≤ 600 → r.Prime →
          r ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599} : Finset ℕ) := by
        decide +kernel
      have hsub_lo : ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599} : Finset ℕ) ⊆
          ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) := by
        decide +kernel
      exact hns q (hsub_lo (hmem_hi q (by omega) hq600 hqp))
  have hgt600 : ∀ q ∈ ({607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ a := by
    have hsub_hi : ({607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) ⊆
        ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) := by
      decide +kernel
    exact fun q hq => hns q (hsub_hi hq)
  refine ⟨h600, hgt600, ?_⟩
  have hu_eq : a = 2 * (a / 2) := by omega
  have hu_odd : (a / 2) % 2 = 1 := by omega
  have hu1 : a / 2 ≠ 1 := by omega
  have hmf_p : (a / 2).minFac.Prime := Nat.minFac_prime hu1
  have hmf_d : (a / 2).minFac ∣ a / 2 := Nat.minFac_dvd (a / 2)
  have hmf_a : (a / 2).minFac ∣ a := by
    obtain ⟨k, hk⟩ := hmf_d
    exact ⟨2 * k, by linarith⟩
  have hmf_ne2 : (a / 2).minFac ≠ 2 := by
    intro heq
    have h2u : 2 ∣ a / 2 := by rwa [heq] at hmf_d
    have : (a / 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2u
    omega
  have hmf_ge3 : 3 ≤ (a / 2).minFac := by
    have := hmf_p.two_le
    omega
  have hmf_601 : 601 ≤ (a / 2).minFac := by
    by_contra! hlt
    exact h600 _ hmf_p hmf_ge3 (by omega) hmf_a
  have hu601 : 601 ≤ a / 2 := hmf_601.trans (Nat.le_of_dvd (by omega) hmf_d)
  omega

theorem unique_three_supplier {a : ℕ} {Q : Finset ℕ} (ha4 : a % 4 = 2)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 125 * ∏ q ∈ Q, q)
    (h3Q : 3 ∈ Q) :
    ∃ q3 ∈ Q, 3 ∣ q3 + 1 ∧ ¬ 9 ∣ q3 + 1 ∧ 11 ≤ q3 ∧
      (∀ p ∈ Q, 3 ∣ p + 1 → p = q3) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 125 → c ∈ ({5} : Finset ℕ) := by
    intro c hc hd
    rw [show (125 : ℕ) = 5 ^ 3 from by norm_num] at hd
    have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd)
    simp [this]
  obtain ⟨-, -, S3, -, -, S6, -, -⟩ := facts (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hK E
  have hno3_2a : ¬ 3 ∣ 2 ^ a + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    rw [hk, pow_mul]
    intro hd
    have hm : (4 ^ k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.pow_mod] at hm
    norm_num at hm
  have h3_rhs : 3 ∣ 2 ^ (a + 1) * 125 * ∏ q ∈ Q, q :=
    (Finset.dvd_prod_of_mem (fun q => q) h3Q).mul_left _
  rw [← E] at h3_rhs
  have h3_prod : 3 ∣ ∏ q ∈ Q, (q + 1) := by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3_rhs with h1 | h2
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h1 with h1a | h1b
      · exact absurd h1a hno3_2a
      · norm_num at h1b
    · exact h2
  obtain ⟨q3, hq3Q, h3q3⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3_prod
  have hno9 : ¬ 9 ∣ q3 + 1 := by
    have := S6 3 Nat.prime_three (by norm_num) (by decide) q3 hq3Q
    simpa using this
  have hq3_11 : 11 ≤ q3 := by
    have hq2 := (hQ q3 hq3Q).2.1
    have hq5 := (hQ q3 hq3Q).2.2
    have h2le := (hQ q3 hq3Q).1.two_le
    omega
  refine ⟨q3, hq3Q, h3q3, hno9, hq3_11, fun p hp h3p => ?_⟩
  exact S3 3 Nat.prime_three (by norm_num) (by decide) p hp q3 hq3Q h3p h3q3

-- Section 2. Pure-Nat abundancy kills on Q = P \ {79, 157, 313}.

theorem abundancy_kill {a : ℕ} {Q S : Finset ℕ} (hQ : ∀ q ∈ Q, 0 < q)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 125 * ∏ q ∈ Q, q)
    (hS : S ⊆ Q)
    (hab : 2 * 125 * ∏ q ∈ S, q ≤ 128 * ∏ q ∈ S, (q + 1)) : False := by
  rw [← Finset.prod_sdiff (f := fun q => q + 1) hS,
      ← Finset.prod_sdiff (f := fun q => q) hS] at E
  have hrem_pos : 0 < ∏ q ∈ Q \ S, q :=
    Finset.prod_pos fun q hq => hQ q (Finset.mem_sdiff.mp hq).1
  have hrem_le : ∏ q ∈ Q \ S, q ≤ ∏ q ∈ Q \ S, (q + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have hS_pos : 0 < 2 * 125 * ∏ q ∈ S, q :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos fun q hq => hQ q (hS hq))
  have h1 : (2 * 125 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q ≤
      (128 * ∏ q ∈ S, (q + 1)) * ∏ q ∈ Q \ S, (q + 1) := Nat.mul_le_mul hab hrem_le
  have h2 : 2 ^ a * ((2 * 125 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q) <
      (2 ^ a + 1) * ((128 * ∏ q ∈ S, (q + 1)) * ∏ q ∈ Q \ S, (q + 1)) := by
    calc 2 ^ a * ((2 * 125 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q)
        < (2 ^ a + 1) * ((2 * 125 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q) := by
          nlinarith [Nat.mul_pos hS_pos hrem_pos]
      _ ≤ (2 ^ a + 1) * ((128 * ∏ q ∈ S, (q + 1)) * ∏ q ∈ Q \ S, (q + 1)) :=
          Nat.mul_le_mul_left _ h1
  have hE : (2 ^ a + 1) * ((128 * ∏ q ∈ S, (q + 1)) * ∏ q ∈ Q \ S, (q + 1)) =
      2 ^ a * ((2 * 125 * ∏ q ∈ S, q) * ∏ q ∈ Q \ S, q) := by
    rw [pow_succ] at E
    linarith
  omega

theorem wall6_kills_le_108 {a q : ℕ} {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * 128 * ∏ r ∈ Q, (r + 1) = 2 ^ (a + 1) * 125 * ∏ r ∈ Q, r)
    (hcore : ({3, 7, 11, 13, 19, 37} : Finset ℕ) ⊆ Q)
    (hqQ : q ∈ Q) (hq_not : q ∉ ({3, 7, 11, 13, 19, 37} : Finset ℕ)) (_hq108 : q ≤ 108) :
    False := by
  refine abundancy_kill (fun r hr => (hQ r hr).1.pos) E (Finset.insert_subset hqQ hcore) ?_
  rw [Finset.prod_insert hq_not, Finset.prod_insert hq_not]
  have hp1 : (∏ r ∈ ({3, 7, 11, 13, 19, 37} : Finset ℕ), r) = 2111109 := by decide
  have hp2 : (∏ r ∈ ({3, 7, 11, 13, 19, 37} : Finset ℕ), (r + 1)) = 4085760 := by decide
  rw [hp1, hp2]
  omega

theorem core31_kills_le_246 {a q : ℕ} {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * 128 * ∏ r ∈ Q, (r + 1) = 2 ^ (a + 1) * 125 * ∏ r ∈ Q, r)
    (hcore : ({3, 7, 11, 13, 19, 31} : Finset ℕ) ⊆ Q)
    (hqQ : q ∈ Q) (hq_not : q ∉ ({3, 7, 11, 13, 19, 31} : Finset ℕ)) (_hq246 : q ≤ 246) :
    False := by
  refine abundancy_kill (fun r hr => (hQ r hr).1.pos) E (Finset.insert_subset hqQ hcore) ?_
  rw [Finset.prod_insert hq_not, Finset.prod_insert hq_not]
  have hp1 : (∏ r ∈ ({3, 7, 11, 13, 19, 31} : Finset ℕ), r) = 1768767 := by decide
  have hp2 : (∏ r ∈ ({3, 7, 11, 13, 19, 31} : Finset ℕ), (r + 1)) = 3440640 := by decide
  rw [hp1, hp2]
  omega

-- Section 3. Base 12-override path weight and 5-leaf budget contradiction.

set_option maxHeartbeats 1500000 in
theorem exists_base_weight :
    ∃ w : ℕ → ℚ,
      w 7 = 512 / 411 ∧ w 11 = 160 / 143 ∧ w 19 = 800 / 729 ∧ w 23 = 20 / 19 ∧
      w 31 = 256 / 243 ∧ w 127 = 1280 / 1269 ∧
      (∀ p : ℕ, p ∉ ({7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 103, 127} : Finset ℕ) →
        w p = ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 →
        1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
        c ∈ ({7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 103, 127} : Finset ℕ) →
        c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 5 → c' ∣ p + 1 → c ≤ c') →
        (∀ r ∈ ({79, 157, 313} : Finset ℕ), ¬ r ∣ p + 1) →
        ¬ c * c ∣ p + 1 →
        (1 + 1 / (c : ℚ)) * w p ≤ w c) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ p : ℕ, w p = if p = 7 then (512 / 411 : ℚ) else if p = 11 then (160 / 143 : ℚ) else if p = 13 then (448 / 411 : ℚ) else if p = 19 then (800 / 729 : ℚ) else if p = 23 then (20 / 19 : ℚ) else if p = 31 then (256 / 243 : ℚ) else if p = 37 then (760 / 729 : ℚ) else if p = 43 then (40 / 39 : ℚ) else if p = 61 then (248 / 243 : ℚ) else if p = 73 then (740 / 729 : ℚ) else if p = 103 then (416 / 411 : ℚ) else if p = 127 then (1280 / 1269 : ℚ) else (((p : ℚ) + 1) / ((p : ℚ) - 1)) := ⟨_, fun _ => rfl⟩
  have hw_out : ∀ p : ℕ, p ∉ ({7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 103, 127} : Finset ℕ) →
      w p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := hp
    rw [hw p]
    simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, if_false]
  have hbounds : ∀ p : ℕ, p.Prime → p ≠ 2 →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp _
    by_cases hmem : p ∈ ({7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 103, 127} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hw]; norm_num)
    · rw [hw_out p hmem]
      exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  refine ⟨w, by rw [hw]; norm_num, by rw [hw]; norm_num, by rw [hw]; norm_num,
    by rw [hw]; norm_num, by rw [hw]; norm_num, by rw [hw]; norm_num, hw_out, hbounds, ?_⟩
  intro p c hp hp2 _ hc_mem hd hmin hnoF hnosq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
  rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- c = 7
    by_cases hlarge : 27 ≤ p
    · have hub : w p ≤ ((27 : ℚ) + 1) / ((27 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (7 : ℚ)) * w p ≤ (1 + 1 / (7 : ℚ)) * (((27 : ℚ) + 1) / ((27 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 7 := by rw [hw 7]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 3 := by omega
      interval_cases j
      · have hp_eq : p = 6 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 13 := by omega
        subst hp_eq
        rw [hw 13, hw 7]
        norm_num
      · have hp_eq : p = 20 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 11
    by_cases hlarge : 87 ≤ p
    · have hub : w p ≤ ((87 : ℚ) + 1) / ((87 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (11 : ℚ)) * w p ≤ (1 + 1 / (11 : ℚ)) * (((87 : ℚ) + 1) / ((87 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 11 := by rw [hw 11]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 7 := by omega
      interval_cases j
      · have hp_eq : p = 10 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 21 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 32 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 43 := by omega
        subst hp_eq
        rw [hw 43, hw 11]
        norm_num
      · have hp_eq : p = 54 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 65 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 76 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 13
    by_cases hlarge : 168 ≤ p
    · have hub : w p ≤ ((168 : ℚ) + 1) / ((168 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (13 : ℚ)) * w p ≤ (1 + 1 / (13 : ℚ)) * (((168 : ℚ) + 1) / ((168 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 13 := by rw [hw 13]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 12 := by omega
      interval_cases j
      · have hp_eq : p = 12 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 25 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 38 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 51 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 64 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 77 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 90 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 103 := by omega
        subst hp_eq
        rw [hw 103, hw 13]
        norm_num
      · have hp_eq : p = 116 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 129 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 142 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 155 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 19
    by_cases hlarge : 56 ≤ p
    · have hub : w p ≤ ((56 : ℚ) + 1) / ((56 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (19 : ℚ)) * w p ≤ (1 + 1 / (19 : ℚ)) * (((56 : ℚ) + 1) / ((56 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 19 := by rw [hw 19]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 2 := by omega
      interval_cases j
      · have hp_eq : p = 18 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 37 := by omega
        subst hp_eq
        rw [hw 37, hw 19]
        norm_num
  · -- c = 23
    by_cases hlarge : 229 ≤ p
    · have hub : w p ≤ ((229 : ℚ) + 1) / ((229 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (23 : ℚ)) * w p ≤ (1 + 1 / (23 : ℚ)) * (((229 : ℚ) + 1) / ((229 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 23 := by rw [hw 23]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 9 := by omega
      interval_cases j
      · have hp_eq : p = 22 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 45 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 68 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 91 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 114 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 137 := by omega
        subst hp_eq
        have := hmin 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 3 ∣ 137 + 1)
        omega
      · have hp_eq : p = 160 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 183 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 206 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 31
    by_cases hlarge : 123 ≤ p
    · have hub : w p ≤ ((123 : ℚ) + 1) / ((123 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (31 : ℚ)) * w p ≤ (1 + 1 / (31 : ℚ)) * (((123 : ℚ) + 1) / ((123 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 31 := by rw [hw 31]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 3 := by omega
      interval_cases j
      · have hp_eq : p = 30 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 61 := by omega
        subst hp_eq
        rw [hw 61, hw 31]
        norm_num
      · have hp_eq : p = 92 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 37
    by_cases hlarge : 147 ≤ p
    · have hub : w p ≤ ((147 : ℚ) + 1) / ((147 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (37 : ℚ)) * w p ≤ (1 + 1 / (37 : ℚ)) * (((147 : ℚ) + 1) / ((147 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 37 := by rw [hw 37]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 3 := by omega
      interval_cases j
      · have hp_eq : p = 36 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 73 := by omega
        subst hp_eq
        rw [hw 73, hw 37]
        norm_num
      · have hp_eq : p = 110 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 43
    by_cases hlarge : 859 ≤ p
    · have hub : w p ≤ ((859 : ℚ) + 1) / ((859 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (43 : ℚ)) * w p ≤ (1 + 1 / (43 : ℚ)) * (((859 : ℚ) + 1) / ((859 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 43 := by rw [hw 43]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 19 := by omega
      interval_cases j
      · have hp_eq : p = 42 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 85 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 128 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 171 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 214 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 257 := by omega
        subst hp_eq
        have := hmin 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 3 ∣ 257 + 1)
        omega
      · have hp_eq : p = 300 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 343 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 386 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 429 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 472 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 515 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 558 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 601 := by omega
        subst hp_eq
        have := hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 7 ∣ 601 + 1)
        omega
      · have hp_eq : p = 644 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 687 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 730 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 773 := by omega
        subst hp_eq
        have := hmin 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 3 ∣ 773 + 1)
        omega
      · have hp_eq : p = 816 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 61
    by_cases hlarge : 487 ≤ p
    · have hub : w p ≤ ((487 : ℚ) + 1) / ((487 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (61 : ℚ)) * w p ≤ (1 + 1 / (61 : ℚ)) * (((487 : ℚ) + 1) / ((487 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 61 := by rw [hw 61]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 7 := by omega
      interval_cases j
      · have hp_eq : p = 60 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 121 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 182 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 243 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 304 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 365 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 426 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 73
    by_cases hlarge : 1459 ≤ p
    · have hub : w p ≤ ((1459 : ℚ) + 1) / ((1459 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (73 : ℚ)) * w p ≤ (1 + 1 / (73 : ℚ)) * (((1459 : ℚ) + 1) / ((1459 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 73 := by rw [hw 73]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 19 := by omega
      interval_cases j
      · have hp_eq : p = 72 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 145 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 218 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 291 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 364 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 437 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 510 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 583 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 656 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 729 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 802 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 875 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 948 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 1021 := by omega
        subst hp_eq
        have := hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 7 ∣ 1021 + 1)
        omega
      · have hp_eq : p = 1094 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 1167 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 1240 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 1313 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 1386 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 103
    by_cases hlarge : 823 ≤ p
    · have hub : w p ≤ ((823 : ℚ) + 1) / ((823 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (103 : ℚ)) * w p ≤ (1 + 1 / (103 : ℚ)) * (((823 : ℚ) + 1) / ((823 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 103 := by rw [hw 103]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 7 := by omega
      interval_cases j
      · have hp_eq : p = 102 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 205 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 308 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 411 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 514 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 617 := by omega
        subst hp_eq
        have := hmin 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 3 ∣ 617 + 1)
        omega
      · have hp_eq : p = 720 := by omega
        subst hp_eq
        norm_num at hp
  · -- c = 127
    by_cases hlarge : 2539 ≤ p
    · have hub : w p ≤ ((2539 : ℚ) + 1) / ((2539 : ℚ) - 1) := (hbounds p hp hp2).2.trans (B_anti (by norm_num) hlarge)
      calc (1 + 1 / (127 : ℚ)) * w p ≤ (1 + 1 / (127 : ℚ)) * (((2539 : ℚ) + 1) / ((2539 : ℚ) - 1)) := mul_le_mul_of_nonneg_left hub (by norm_num)
        _ ≤ w 127 := by rw [hw 127]; norm_num
    · obtain ⟨j, hj⟩ := hd
      have hj1 : 1 ≤ j := by omega
      have hjhi : j ≤ 19 := by omega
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
        have := hmin 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 3 ∣ 761 + 1)
        omega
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
      · have hp_eq : p = 1396 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 1523 := by omega
        subst hp_eq
        have := hmin 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 3 ∣ 1523 + 1)
        omega
      · have hp_eq : p = 1650 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 1777 := by omega
        subst hp_eq
        have := hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num : 7 ∣ 1777 + 1)
        omega
      · have hp_eq : p = 1904 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 2031 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 2158 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 2285 := by omega
        subst hp_eq
        norm_num at hp
      · have hp_eq : p = 2412 := by omega
        subst hp_eq
        norm_num at hp

theorem small_5leaves_1279 {q : ℕ} (_hlt : q < 1279) (hq : q.Prime) (hq2 : q ≠ 2)
    (_hq79 : q ≠ 79) (h5 : 5 ∣ q + 1) (hv5 : (q + 1).factorization 5 ≤ 2)
    (honly5 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) :
    q = 19 ∨ q = 199 := by
  have hp5 : Nat.Prime 5 := by norm_num
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 5) (by omega : q + 1 ≠ 0) honly5
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · have hodd : Odd q := hq.odd_of_ne_two hq2
      have h5odd : Odd (5 ^ j) := Odd.pow (by decide)
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := h5odd
      omega
    · omega
  have hj1 : 1 ≤ j := by
    rcases j with _ | j
    · simp only [pow_zero, mul_one] at hkj
      rw [hkj] at h5
      exact absurd (hp5.dvd_of_dvd_pow h5) (by decide)
    · omega
  have hj_eq : (q + 1).factorization 5 = j := by
    refine factorization_five_eq (2 ^ k) (by positivity) ?_ (by linarith)
    intro hd
    exact (by decide : ¬ 5 ∣ 2) (hp5.dvd_of_dvd_pow hd)
  have hj2 : j ≤ 2 := by omega
  interval_cases j
  · have hkhi : k ≤ 7 := by
      by_contra! hgt
      have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    interval_cases k
    · have hq_eq : q = 9 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 19 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 39 := by omega
      subst hq_eq
      norm_num at hq
    · omega
    · have hq_eq : q = 159 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 319 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 639 := by omega
      subst hq_eq
      norm_num at hq
  · have hkhi : k ≤ 5 := by
      by_contra! hgt
      have hpow : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    interval_cases k
    · have hq_eq : q = 49 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 99 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 199 := by omega
      subst hq_eq
      simp
    · have hq_eq : q = 399 := by omega
      subst hq_eq
      norm_num at hq
    · have hq_eq : q = 799 := by omega
      subst hq_eq
      norm_num at hq

theorem odd_prime_not_dvd_mersenne {p c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hm : p ∈ ({3, 7, 31} : Finset ℕ)) (hd : c ∣ p + 1) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow (by rw [show 3 + 1 = 2 ^ 2 from rfl] at hd; exact hd)))
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow (by rw [show 7 + 1 = 2 ^ 3 from rfl] at hd; exact hd)))
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow (by rw [show 31 + 1 = 2 ^ 5 from rfl] at hd; exact hd)))

set_option maxHeartbeats 1500000 in
theorem z5_leaf_contra {a : ℕ} {Q : Finset ℕ} (ha : 20 ≤ a) (ha4 : a % 4 = 2)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∉ ({79, 157, 313} : Finset ℕ))
    (hnoF : ∀ q ∈ Q, ∀ r ∈ ({79, 157, 313} : Finset ℕ), ¬ r ∣ q + 1)
    (hnosq : ∀ q ∈ Q, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ¬ c * c ∣ q + 1)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 125 * ∏ q ∈ Q, q)
    (b3 b7 b31 l5 : ℚ)
    (hb_ge1 : 1 ≤ b3 ∧ 1 ≤ b7 ∧ 1 ≤ b31)
    (hb3 : (3 ∈ Q → 4 / 3 ≤ b3 ∧ b3 ≤ 2) ∧
      (∀ w : ℕ → ℚ, (∀ p : ℕ, p.Prime → p ≠ 2 → 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) →
        (∀ p : ℕ, p ∉ ({7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 103, 127} : Finset ℕ) → w p = ((p : ℚ) + 1) / ((p : ℚ) - 1)) →
        w 11 = 160 / 143 → w 23 = 20 / 19 →
        ∀ p ∈ Q, 3 ∈ Q → 3 ∣ p + 1 → (4 / 3 : ℚ) * w p ≤ b3))
    (hb7 : (7 ∉ Q ∧ b7 = 1) ∨ (b7 = 512 / 411) ∨ (13 ∉ Q ∧ b7 = 80 / 69))
    (hb31 : (31 ∉ Q ∧ b31 = 1) ∨ b31 = 256 / 243)
    (hl5 : (19 ∉ Q ∧ l5 = 100 / 99) ∨ l5 = (800 / 729 : ℚ) * (640 / 639))
    (hub_lt : (1048577 / 1048576 : ℚ) * (128 / 125 : ℚ) *
      (b3 * b7 * b31 * (1280 / 1269) * (2048 / 2047) * l5) < 2) :
    False := by
  classical
  obtain ⟨w, hw7, hw11, hw19, hw23, hw31, hw127, hw_out, hbounds, hstep⟩ := exists_base_weight
  have hK : ∀ c : ℕ, c.Prime → c ∣ 125 → c ∈ ({5} : Finset ℕ) := by
    intro c hc hd
    rw [show (125 : ℕ) = 5 ^ 3 from by norm_num] at hd
    have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd)
    simp [this]
  obtain ⟨S1, -, -, -, -, -, -, -⟩ := facts (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hK E
  let β : ℕ → ℚ := fun q =>
    if q = 3 then b3 else if q = 7 then b7 else if q = 31 then b31 else w q
  have hβ_eq_w : ∀ q : ℕ, q ∉ ({3, 7, 31} : Finset ℕ) → β q = w q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨n3, n7, n31⟩ := hq
    simp only [β, n3, n7, n31, if_false]
  have hB : ∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      simp only [β, if_true]
      have h3b := hb3.1 hp
      constructor <;> norm_num <;> linarith
    by_cases e7 : p = 7
    · subst e7
      simp only [β, show ¬ (7 = 3) from by decide, if_false, if_true]
      rcases hb7 with ⟨hnot, _⟩ | rfl | ⟨_, rfl⟩
      · exact absurd hp hnot
      · norm_num
      · norm_num
    by_cases e31 : p = 31
    · subst e31
      simp only [β, show ¬ (31 = 3) from by decide, show ¬ (31 = 7) from by decide, if_false, if_true]
      rcases hb31 with ⟨hnot, _⟩ | rfl
      · exact absurd hp hnot
      · norm_num
    rw [hβ_eq_w p (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e3, e7, e31⟩)]
    exact hbounds p (hQ p hp).1 (hQ p hp).2.1
  obtain ⟨L, hLQ, hleaf, hmain⟩ := master_gen (N := {5})
    (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) hK (by norm_num) E β hB
    (fun p hp c hc hd hmin hchg => by
      have hc_p := (hQ c hc).1
      have hc_2 := (hQ c hc).2.1
      have hp_not_m : p ∉ ({3, 7, 31} : Finset ℕ) := fun hm =>
        odd_prime_not_dvd_mersenne hc_p hc_2 hm hd
      rw [hβ_eq_w p hp_not_m]
      by_cases e3 : c = 3
      · subst e3
        simp only [β, if_true]
        have hstep3 := hb3.2 w hbounds hw_out hw11 hw23 p hp hc hd
        linarith
      by_cases e7 : c = 7
      · subst e7
        simp only [β, show ¬ (7 = 3) from by decide, if_false, if_true]
        rcases hb7 with ⟨hnot, _⟩ | rfl | ⟨hno13, rfl⟩
        · exact absurd hc hnot
        · rw [← hw7]
          exact hstep p 7 (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1 (by simp) hd
            (fun c' hc1 hc2 hc5 => hmin c' hc1 hc2 (by simpa using hc5))
            (hnoF p hp) (hnosq p hp 7 (by norm_num) (by norm_num) (by norm_num))
        · have hpp := (hQ p hp).1
          by_cases hge : 139 ≤ p
          · have hub : w p ≤ (140 : ℚ) / 138 :=
              ((hbounds p hpp (hQ p hp).2.1).2.trans (B_anti (by norm_num) hge)).trans (by norm_num)
            have hmul : (1 + 1 / ((7 : ℕ) : ℚ)) * w p ≤ (8 / 7 : ℚ) * (140 / 138) := by
              push_cast; nlinarith
            linarith
          · have h2d : 2 ∣ p + 1 := by
              obtain ⟨u, hu⟩ := hpp.odd_of_ne_two (hQ p hp).2.1
              omega
            have h14 : 14 ∣ p + 1 := (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2d hd
            obtain ⟨t, ht⟩ := h14
            have ht1 : 1 ≤ t := by omega
            have ht9 : t ≤ 9 := by omega
            interval_cases t
            · have hp_eq : p = 13 := by omega
              exact absurd (hp_eq ▸ hp) hno13
            · exfalso
              have hp_eq : p = 27 := by omega
              rw [hp_eq] at hpp
              norm_num at hpp
            · have := hmin 3 Nat.prime_three (by norm_num) (by decide) (by omega)
              omega
            · exfalso
              have hp_eq : p = 55 := by omega
              rw [hp_eq] at hpp
              norm_num at hpp
            · exfalso
              have hp_eq : p = 69 := by omega
              rw [hp_eq] at hpp
              norm_num at hpp
            · have := hmin 3 Nat.prime_three (by norm_num) (by decide) (by omega)
              omega
            · exact absurd (by omega : 7 * 7 ∣ p + 1) (hnosq p hp 7 (by norm_num) (by norm_num) (by norm_num))
            · exfalso
              have hp_eq : p = 111 := by omega
              rw [hp_eq] at hpp
              norm_num at hpp
            · exfalso
              have hp_eq : p = 125 := by omega
              rw [hp_eq] at hpp
              norm_num at hpp
      by_cases e31 : c = 31
      · subst e31
        simp only [β, show ¬ (31 = 3) from by decide, show ¬ (31 = 7) from by decide, if_false, if_true]
        rcases hb31 with ⟨hnot, _⟩ | rfl
        · exact absurd hc hnot
        · rw [← hw31]
          exact hstep p 31 (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1 (by simp) hd
            (fun c' hc1 hc2 hc5 => hmin c' hc1 hc2 (by simpa using hc5))
            (hnoF p hp) (hnosq p hp 31 (by norm_num) (by norm_num) (by norm_num))
      · have hc_not_m : c ∉ ({3, 7, 31} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e3, e7, e31⟩
        rw [hβ_eq_w c hc_not_m] at hchg ⊢
        by_cases hc_ov : c ∈ ({7, 11, 13, 19, 23, 31, 37, 43, 61, 73, 103, 127} : Finset ℕ)
        · exact hstep p c (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1 hc_ov hd
            (fun c' hc1 hc2 hc5 => hmin c' hc1 hc2 (by simpa using hc5))
            (hnoF p hp) (hnosq p hp c hc_p hc_2 (hQ c hc).2.2.1)
        · exact absurd (hw_out c hc_ov) hchg)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLQ hq)).1]
  let M := L.filter (fun q => ∃ k, q + 1 = 2 ^ k)
  let T := L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k)
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hmers : ∏ q ∈ M, β q ≤ (b3 * b7 * b31 * (1280 / 1269)) * (2048 / 2047) := by
    have mb := mersenne_bound β M
      (fun q hq => (hQ q (hLQ (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1, (hB q (hLQ (Finset.mem_filter.mp hq).1)).2⟩)
      (by
        simp only [β, if_true, show ¬ (7 = 3) from by decide, show ¬ (31 = 3) from by decide,
          show ¬ (31 = 7) from by decide, show ¬ (127 = 3) from by decide,
          show ¬ (127 = 7) from by decide, show ¬ (127 = 31) from by decide, if_false, hw127]
        exact ⟨hb_ge1.1, hb_ge1.2.1, hb_ge1.2.2, by norm_num⟩)
    have hvals : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) =
        (b3 * b7 * b31 * (1280 / 1269)) * (2048 / 2047) := by
      simp only [β, if_true, show ¬ (7 = 3) from by decide, show ¬ (31 = 3) from by decide,
        show ¬ (31 = 7) from by decide, show ¬ (127 = 3) from by decide,
        show ¬ (127 = 7) from by decide, show ¬ (127 = 31) from by decide, if_false, hw127]
    rwa [hvals] at mb
  -- Bound T via the 5-adic budget <= 2
  have hp5 : Nat.Prime 5 := by norm_num
  have honly5 : ∀ q ∈ T, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := fun q hq c hc hc2 hcd =>
    Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hcd)
  have hT_5dvd : ∀ q ∈ T, 5 ∣ q + 1 := by
    intro q hq
    obtain ⟨hqL, hnot2⟩ := Finset.mem_filter.mp hq
    by_contra hno5
    exact hnot2 (two_pow_of_no_odd_prime fun c hc hc2 hcd =>
      hno5 ((Finset.mem_singleton.mp (hleaf q hqL c hc hc2 hcd)) ▸ hcd))
  have hT_v5_pos : ∀ q ∈ T, 1 ≤ (q + 1).factorization 5 := fun q hq =>
    hp5.factorization_pos_of_dvd (by omega) (hT_5dvd q hq)
  have hT_sub : T ⊆ Q := (Finset.filter_subset _ _).trans hLQ
  have hT_sum : ∑ q ∈ T, (q + 1).factorization 5 ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun _ _ _ => Nat.zero_le _)).trans
      (stripped_five_budget ha4 (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2.1⟩) E)
  have hcard_le : ∀ S : Finset ℕ, S ⊆ T → S.card ≤ ∑ q ∈ S, (q + 1).factorization 5 := fun S hS => by
    have := Finset.card_nsmul_le_sum S (fun q => (q + 1).factorization 5) 1
      (fun q hq => hT_v5_pos q (hS hq))
    simpa using this
  have hT_cls : ∀ q ∈ T, q = 19 ∨ q = 199 ∨ 1279 ≤ q := by
    intro q hq
    by_cases hlt : q < 1279
    · have hqQ := hT_sub hq
      have hv5_le : (q + 1).factorization 5 ≤ 2 :=
        (Finset.single_le_sum (f := fun r => (r + 1).factorization 5)
          (fun _ _ => Nat.zero_le _) hq).trans hT_sum
      rcases small_5leaves_1279 hlt (hQ q hqQ).1 (hQ q hqQ).2.1
        (fun e => (hQ q hqQ).2.2.2 (by subst e; simp)) (hT_5dvd q hq) hv5_le (honly5 q hq) with h19 | h199
      · exact Or.inl h19
      · exact Or.inr (Or.inl h199)
    · exact Or.inr (Or.inr (by omega))
  have hno19_bound : 19 ∉ T → ∏ q ∈ T, β q ≤ 100 / 99 := by
    intro hno19
    by_cases h199 : 199 ∈ T
    · have hf199 : Nat.factorization (199 + 1) 5 = 2 :=
        factorization_five_eq 8 (by norm_num) (by norm_num) (by norm_num)
      have her_sum : ∑ q ∈ T.erase 199, (q + 1).factorization 5 ≤ 0 := by
        have hadd := Finset.add_sum_erase T (fun q => (q + 1).factorization 5) h199
        omega
      have her_card : (T.erase 199).card ≤ 0 :=
        (hcard_le _ (Finset.erase_subset _ _)).trans her_sum
      have her_empty : T.erase 199 = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero her_card)
      rw [← Finset.mul_prod_erase T β h199, her_empty, Finset.prod_empty, mul_one]
      have hb199 := (hB 199 (hT_sub h199)).2
      norm_num at hb199 ⊢
      exact hb199
    · have hT_card : T.card ≤ 2 := (hcard_le T (Finset.Subset.refl _)).trans hT_sum
      have hp := prod_le_pow_of_card (c := 640 / 639) (by norm_num)
        (fun q hq => by
          have hqL := (Finset.mem_filter.mp hq).1
          have h1279 : 1279 ≤ q := by
            rcases hT_cls q hq with rfl | rfl | hge
            · exact absurd hq hno19
            · exact absurd hq h199
            · exact hge
          exact ⟨(hβpos q hqL).le, ((hB q (hLQ hqL)).2.trans (B_anti (by norm_num) h1279)).trans (by norm_num)⟩)
        hT_card
      exact hp.trans (by norm_num)
  have hT_bound : ∏ q ∈ T, β q ≤ l5 := by
    rcases hl5 with ⟨h19notQ, rfl⟩ | rfl
    · exact hno19_bound (fun h19T => h19notQ (hT_sub h19T))
    · by_cases h19T : 19 ∈ T
      · have hf19 : Nat.factorization (19 + 1) 5 = 1 :=
          factorization_five_eq 4 (by norm_num) (by norm_num) (by norm_num)
        have her_sum : ∑ q ∈ T.erase 19, (q + 1).factorization 5 ≤ 1 := by
          have hadd := Finset.add_sum_erase T (fun q => (q + 1).factorization 5) h19T
          omega
        have her_card : (T.erase 19).card ≤ 1 :=
          (hcard_le _ (Finset.erase_subset _ _)).trans her_sum
        have her_no199 : 199 ∉ T.erase 19 := by
          intro hmem
          have hf199 : Nat.factorization (199 + 1) 5 = 2 :=
            factorization_five_eq 8 (by norm_num) (by norm_num) (by norm_num)
          have hle := Finset.single_le_sum (f := fun r => (r + 1).factorization 5)
            (fun _ _ => Nat.zero_le _) hmem
          omega
        have her_prod := prod_le_pow_of_card (c := 640 / 639) (by norm_num)
          (fun q hq => by
            have hqT := Finset.mem_of_mem_erase hq
            have hqL := (Finset.mem_filter.mp hqT).1
            have h1279 : 1279 ≤ q := by
              rcases hT_cls q hqT with rfl | rfl | hge
              · exact absurd rfl (Finset.ne_of_mem_erase hq)
              · exact absurd hq her_no199
              · exact hge
            exact ⟨(hβpos q hqL).le, ((hB q (hLQ hqL)).2.trans (B_anti (by norm_num) h1279)).trans (by norm_num)⟩)
          her_card
        rw [← Finset.mul_prod_erase T β h19T]
        have hb19 : β 19 = 800 / 729 := by
          rw [hβ_eq_w 19 (by decide), hw19]
        rw [hb19]
        calc (800 / 729 : ℚ) * ∏ q ∈ T.erase 19, β q ≤ (800 / 729) * (640 / 639) ^ 1 :=
              mul_le_mul_of_nonneg_left her_prod (by norm_num)
          _ = (800 / 729 : ℚ) * (640 / 639) := by norm_num
      · exact (hno19_bound h19T).trans (by norm_num)
  have ha_pow : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ha_fac : 1 + 1 / (2 : ℚ) ^ a ≤ 1048577 / 1048576 := by
    have h1 : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) ha_pow
    norm_num at h1 ⊢
    linarith
  have hM_nn : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hT_nn : 0 ≤ ∏ q ∈ T, β q := Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hb_nn : 0 ≤ (b3 * b7 * b31 * (1280 / 1269)) * (2048 / 2047) := by
    have : (0 : ℚ) ≤ b3 := by linarith [hb_ge1.1]
    have : (0 : ℚ) ≤ b7 := by linarith [hb_ge1.2.1]
    have : (0 : ℚ) ≤ b31 := by linarith [hb_ge1.2.2]
    positivity
  have hprodL : ∏ q ∈ L, β q ≤ b3 * b7 * b31 * (1280 / 1269) * (2048 / 2047) * l5 := by
    rw [← hsplit]
    calc (∏ q ∈ M, β q) * (∏ q ∈ T, β q)
        ≤ ((b3 * b7 * b31 * (1280 / 1269)) * (2048 / 2047)) * l5 :=
          mul_le_mul hmers hT_bound hT_nn hb_nn
      _ = b3 * b7 * b31 * (1280 / 1269) * (2048 / 2047) * l5 := by ring
  have hcoef : (1 + 1 / (2 : ℚ) ^ a) * ((128 : ℕ) / (125 : ℕ)) ≤
      (1048577 / 1048576 : ℚ) * (128 / 125 : ℚ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right ha_fac (by norm_num)
  have htot : (2 : ℚ) ≤ (1048577 / 1048576 : ℚ) * (128 / 125 : ℚ) *
      (b3 * b7 * b31 * (1280 / 1269) * (2048 / 2047) * l5) := by
    refine hmain.trans ?_
    exact mul_le_mul hcoef hprodL (Finset.prod_nonneg fun q hq => (hβpos q hq).le) (by norm_num)
  exact not_lt_of_ge htot hub_lt

set_option maxHeartbeats 1500000 in
theorem forced_core_and_q3 {a : ℕ} {Q : Finset ℕ} (ha : 20 ≤ a) (ha4 : a % 4 = 2)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∉ ({79, 157, 313} : Finset ℕ))
    (hnoF : ∀ q ∈ Q, ∀ r ∈ ({79, 157, 313} : Finset ℕ), ¬ r ∣ q + 1)
    (hnosq : ∀ q ∈ Q, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ¬ c * c ∣ q + 1)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) = 2 ^ (a + 1) * 125 * ∏ q ∈ Q, q) :
    3 ∈ Q ∧ 7 ∈ Q ∧
    ∃ q3 ∈ Q, q3 ∈ ({11, 23, 29, 41, 47, 59, 83, 101, 113, 131, 137, 149, 167, 173, 191, 227, 239, 257, 263, 281, 293, 311, 317} : Finset ℕ) ∧
      (∀ p ∈ Q, 3 ∣ p + 1 → p = q3) ∧
      (19 ∉ Q → q3 = 11 ∧ 13 ∈ Q ∧ 31 ∈ Q) := by
  have h3Q : 3 ∈ Q := by
    by_contra h3not
    exact z5_leaf_contra ha ha4 hQ hnoF hnosq E
      1 (512 / 411) (256 / 243) ((800 / 729 : ℚ) * (640 / 639))
      (by norm_num)
      ⟨fun h => absurd h h3not, fun _ _ _ _ _ _ _ h => absurd h h3not⟩
      (Or.inr (Or.inl rfl)) (Or.inr rfl) (Or.inr rfl) (by norm_num)
  obtain ⟨q3, hq3Q, h3q3, hno9_q3, hq3_11, huniq3⟩ :=
    unique_three_supplier ha4 (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1⟩) E h3Q
  have hw_q3_max : ∀ w : ℕ → ℚ,
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) →
      w 11 = 160 / 143 → w 23 = 20 / 19 →
      w q3 ≤ 160 / 143 := by
    intro w hbounds hw11 hw23
    by_cases h11 : q3 = 11
    · rw [h11, hw11]
    by_cases h23 : q3 = 23
    · rw [h23, hw23]; norm_num
    have hge29 : 29 ≤ q3 := by
      have hqp := (hQ q3 hq3Q).1
      have h14 : q3 ≠ 14 := by rintro rfl; norm_num at hqp
      have h20 : q3 ≠ 20 := by rintro rfl; norm_num at hqp
      omega
    exact ((hbounds q3 (hQ q3 hq3Q).1 (hQ q3 hq3Q).2.1).2.trans (B_anti (by norm_num) hge29)).trans (by norm_num)
  have h7Q : 7 ∈ Q := by
    by_contra h7not
    exact z5_leaf_contra ha ha4 hQ hnoF hnosq E
      ((4 / 3 : ℚ) * (160 / 143)) 1 (256 / 243) ((800 / 729 : ℚ) * (640 / 639))
      (by norm_num)
      ⟨fun _ => by norm_num, fun w hbounds _ hw11 hw23 p hp _ h3p => by
        rw [huniq3 p hp h3p]
        exact mul_le_mul_of_nonneg_left (hw_q3_max w hbounds hw11 hw23) (by norm_num)⟩
      (Or.inl ⟨h7not, rfl⟩) (Or.inr rfl) (Or.inr rfl) (by norm_num)
  have hq3_le317 : q3 ≤ 317 := by
    by_contra! hgt
    have hge319 : 319 ≤ q3 := by
      have := (hQ q3 hq3Q).1
      by_cases heq : q3 = 318
      · subst heq; norm_num at this
      · omega
    exact z5_leaf_contra ha ha4 hQ hnoF hnosq E
      ((4 / 3 : ℚ) * (320 / 318)) (512 / 411) (256 / 243) ((800 / 729 : ℚ) * (640 / 639))
      (by norm_num)
      ⟨fun _ => by norm_num, fun w hbounds _ _ _ p hp _ h3p => by
        rw [huniq3 p hp h3p]
        have hw_le : w q3 ≤ 320 / 318 :=
          ((hbounds q3 (hQ q3 hq3Q).1 (hQ q3 hq3Q).2.1).2.trans (B_anti (by norm_num) hge319)).trans (by norm_num)
        exact mul_le_mul_of_nonneg_left hw_le (by norm_num)⟩
      (Or.inr (Or.inl rfl)) (Or.inr rfl) (Or.inr rfl) (by norm_num)
  have hq3_mem : q3 ∈ ({11, 23, 29, 41, 47, 59, 83, 101, 113, 131, 137, 149, 167, 173, 191, 227, 239, 257, 263, 281, 293, 311, 317} : Finset ℕ) := by
    have hall : ∀ r : ℕ, 11 ≤ r → r ≤ 317 → r.Prime → 3 ∣ r + 1 → ¬ 9 ∣ r + 1 →
        r ∉ ({79, 157, 313} : Finset ℕ) → r ∈ ({11, 23, 29, 41, 47, 59, 83, 101, 113, 131, 137, 149, 167, 173, 191, 227, 239, 257, 263, 281, 293, 311, 317} : Finset ℕ) := by
      decide +kernel
    exact hall q3 hq3_11 hq3_le317 (hQ q3 hq3Q).1 h3q3 hno9_q3 (hQ q3 hq3Q).2.2.2
  refine ⟨h3Q, h7Q, q3, hq3Q, hq3_mem, huniq3, fun h19not => ?_⟩
  have hq3_eq11 : q3 = 11 := by
    by_contra hne11
    have hw_ne11 : ∀ w : ℕ → ℚ,
        (∀ p : ℕ, p.Prime → p ≠ 2 → 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) →
        w 23 = 20 / 19 → w q3 ≤ 15 / 14 := by
      intro w hbounds hw23
      by_cases h23 : q3 = 23
      · rw [h23, hw23]; norm_num
      have hge29 : 29 ≤ q3 := by
        have hqp := (hQ q3 hq3Q).1
        have h14 : q3 ≠ 14 := by rintro rfl; norm_num at hqp
        have h20 : q3 ≠ 20 := by rintro rfl; norm_num at hqp
        omega
      exact ((hbounds q3 (hQ q3 hq3Q).1 (hQ q3 hq3Q).2.1).2.trans (B_anti (by norm_num) hge29)).trans (by norm_num)
    exact z5_leaf_contra ha ha4 hQ hnoF hnosq E
      ((4 / 3 : ℚ) * (15 / 14)) (512 / 411) (256 / 243) (100 / 99)
      (by norm_num)
      ⟨fun _ => by norm_num, fun w hbounds _ _ hw23 p hp _ h3p => by
        rw [huniq3 p hp h3p]
        exact mul_le_mul_of_nonneg_left (hw_ne11 w hbounds hw23) (by norm_num)⟩
      (Or.inr (Or.inl rfl)) (Or.inr rfl) (Or.inl ⟨h19not, rfl⟩) (by norm_num)
  have h13Q : 13 ∈ Q := by
    by_contra h13not
    exact z5_leaf_contra ha ha4 hQ hnoF hnosq E
      ((4 / 3 : ℚ) * (160 / 143)) (80 / 69) (256 / 243) (100 / 99)
      (by norm_num)
      ⟨fun _ => by norm_num, fun w _ _ hw11 _ p hp _ h3p => by
        rw [huniq3 p hp h3p, hq3_eq11, hw11]⟩
      (Or.inr (Or.inr ⟨h13not, rfl⟩)) (Or.inr rfl) (Or.inl ⟨h19not, rfl⟩) (by norm_num)
  have h31Q : 31 ∈ Q := by
    by_contra h31not
    exact z5_leaf_contra ha ha4 hQ hnoF hnosq E
      ((4 / 3 : ℚ) * (160 / 143)) (512 / 411) 1 (100 / 99)
      (by norm_num)
      ⟨fun _ => by norm_num, fun w _ _ hw11 _ p hp _ h3p => by
        rw [huniq3 p hp h3p, hq3_eq11, hw11]⟩
      (Or.inr (Or.inl rfl)) (Or.inl ⟨h31not, rfl⟩) (Or.inl ⟨h19not, rfl⟩) (by norm_num)
  exact ⟨hq3_eq11, h13Q, h31Q⟩

-- Section 4. Main reduction theorem.

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n hn hiff he ha4 ha128 hsv _h15 _h25 _h27 hns hno3 hno5 => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr5 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h5n : 5 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h5pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change (2 ^ padicValNat 2 n + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
    2 ^ (padicValNat 2 n + 1) * 5 ^ 4 * ∏ p ∈ P, p at E
  have hP_eq : P = (n.primeFactors.erase 2).erase 5 := by
    ext x
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, and_comm]
  obtain ⟨hF3_sub, hnoF, hnosq⟩ := forced_f3_and_saturation hP E
  have Estrip := strip_f3 hF3_sub E
  obtain ⟨h600, hgt600, ha1202⟩ := a_sieve_and_lower_1202 ha4 ha128 hsv hns hno3 hno5
  let Q := P \ {79, 157, 313}
  have hQ_props : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∉ ({79, 157, 313} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    exact ⟨(hP q hqP).1, (hP q hqP).2,
      fun e => (Finset.mem_filter.mp hqP).2 (by simp [e]), hqF⟩
  have hv5_bud : ∑ q ∈ ((n.primeFactors.erase 2).erase 5) \ {79, 157, 313}, (q + 1).factorization 5 ≤ 2 := by
    rw [← hP_eq]
    exact stripped_five_budget ha4 (fun q hq => ⟨(hQ_props q hq).1, (hQ_props q hq).2.2.1⟩) Estrip
  have memQ_iff_dvd : ∀ {p : ℕ}, p.Prime → p ∉ ({2, 5, 79, 157, 313} : Finset ℕ) →
      (p ∈ Q ↔ p ∣ n) := by
    intro p hp hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨hn2, hn5, hrest⟩ := hnot
    have hnF : p ∉ ({79, 157, 313} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact hrest
    constructor
    · intro hpQ
      exact Nat.dvd_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpQ).1).1)
    · intro hpd
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2,
        Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩⟩, by simp [hn5]⟩, hnF⟩
  obtain ⟨h3Q, h7Q, q3, hq3Q, hq3_mem, huniq3, hno19_cls⟩ :=
    forced_core_and_q3 (by omega) ha4 hQ_props hnoF hnosq Estrip
  have hcore5_dvd : ∀ p ∈ ({3, 7, 79, 157, 313} : Finset ℕ), p ∣ n := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (memQ_iff_dvd Nat.prime_three (by decide +kernel)).mp h3Q
    · exact (memQ_iff_dvd (by norm_num) (by decide +kernel)).mp h7Q
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hF3_sub (by simp))).1)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hF3_sub (by simp))).1)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hF3_sub (by simp))).1)
  have hmod3_outside_q3 : ∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, q3} : Finset ℕ) → p % 3 = 1 := by
    intro p hp hpd hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨hn2, hn3, hn5, hnq3⟩ := hnot
    by_cases hpF : p ∈ ({79, 157, 313} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpF
      rcases hpF with rfl | rfl | rfl <;> norm_num
    · have hpQ : p ∈ Q := (memQ_iff_dvd hp (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpF ⊢
        exact ⟨hn2, hn5, hpF⟩)).mpr hpd
      have hno3p : ¬ 3 ∣ p + 1 := fun h3p => hnq3 (huniq3 p hpQ h3p)
      have hno3_self : ¬ 3 ∣ p := fun h3d =>
        hn3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3d).symm
      omega
  have iff11 : 11 ∈ Q ↔ 11 ∣ n := memQ_iff_dvd (by norm_num) (by decide +kernel)
  have iff13 : 13 ∈ Q ↔ 13 ∣ n := memQ_iff_dvd (by norm_num) (by decide +kernel)
  have iff19 : 19 ∈ Q ↔ 19 ∣ n := memQ_iff_dvd (by norm_num) (by decide +kernel)
  have iff31 : 31 ∈ Q ↔ 31 ∣ n := memQ_iff_dvd (by norm_num) (by decide +kernel)
  have iff37 : 37 ∈ Q ↔ 37 ∣ n := memQ_iff_dvd (by norm_num) (by decide +kernel)
  by_cases h19Q : 19 ∈ Q
  · have h19d : 19 ∣ n := iff19.mp h19Q
    have hq3_dvd : q3 ∣ n := Nat.dvd_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq3Q).1).1)
    by_cases hq3_11 : q3 = 11
    · subst hq3_11
      have hsub_b1 : ({2, 5, 79} : Finset ℕ) ⊆ ({2, 3, 5, 7, 11, 13, 19, 37, 79} : Finset ℕ) := by decide +kernel
      have hsub_c1 : ({3, 7, 11, 13, 19, 37} : Finset ℕ) ⊆ ({2, 3, 5, 7, 11, 13, 19, 37, 79} : Finset ℕ) := by decide +kernel
      have h108 : 13 ∣ n → 37 ∣ n → ∀ q : ℕ, q.Prime → q ≤ 108 → q ∣ n →
          q ∈ ({2, 3, 5, 7, 11, 13, 19, 37, 79} : Finset ℕ) := by
        intro h13d h37d q hqp hqle hqd
        by_cases hmem : q ∈ ({2, 3, 5, 7, 11, 13, 19, 37, 79} : Finset ℕ)
        · exact hmem
        · exfalso
          have hq_not_base : q ∉ ({2, 5, 79, 157, 313} : Finset ℕ) := by
            intro hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact hmem (hsub_b1 (by decide +kernel))
            · exact hmem (hsub_b1 (by decide +kernel))
            · exact hmem (hsub_b1 (by decide +kernel))
            · norm_num at hqle
            · norm_num at hqle
          have hqQ : q ∈ Q := (memQ_iff_dvd hqp hq_not_base).mpr hqd
          have hcore : ({3, 7, 11, 13, 19, 37} : Finset ℕ) ⊆ Q := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
            · exact h3Q
            · exact h7Q
            · exact hq3Q
            · exact iff13.mpr h13d
            · exact h19Q
            · exact iff37.mpr h37d
          exact wall6_kills_le_108 (fun r hr => ⟨(hQ_props r hr).1, (hQ_props r hr).2.1⟩)
            Estrip hcore hqQ (fun hc => hmem (hsub_c1 hc)) hqle
      have hsub_b2 : ({2, 5, 79, 157} : Finset ℕ) ⊆ ({2, 3, 5, 7, 11, 13, 19, 31, 79, 157} : Finset ℕ) := by decide +kernel
      have hsub_c2 : ({3, 7, 11, 13, 19, 31} : Finset ℕ) ⊆ ({2, 3, 5, 7, 11, 13, 19, 31, 79, 157} : Finset ℕ) := by decide +kernel
      have h246 : 13 ∣ n → 31 ∣ n → ∀ q : ℕ, q.Prime → q ≤ 246 → q ∣ n →
          q ∈ ({2, 3, 5, 7, 11, 13, 19, 31, 79, 157} : Finset ℕ) := by
        intro h13d h31d q hqp hqle hqd
        by_cases hmem : q ∈ ({2, 3, 5, 7, 11, 13, 19, 31, 79, 157} : Finset ℕ)
        · exact hmem
        · exfalso
          have hq_not_base : q ∉ ({2, 5, 79, 157, 313} : Finset ℕ) := by
            intro hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact hmem (hsub_b2 (by decide +kernel))
            · exact hmem (hsub_b2 (by decide +kernel))
            · exact hmem (hsub_b2 (by decide +kernel))
            · exact hmem (hsub_b2 (by decide +kernel))
            · norm_num at hqle
          have hqQ : q ∈ Q := (memQ_iff_dvd hqp hq_not_base).mpr hqd
          have hcore : ({3, 7, 11, 13, 19, 31} : Finset ℕ) ⊆ Q := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
            · exact h3Q
            · exact h7Q
            · exact hq3Q
            · exact iff13.mpr h13d
            · exact h19Q
            · exact iff31.mpr h31d
          exact core31_kills_le_246 (fun r hr => ⟨(hQ_props r hr).1, (hQ_props r hr).2.1⟩)
            Estrip hcore hqQ (fun hc => hmem (hsub_c2 hc)) hqle
      exact (h2 n hn hiff he ha4 ha1202 h600 hgt600 hcore5_dvd hv5_bud h19d (iff11.mp hq3Q)
        hmod3_outside_q3 h108 h246).trans ((le_max_right _ _).trans (le_max_left _ _))
    · by_cases hq3_mid : q3 ∈ ({23, 29, 41, 47, 59, 83} : Finset ℕ)
      · exact (h3 n hn hiff he ha4 ha1202 h600 hgt600 hcore5_dvd hv5_bud h19d
          ⟨q3, hq3_mid, hq3_dvd, hmod3_outside_q3⟩).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · have hpart : ∀ r ∈ ({11, 23, 29, 41, 47, 59, 83, 101, 113, 131, 137, 149, 167, 173, 191, 227, 239, 257, 263, 281, 293, 311, 317} : Finset ℕ), r ≠ 11 →
            r ∉ ({23, 29, 41, 47, 59, 83} : Finset ℕ) → r ∈ ({101, 113, 131, 137, 149, 167, 173, 191, 227, 239, 257, 263, 281, 293, 311, 317} : Finset ℕ) := by
          decide +kernel
        have hq3_hi : q3 ∈ ({101, 113, 131, 137, 149, 167, 173, 191, 227, 239, 257, 263, 281, 293, 311, 317} : Finset ℕ) := hpart q3 hq3_mem hq3_11 hq3_mid
        exact (h4 n hn hiff he ha4 ha1202 h600 hgt600 hcore5_dvd hv5_bud h19d
          ⟨q3, hq3_hi, hq3_dvd, hmod3_outside_q3⟩).trans
          ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨hq3_11, h13Q, h31Q⟩ := hno19_cls h19Q
    subst hq3_11
    exact (h1 n hn hiff he ha4 ha1202 h600 hgt600 hcore5_dvd hv5_bud
      (fun hd => h19Q (iff19.mpr hd)) (iff11.mp hq3Q) (iff13.mp h13Q) (iff31.mp h31Q)
      hmod3_outside_q3).trans ((le_max_left _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2
