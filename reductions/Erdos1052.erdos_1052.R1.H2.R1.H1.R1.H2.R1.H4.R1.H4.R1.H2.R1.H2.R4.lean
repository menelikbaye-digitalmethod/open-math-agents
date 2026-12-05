import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2
-- Credit: @PetrouilFan

/-!
# The final a-bound under the proved simple-prime restrictions

The target is H2 of the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1: for the sixteen admissible
z (23, 37, 41, 53 and twelve primes below 823), with a single repeated odd
prime z of exponent divisible by 32 and a = v2(n) congruent to 2 mod 4, a is
bounded.  A uniform bound is still open.

H1 is the target with one further premise: the simple primes supplied by the
balance equation contain 3 and 5, no simple prime q has 5 | q+1, the only
simple prime q with 3 | q+1 is q = 5, and 9 does not divide a/2.  Dropping that
premise recovers the target verbatim, so H1 is a genuine open weakening; it
asks for no answer, names no bound value and does not restate the target.

H2 supplies exactly that missing premise.  The merged ancestors prove
`facts`, `five_dvd_two_pow_add_one` and `kernel_balance_one`; from a%4 = 2 we
get 5 | 2^a+1, hence 5 and then 3 are simple primes, uniqueness of the 3 and 5
suppliers, and (via 109 | 4^9+1 and 5 | 109+1) the exclusion 9 | a/2.  Both H1
and H2 are load-bearing in main.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

/-- Open core: the target bound with the proved simple-prime restrictions added. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
        (3 ∣ n ∧ 5 ∣ n ∧
      (∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬ 5 ∣ p + 1) ∧
      (∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → 3 ∣ p + 1 → p = 5) ∧
      ¬ 9 ∣ padicValNat 2 n / 2) →
    padicValNat 2 n ≤ A

/-- Upstream-proved bridge: the simple-prime restrictions hold under the target hypotheses. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
        (3 ∣ n ∧ 5 ∣ n ∧
      (∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬ 5 ∣ p + 1) ∧
      (∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → 3 ∣ p + 1 → p = 5) ∧
      ¬ 9 ∣ padicValNat 2 n / 2)

/-- A prime divisor of 4^d+1 divides 2^m+1 when d divides the odd half of m. -/
lemma odd_half_divisor {m d : ℕ} (hm : m % 4 = 2) (hd : d ∣ m / 2) :
    4 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right ho)
  rw [one_pow] at h
  have hmk : m = 2 * (d * k) := by omega
  rw [hmk, pow_mul, pow_mul]
  exact h

/-- Reconstruct the balance equation, then apply the merged ancestors' `facts`. -/
lemma bridge : H2 := by
  intro n h z hz hl hS he h20 h28 hm
  have hz7 : 7 ≤ z := by
    rcases hl with hl | hl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      omega
    · omega
  have hz109 : z ≠ 109 := by
    rcases hl with hl | hl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      omega
    · intro hz109
      apply hl.2.2
      rw [hz109]
      simp
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := by
    intro c hc hcd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP hK E
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have h5div : 5 ∣ 2 ^ padicValNat 2 n + 1 := five_dvd_two_pow_add_one hm
  have h5P : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    F2 5 (by norm_num) (by norm_num) h5z h5div
  have h3P : 3 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    F1 3 (by norm_num) (by norm_num) h3z 5 h5P (by norm_num)
  have hno5 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), ¬ 5 ∣ p + 1 :=
    F4 5 (by norm_num) (by norm_num) h5z h5div
  have honly3 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), 3 ∣ p + 1 → p = 5 := by
    intro p hp h3d
    exact F3 3 (by norm_num) (by norm_num) h3z p hp 5 h5P h3d (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h3P).1)
  · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h5P).1)
  · intro p hp hp2 hpz hpd
    exact hno5 p (by
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩, by simpa [hpz]⟩)
  · intro p hp hp2 hpz hpd h3d
    exact honly3 p (by
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩, by simpa [hpz]⟩) h3d
  · intro h9
    have h109d4 : 109 ∣ 4 ^ 9 + 1 := by norm_num
    have h109d : 109 ∣ 2 ^ padicValNat 2 n + 1 := h109d4.trans (odd_half_divisor hm h9)
    have h109P : 109 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
      F2 109 (by norm_num) (by norm_num) (by intro h; exact hz109 (Finset.mem_singleton.mp h).symm) h109d
    exact hno5 109 h109P (by norm_num)

/-- Compose the weakening with the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ hBridge
  refine ⟨A, fun n h z hz hl hS he h20 h28 hm => ?_⟩
  exact hA n h z hz hl hS he h20 h28 hm (hBridge n h z hz hl hS he h20 h28 hm)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R4
