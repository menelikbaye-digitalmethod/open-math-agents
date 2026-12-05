import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Indices below 151 are excluded by prime chains rooted in 2^(2d)+1.
-- This treats the exponent of 2, separately from the existing sieve on the exponent of 11.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2

open scoped BigOperators

/-- When the odd half of the exponent of 2 is a single prime, it is at least 151. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (padicValNat 2 n / 2).Prime → 151 ≤ padicValNat 2 n / 2 →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

/-- In the composite branch all prime factors are at least 151 and there are
at least two factors counted with multiplicity. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    ¬ (padicValNat 2 n / 2).Prime → 151^2 ≤ padicValNat 2 n / 2 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 2 → 151 ≤ p) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

theorem prime_536903681 : Nat.Prime 536903681 := by
  refine lucas_primality 536903681 (7 : ZMod 536903681) ?_ (fun p hp hd => ?_)
  · rw [show 536903681 - 1 = 536903680 from by decide]
    reduce_mod_char
  · have hpowers : 536903681 - 1 = [2 ^ 15, 5 ^ 1, 29 ^ 1, 113 ^ 1].prod := by decide
    rw [hpowers] at hd
    obtain ⟨u, hu, hpu⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (536903681 - 1) / 2 = 268451840 from by decide]
      have hv : (7 : ZMod 536903681) ^ 268451840 = 536903680 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (536903681 - 1) / 5 = 107380736 from by decide]
      have hv : (7 : ZMod 536903681) ^ 107380736 = 215678328 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 29)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (536903681 - 1) / 29 = 18513920 from by decide]
      have hv : (7 : ZMod 536903681) ^ 18513920 = 524320 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 113)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (536903681 - 1) / 113 = 4751360 from by decide]
      have hv : (7 : ZMod 536903681) ^ 4751360 = 318081945 := by reduce_mod_char
      rw [hv]
      decide

theorem prime_269665073 : Nat.Prime 269665073 := by
  refine lucas_primality 269665073 (3 : ZMod 269665073) ?_ (fun p hp hd => ?_)
  · rw [show 269665073 - 1 = 269665072 from by decide]
    reduce_mod_char
  · have hpowers : 269665073 - 1 = [2 ^ 4, 131 ^ 1, 128657 ^ 1].prod := by decide
    rw [hpowers] at hd
    obtain ⟨u, hu, hpu⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (269665073 - 1) / 2 = 134832536 from by decide]
      have hv : (3 : ZMod 269665073) ^ 134832536 = 269665072 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 131)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (269665073 - 1) / 131 = 2058512 from by decide]
      have hv : (3 : ZMod 269665073) ^ 2058512 = 208315157 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 128657)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (269665073 - 1) / 128657 = 2096 from by decide]
      have hv : (3 : ZMod 269665073) ^ 2096 = 221449475 := by reduce_mod_char
      rw [hv]
      decide

theorem prime_15358129 : Nat.Prime 15358129 := by
  refine lucas_primality 15358129 (7 : ZMod 15358129) ?_ (fun p hp hd => ?_)
  · rw [show 15358129 - 1 = 15358128 from by decide]
    reduce_mod_char
  · have hpowers : 15358129 - 1 = [2 ^ 4, 3 ^ 1, 53 ^ 1, 6037 ^ 1].prod := by decide
    rw [hpowers] at hd
    obtain ⟨u, hu, hpu⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (15358129 - 1) / 2 = 7679064 from by decide]
      have hv : (7 : ZMod 15358129) ^ 7679064 = 15358128 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (15358129 - 1) / 3 = 5119376 from by decide]
      have hv : (7 : ZMod 15358129) ^ 5119376 = 14024944 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 53)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (15358129 - 1) / 53 = 289776 from by decide]
      have hv : (7 : ZMod 15358129) ^ 289776 = 15358065 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 6037)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (15358129 - 1) / 6037 = 2544 from by decide]
      have hv : (7 : ZMod 15358129) ^ 2544 = 2450644 := by reduce_mod_char
      rw [hv]
      decide

theorem prime_1535813 : Nat.Prime 1535813 := by
  refine lucas_primality 1535813 (2 : ZMod 1535813) ?_ (fun p hp hd => ?_)
  · rw [show 1535813 - 1 = 1535812 from by decide]
    reduce_mod_char
  · have hpowers : 1535813 - 1 = [2 ^ 2, 197 ^ 1, 1949 ^ 1].prod := by decide
    rw [hpowers] at hd
    obtain ⟨u, hu, hpu⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (1535813 - 1) / 2 = 767906 from by decide]
      have hv : (2 : ZMod 1535813) ^ 767906 = 1535812 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 197)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (1535813 - 1) / 197 = 7796 from by decide]
      have hv : (2 : ZMod 1535813) ^ 7796 = 920791 := by reduce_mod_char
      rw [hv]
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1949)).mp (hp.dvd_of_dvd_pow hpu)
      subst p
      rw [show (1535813 - 1) / 1949 = 788 from by decide]
      have hv : (2 : ZMod 1535813) ^ 788 = 363665 := by reduce_mod_char
      rw [hv]
      decide

theorem seed_of_odd_index {m d q : ℕ} (hm : m % 4 = 2) (hd : d ∣ m / 2)
    (hsmall : q ∣ 2 ^ (2*d) + 1) : q ∣ 2 ^ m + 1 := by
  obtain ⟨t, ht⟩ := hd
  have ho : Odd (m/2) := Nat.odd_iff.mpr (by omega)
  rw [ht] at ho
  have hexp : m = (2*d)*t := by rw [mul_assoc, ← ht]; omega
  rw [hexp, pow_mul]
  have hp := (Nat.odd_mul.mp ho).2.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  rw [one_pow] at hp
  exact hsmall.trans hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem binary_divisor_exclusions {m : ℕ} {P : Finset ℕ}
    (hm : m % 4 = 2) (h13 : 13 ∉ P)
    (seed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ 2^m+1 → p ∈ P)
    (shift : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → ∀ q ∈ P, p ∣ q+1 → p ∈ P)
    (unique : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 →
      ∀ q ∈ P, ∀ t ∈ P, p ∣ q+1 → p ∣ t+1 → q = t)
    (disjoint : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 →
      p ∣ 2^m+1 → ∀ q ∈ P, ¬ p ∣ q+1)
    (square : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 →
      ∀ q ∈ P, ¬ p*p ∣ q+1)
    (h5 : 5 ∣ 2^m+1) :
    ∀ d ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ), ¬ d ∣ m/2 := by
  have hfive := seed 5 (by decide) (by decide) (by decide) h5
  intro d hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hdiv
    have q0 := seed 13 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 13 ∣ 2 ^ (2*3) + 1))
    exact h13 q0
  · intro hdiv
    have q0 := seed 41 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 41 ∣ 2 ^ (2*5) + 1))
    have q1 := shift 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact (by decide : 41 ≠ 5) (unique 3 (by decide) (by decide) (by decide)
      _ q0 _ hfive (by decide) (by decide))
  · intro hdiv
    have q0 := seed 29 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 29 ∣ 2 ^ (2*7) + 1))
    have q1 := shift 5 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact disjoint 5 (by decide) (by decide) (by decide) h5 _ q0 (by decide)
  · intro hdiv
    have q0 := seed 397 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 397 ∣ 2 ^ (2*11) + 1))
    have q1 := shift 199 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact square 5 (by norm_num) (by decide) (by decide) _ q1 (by decide)
  · intro hdiv
    have q0 := seed 53 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 53 ∣ 2 ^ (2*13) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 137 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 137 ∣ 2 ^ (2*17) + 1))
    have q1 := shift 23 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    have q2 := shift 3 (by norm_num) (by decide) (by decide) _ q1 (by decide)
    exact (by decide : 23 ≠ 5) (unique 3 (by decide) (by decide) (by decide)
      _ q1 _ hfive (by decide) (by decide))
  · intro hdiv
    have q0 := seed 229 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 229 ∣ 2 ^ (2*19) + 1))
    have q1 := shift 23 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    have q2 := shift 3 (by norm_num) (by decide) (by decide) _ q1 (by decide)
    exact (by decide : 23 ≠ 5) (unique 3 (by decide) (by decide) (by decide)
      _ q1 _ hfive (by decide) (by decide))
  · intro hdiv
    have q0 := seed 277 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 277 ∣ 2 ^ (2*23) + 1))
    have q1 := shift 139 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    have q2 := shift 5 (by norm_num) (by decide) (by decide) _ q1 (by decide)
    exact disjoint 5 (by decide) (by decide) (by decide) h5 _ q1 (by decide)
  · intro hdiv
    have q0 := seed 536903681 prime_536903681 (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 536903681 ∣ 2 ^ (2*29) + 1))
    exact square 7 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 5581 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 5581 ∣ 2 ^ (2*31) + 1))
    have q1 := shift 2791 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    have q2 := shift 349 (by norm_num) (by decide) (by decide) _ q1 (by decide)
    exact square 5 (by norm_num) (by decide) (by decide) _ q2 (by decide)
  · intro hdiv
    have q0 := seed 149 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 149 ∣ 2 ^ (2*37) + 1))
    exact square 5 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 10169 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 10169 ∣ 2 ^ (2*41) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 173 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 173 ∣ 2 ^ (2*43) + 1))
    have q1 := shift 29 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    have q2 := shift 5 (by norm_num) (by decide) (by decide) _ q1 (by decide)
    exact disjoint 5 (by decide) (by decide) (by decide) h5 _ q1 (by decide)
  · intro hdiv
    have q0 := seed 3761 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 3761 ∣ 2 ^ (2*47) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 15358129 prime_15358129 (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 15358129 ∣ 2 ^ (2*53) + 1))
    have q1 := shift 1535813 prime_1535813 (by decide) (by decide) _ q0 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) _ q1 (by decide)
  · intro hdiv
    have q0 := seed 1181 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 1181 ∣ 2 ^ (2*59) + 1))
    have q1 := shift 197 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) _ q1 (by decide)
  · intro hdiv
    have q0 := seed 733 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 733 ∣ 2 ^ (2*61) + 1))
    have q1 := shift 367 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    have q2 := shift 23 (by norm_num) (by decide) (by decide) _ q1 (by decide)
    have q3 := shift 3 (by norm_num) (by decide) (by decide) _ q2 (by decide)
    exact (by decide : 23 ≠ 5) (unique 3 (by decide) (by decide) (by decide)
      _ q2 _ hfive (by decide) (by decide))
  · intro hdiv
    have q0 := seed 269 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 269 ∣ 2 ^ (2*67) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 569 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 569 ∣ 2 ^ (2*71) + 1))
    have q1 := shift 19 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    have q2 := shift 5 (by norm_num) (by decide) (by decide) _ q1 (by decide)
    exact disjoint 5 (by decide) (by decide) (by decide) h5 _ q1 (by decide)
  · intro hdiv
    have q0 := seed 293 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 293 ∣ 2 ^ (2*73) + 1))
    exact square 7 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 317 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 317 ∣ 2 ^ (2*79) + 1))
    have q1 := shift 53 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) _ q1 (by decide)
  · intro hdiv
    have q0 := seed 997 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 997 ∣ 2 ^ (2*83) + 1))
    have q1 := shift 499 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact square 5 (by norm_num) (by decide) (by decide) _ q1 (by decide)
  · intro hdiv
    have q0 := seed 1069 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 1069 ∣ 2 ^ (2*89) + 1))
    have q1 := shift 107 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) _ q1 (by decide)
  · intro hdiv
    have q0 := seed 389 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 389 ∣ 2 ^ (2*97) + 1))
    have q1 := shift 13 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact h13 q1
  · intro hdiv
    have q0 := seed 809 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 809 ∣ 2 ^ (2*101) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 41201 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 41201 ∣ 2 ^ (2*103) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 857 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 857 ∣ 2 ^ (2*107) + 1))
    have q1 := shift 13 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact h13 q1
  · intro hdiv
    have q0 := seed 5669 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 5669 ∣ 2 ^ (2*109) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 58309 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 58309 ∣ 2 ^ (2*113) + 1))
    exact square 7 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 509 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by decide : 509 ∣ 2 ^ (2*127) + 1))
    have q1 := shift 17 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) _ q1 (by decide)
  · intro hdiv
    have q0 := seed 269665073 prime_269665073 (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by
        rw [show 2*131 = 150+112 from by decide, pow_add]
        decide : 269665073 ∣ 2 ^ (2*131) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 189061 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by
        rw [show 2*137 = 150+124 from by decide, pow_add]
        decide : 189061 ∣ 2 ^ (2*137) + 1))
    have q1 := shift 94531 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    have q2 := shift 23633 (by norm_num) (by decide) (by decide) _ q1 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) _ q2 (by decide)
  · intro hdiv
    have q0 := seed 557 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by
        rw [show 2*139 = 150+128 from by decide, pow_add]
        decide : 557 ∣ 2 ^ (2*139) + 1))
    exact square 3 (by norm_num) (by decide) (by decide) _ q0 (by decide)
  · intro hdiv
    have q0 := seed 1789 (by norm_num) (by decide) (by decide)
      (seed_of_odd_index hm hdiv (by
        rw [show 2*149 = 150+148 from by decide, pow_add]
        decide : 1789 ∣ 2 ^ (2*149) + 1))
    have q1 := shift 179 (by norm_num) (by decide) (by decide) _ q0 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) _ q1 (by decide)

set_option maxRecDepth 12000 in
theorem binary_divisor_lower_bound {m : ℕ} (hm : m % 4 = 2)
    (hs : ∀ d ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ), ¬ d ∣ m/2) :
    ∀ p : ℕ, p.Prime → p ∣ m/2 → 151 ≤ p := by
  intro p hp hdiv
  by_contra! h
  have hne : p ≠ 2 := by
    rintro rfl
    omega
  have cert : ∀ p : Fin 151, (p : ℕ).Prime → (p : ℕ) ≠ 2 →
      (p : ℕ) ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ) := by decide
  exact hs p (cert ⟨p,h⟩ hp hne) hdiv


theorem binary_half_ne_one {m e : ℕ} {P : Finset ℕ} (hm : m % 4 = 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (E : (2 ^ m + 1) * (1+11^e) * ∏ p ∈ P, (p+1) =
      2 ^ (m+1) * 11^e * ∏ p ∈ P, p) : m/2 ≠ 1 := by
  classical
  intro hone
  have hm2 : m = 2 := by omega
  have hodd : Odd (11^e : ℕ) := (by decide : Odd (11 : ℕ)).pow
  have h2 : 2 ∣ (1+11^e : ℕ) := by
    obtain ⟨k,hk⟩ := hodd
    omega
  have h8 : 8 ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.mul_prod_erase _ (fun p : ℕ => p+1) h3]
    have hf : 5 ∈ P.erase 3 := Finset.mem_erase.mpr ⟨(by decide : 5 ≠ 3), h5⟩
    exact mul_dvd_mul (by decide : 4 ∣ 3+1)
      ((by decide : 2 ∣ 5+1).trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hf))
  have h16 : 16 ∣ (2 ^ m + 1) * (1+11^e) * ∏ p ∈ P, (p+1) :=
    mul_dvd_mul (dvd_mul_of_dvd_right h2 _) h8
  rw [E, hm2, show (2 : ℕ) ^ (2+1) = 8 from by decide] at h16
  have hdiv : 2 ∣ 11^e * ∏ p ∈ P, p :=
    Nat.dvd_of_mul_dvd_mul_left (k := 8) (by decide)
      (by simpa only [mul_assoc] using h16)
  have oddprod (Q : Finset ℕ) (hQ : Q ⊆ P) : Odd (∏ p ∈ Q, p) := by
    induction Q using Finset.induction_on with
    | empty => simp
    | insert p Q hp ih =>
      rw [Finset.prod_insert hp]
      have pp := hP p (hQ (Finset.mem_insert_self _ _))
      exact (pp.1.odd_of_ne_two pp.2).mul
        (ih (fun q hq => hQ (Finset.mem_insert_of_mem hq)))
  obtain ⟨k,hk⟩ := hodd.mul (oddprod P (fun _ h => h))
  omega

theorem composite_half_lower_bound {q : ℕ} (h0 : 0 < q) (h1 : q ≠ 1)
    (hc : ¬ q.Prime) (hl : ∀ p : ℕ, p.Prime → p ∣ q → 151 ≤ p) : 151^2 ≤ q := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨r, hr⟩ := hpd
  have hr1 : r ≠ 1 := by
    rintro rfl
    exact hc (by simpa [hr] using hp)
  obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd hr1
  have hr0 : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    simp [hz] at hr
    omega
  have hrd : r ∣ q := by rw [hr]; exact dvd_mul_left _ _
  have hrl := (hl t ht (htd.trans hrd)).trans (Nat.le_of_dvd hr0 htd)
  calc
    151^2 = 151*151 := pow_two _
    _ ≤ p*r := Nat.mul_le_mul (hl p hp ⟨r, hr⟩) hrl
    _ = q := hr.symm


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts five_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu h6 he hm h20 h28 h7 h13 hs
  obtain ⟨h11n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h11f : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, h11n, hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one hn h11f (by decide) hsimp
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + 11 ^ n.factorization 11) *
      ∏ p ∈ P, (p + 1) = 2 ^ (n.factorization 2 + 1) *
      11 ^ n.factorization 11 * ∏ p ∈ P, p at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := prime_dvd_prime_pow (e := n.factorization 11) (z := 11) (by decide)
  obtain ⟨shift, seed, uniq, disj, _, sq, _, _⟩ := facts hP hK E
  have hnz {p : ℕ} (hp : p ≠ 11) : p ∉ ({11} : Finset ℕ) :=
    fun h => hp (Finset.mem_singleton.mp h)
  have h13P : 13 ∉ P := by
    intro hp
    exact h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))
  have h5 := five_dvd_two_pow_add_one hm
  have h5P := seed 5 (by decide) (by decide) (by decide) h5
  have h3P := shift 3 (by decide) (by decide) (by decide) 5 h5P (by decide)
  have sieve := binary_divisor_exclusions hm h13P
    (fun p hp h2 h11 => seed p hp h2 (hnz h11))
    (fun p hp h2 h11 => shift p hp h2 (hnz h11))
    (fun p hp h2 h11 => uniq p hp h2 (hnz h11))
    (fun p hp h2 h11 => disj p hp h2 (hnz h11))
    (fun p hp h2 h11 => sq p hp h2 (hnz h11)) h5
  have lower := binary_divisor_lower_bound hm sieve
  by_cases hp : (padicValNat 2 n / 2).Prime
  · exact (hA n hn hu h6 he hm h20 h28 h7 h13 hs hp
      (lower _ hp (dvd_refl _))).trans (le_max_left _ _)
  · have one := binary_half_ne_one hm hP h3P h5P E
    have pos : 0 < padicValNat 2 n / 2 := by omega
    have large := composite_half_lower_bound pos one hp lower
    exact (hB n hn hu h6 he hm h20 h28 h7 h13 hs hp large lower).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2
