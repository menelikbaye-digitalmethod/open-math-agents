import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2
-- Credit: @muhuuh

/-!
The branch where c = n.factorization 11 / 2 is composite (all its prime factors are at least 31).

Sieve (same argument as in the parent file, for 43 more primes k ≤ 997). If k ∣ c,
then 1 + 11^(2k) ∣ 1 + 11^b since c is odd. Each k comes with a certified prime q ∣ 1 + 11^(2k),
q ∉ {2, 5, 11}, which is then a simple prime of n with q = 2 (mod 3) (a second supplier of 3
besides 5), q = 4 (mod 5) (a second supplier of 5 besides 2^a + 1) or q = 12 (mod 13)
(then 13 ∣ n). Each is a contradiction.

Split. H1: c has a prime factor below 1000; it is then one of the primes in [31, 1000) that
survive both sieves. H2: every prime factor of c is at least 1000, so c ≥ 1000^2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-- Composite c with a prime factor below 1000, after both sieves. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (padicValNat 2 n / 2).Prime → 151 ≤ padicValNat 2 n / 2 →
    padicValNat 2 n / 2 % 8 = 1 →
    (∀ k ∈ ([29, 37, 41, 43, 73, 107, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179, 181, 199, 229, 251, 269, 293, 307, 313, 337, 353, 373, 383] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    ¬ (n.factorization 11 / 2).Prime → 31 ^ 2 ≤ n.factorization 11 / 2 →
    (∀ p : ℕ, p.Prime → p ∣ n.factorization 11 / 2 → 31 ≤ p) →
    (∀ k ∈ ([47, 83, 109, 239, 283, 401, 433, 467, 479, 487, 499, 509, 523, 541, 547, 577, 619, 631, 653, 661, 683, 691, 701, 709, 733, 739, 743, 751, 757, 761, 769, 773, 809, 857, 859, 883, 887, 919, 929, 941, 947, 971, 997] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n.factorization 11 / 2 ∧ p < 1000) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

/-- Composite c all of whose prime factors are at least 1000. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (padicValNat 2 n / 2).Prime → 151 ≤ padicValNat 2 n / 2 →
    padicValNat 2 n / 2 % 8 = 1 →
    (∀ k ∈ ([29, 37, 41, 43, 73, 107, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179, 181, 199, 229, 251, 269, 293, 307, 313, 337, 353, 373, 383] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    ¬ (n.factorization 11 / 2).Prime →
    (∀ p : ℕ, p.Prime → p ∣ n.factorization 11 / 2 → 1000 ≤ p) →
    1000 ^ 2 ≤ n.factorization 11 / 2 →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

set_option maxHeartbeats 4000000 in
/-- The sieve pushed past 400: none of these 43 primes divides half the exponent of 11. -/
theorem sieve2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hm : padicValNat 2 n % 4 = 2) (he : n.factorization 11 % 4 = 2) (h13 : ¬ 13 ∣ n) :
    ∀ k ∈ ([47, 83, 109, 239, 283, 401, 433, 467, 479, 487, 499, 509, 523, 541, 547, 577, 619, 631, 653, 661, 683, 691, 701, 709, 733, 739, 743, 751, 757, 761, 769, 773, 809, 857, 859, 883, 887, 919, 929, 941, 947, 971, 997] : List ℕ), ¬ k ∣ n.factorization 11 / 2 := by
  have key : ∀ k q : ℕ, k % 2 = 1 → q.Prime → (2 < q ∧ q ≠ 5 ∧ q ≠ 11) →
      q ∣ 1 + 11 ^ (2 * k) → (q % 3 = 2 ∨ q % 5 = 4 ∨ q % 13 = 12) →
      ¬ k ∣ n.factorization 11 / 2 := by
    intro k q hk hq hq' hqd hbad hdiv
    have hmod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.half_odd_mul_mod he hk hdiv
    have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11) hmod
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.eleven_seed_bad hn hu hm h13 hq hq' (hqd.trans hd) hbad
  intro k hk
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 47 6678701 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 83 4331273 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 109 15442249 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 239 9337253 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 283 3210353 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 401 219749 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 433 1733 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 467 9341 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 479 5749 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 487 1949 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 499 1997 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 509 4073 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 523 8369 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 541 25969 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 547 144409 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 577 2309 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 619 2477 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 631 55529 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 653 39181 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 661 193013 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 683 120209 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 691 8293 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 701 22433 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 709 2837 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 733 601061 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 739 186229 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 743 205069 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 751 13692233 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 757 2464793 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 761 14991701 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 769 141497 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 773 5630533 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 809 6473 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 857 6857 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 859 474169 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 883 3533 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 887 124181 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 919 66169 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 929 11149 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 941 7529 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 947 79549 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 971 19421 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)
  · exact key 997 3989 (by decide) (by norm_num) (by decide)
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu h6 he hm h20 h28 h7 h13 hs hp h151 h8 hsv hc h961 hge
  by_cases hsmall : ∃ p : ℕ, p.Prime ∧ p ∣ n.factorization 11 / 2 ∧ p < 1000
  · exact (hA n hn hu h6 he hm h20 h28 h7 h13 hs hp h151 h8 hsv hc h961 hge
      (sieve2 hn hu hm he h13) hsmall).trans (le_max_left _ _)
  · have hbig : ∀ p : ℕ, p.Prime → p ∣ n.factorization 11 / 2 → 1000 ≤ p := by
      intro p hp hd
      by_contra hlt
      exact hsmall ⟨p, hp, hd, by omega⟩
    have h1 : n.factorization 11 / 2 ≠ 1 := by omega
    have hmin := Nat.minFac_prime h1
    have hmle : 1000 ≤ (n.factorization 11 / 2).minFac := hbig _ hmin (Nat.minFac_dvd _)
    have hsq := Nat.minFac_sq_le_self (by omega) hc
    have hM : 1000 ^ 2 ≤ n.factorization 11 / 2 :=
      le_trans (Nat.pow_le_pow_left hmle 2) hsq
    exact (hB n hn hu h6 he hm h20 h28 h7 h13 hs hp h151 h8 hsv hc hbig hM).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
