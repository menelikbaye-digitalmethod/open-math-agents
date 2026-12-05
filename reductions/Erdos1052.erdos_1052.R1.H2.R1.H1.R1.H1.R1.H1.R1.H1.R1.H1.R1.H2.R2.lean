import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# A cyclotomic obstruction for the exponent divisible by three

For odd a = 3d with d at least three, the factor
((2^d)^2 - 2^d + 1)/3 of 2^a + 1 is one modulo three and three modulo eight.
All its prime factors are one or three modulo eight by the supplement for -2.
Thus it requires a prime other than three that is three modulo eight.

The other branch uses the cancellation of the nine forced simple primes and
its single residual factor of three. Credit for the forced primes and
normalization belongs to npnelson.
-/

-- uses note #207140
-- uses note #209413
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem prod_mod_eight (xs : List ℕ) (h : ∀ q ∈ xs, q % 8 = 1) :
    xs.prod % 8 = 1 := by
  induction xs with
  | nil => decide
  | cons q qs ih =>
    rw [List.prod_cons, Nat.mul_mod, h q (by simp), ih (fun p hp => h p (by simp [hp]))]

private theorem prime_classes {a q : ℕ} (ha : a % 2 = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hq2).mp
  obtain ⟨k, hk⟩ : ∃ k, a = k + k + 1 := ⟨a / 2, by omega⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  rw [hk, pow_succ, pow_add] at hz
  refine ⟨(2 : ZMod q) ^ k * 2, ?_⟩
  linear_combination -2 * hz

private theorem cyclotomic_prime {a : ℕ} (hodd : a % 2 = 1) (hlarge : 9 ≤ a)
    (hthree : 3 ∣ a) : ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ q % 8 = 3 ∧ q ≠ 3 := by
  obtain ⟨d, hd⟩ := hthree
  have hdodd : d % 2 = 1 := by omega
  have hpow := three_dvd_two_pow_add_one hdodd
  let k := 2 ^ d / 3
  have ht : 2 ^ d = 3 * k + 2 := by dsimp [k]; omega
  let y := 3 * k * k + 3 * k + 1
  have hy3 : y % 3 = 1 := by
    dsimp [y]
    rw [show 3 * k * k + 3 * k + 1 = 3 * (k * k + k) + 1 by ring]
    omega
  have hpoly : 3 * y + 2 ^ d = (2 ^ d) * (2 ^ d) + 1 := by
    dsimp only [y]
    rw [ht]
    ring
  have h8 : 8 ∣ 2 ^ d := pow_dvd_pow 2 (by omega : 3 ≤ d)
  obtain ⟨s, hs⟩ := h8
  have hy8 : y % 8 = 3 := by
    rw [hs, show 8 * s * (8 * s) = 8 * (8 * s * s) by ring] at hpoly
    omega
  have hydvd : y ∣ 2 ^ a + 1 := by
    refine ⟨3 * (2 ^ d + 1), ?_⟩
    rw [hd, Nat.mul_comm 3 d, pow_mul, ht]
    dsimp only [y]
    ring
  by_contra! hn
  have hlist : ∀ q ∈ y.primeFactorsList, q % 8 = 1 := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactorsList hq
    have hdiv := Nat.dvd_of_mem_primeFactorsList hq
    have htop := hdiv.trans hydvd
    rcases prime_classes hodd hp (by rintro rfl; omega) htop with h | h
    · exact h
    · have := hn q hp htop h
      subst q
      omega
  have hall := prod_mod_eight y.primeFactorsList hlist
  rw [Nat.prod_primeFactorsList (by omega)] at hall
  omega

/-- Extract the normalized balance in the branch with one unused factor of three. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 5 →
    padicValNat 2 n % 2 = 1 → 367 ∣ n → ¬ 5503 ∣ n → ¬ 3 ∣ padicValNat 2 n →
    ∃ (b : ℕ) (U : Finset ℕ), padicValNat 2 n = 23 + b ∧
      (∀ q ∈ U, q.Prime ∧ q ∉ ({2, 3, 5, 7, 11, 13, 19, 23, 31, 61, 367, 5503} : Finset ℕ)) ∧
      b = ∑ q ∈ U, (q + 1).factorization 2 ∧
      b % 2 = 0 ∧ (∑ q ∈ U, (q + 1).factorization 3) = 1 ∧
      (2 ^ (23 + b) + 1) * (∏ q ∈ U, (q + 1)) =
        2 ^ b * (9 * 367 * 11 * 13 * 19) * ∏ q ∈ U, q

/-- Exclude suppliers congruent to three modulo eight in the saturated branch.
The forced successors of 19, 43 and 367 already supply 5, 11 and 23.
For a remaining simple prime q equal to one modulo three and three modulo
eight, the odd part of q + 1 must have a prime factor equal to two modulo
three. The exceptional forced primes can be checked separately. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 5 →
    padicValNat 2 n % 2 = 1 → 367 ∣ n → ¬ 5503 ∣ n → 3 ∣ padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ 2 ^ (padicValNat 2 n) + 1 → q % 8 = 3 → q = 3

/-- Bound the finite-product models with one remaining factor of three. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ (b : ℕ) (U : Finset ℕ), ¬ 3 ∣ 23 + b →
    ((∀ q ∈ U, q.Prime ∧ q ∉ ({2, 3, 5, 7, 11, 13, 19, 23, 31, 61, 367, 5503} : Finset ℕ)) ∧
      b = ∑ q ∈ U, (q + 1).factorization 2 ∧
      b % 2 = 0 ∧ (∑ q ∈ U, (q + 1).factorization 3) = 1 ∧
      (2 ^ (23 + b) + 1) * (∏ q ∈ U, (q + 1)) =
        2 ^ b * (9 * 367 * 11 * 13 * 19) * ∏ q ∈ U, q) → b ≤ B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro hnorm hsaturated ⟨B, hbound⟩
  refine ⟨23 + B, ?_⟩
  intro n hn hsimple hfive hodd h367 h5503
  by_cases hd : 3 ∣ padicValNat 2 n
  · by_cases hlarge : 9 ≤ padicValNat 2 n
    · obtain ⟨q, hp, hdiv, hmod, hne⟩ := cyclotomic_prime hodd hlarge hd
      exact (hne (hsaturated n hn hsimple hfive hodd h367 h5503 hd q hp hdiv hmod)).elim
    · omega
  · obtain ⟨b, U, heq, hU⟩ := hnorm n hn hsimple hfive hodd h367 h5503 hd
    have hb := hbound b U (by simpa [← heq] using hd) hU
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
