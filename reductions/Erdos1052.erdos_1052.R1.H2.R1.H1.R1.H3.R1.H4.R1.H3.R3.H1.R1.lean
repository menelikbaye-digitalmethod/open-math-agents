import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3

/-!
Reduce the uniform seed bound to the dyadic part of the binary exponent and the
individual ineligible prime powers of its odd part. Odd divisibility lifts any
eligible predecessor. The other prime powers divide a common factorial.
-/

-- Credit: @strantalis
-- uses note #228675
-- uses note #231730
-- Parent reduction #43314 by @AlfredMelson.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H1_R1

/-- An eligible prime in the odd part of a divisor supplies its predecessor. -/
private theorem has_predecessor {E o p : ℕ} (positive : 0 < E) (evenE : Even E)
    (oddO : Odd o) (prime : p.Prime) (divides : p ∣ o) (mod3 : p%3=2)
    (fermat : p ∣ 2^E+1) :
    ∃ b q : ℕ, b ≠ 0 ∧ Even b ∧ q.Prime ∧ q ≠ 2 ∧ q%3=2 ∧
      q ∣ 2^b+1 ∧ E*o=b*q := by
  obtain ⟨u,hu⟩ := divides
  have parts := Nat.odd_mul.mp (hu ▸ oddO)
  have n2 : p ≠ 2 := by have h := Nat.odd_iff.mp parts.1; omega
  have nu : u ≠ 0 := by obtain ⟨k,hk⟩ := parts.2; omega
  refine ⟨E*u,p,mul_ne_zero positive.ne' nu,evenE.mul_right _,prime,n2,mod3,fermat.trans ?_,?_⟩
  · simpa only [pow_mul,one_pow] using parts.2.nat_add_dvd_pow_add_pow (x:=2^E) (y:=1)
  · rw [hu]; ring

/-- Under the hypotheses of this branch, bound the full power of two dividing
the binary exponent. The complementary factor is required to be odd. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    ∀ t M : ℕ, Odd M → padicValNat 2 n = 2^t*M → 2^t ≤ B

/-- Bound the full prime powers in the complementary odd factor, only for
primes that cannot supply a predecessor from the dyadic part. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    ∀ t M : ℕ, Odd M → padicValNat 2 n = 2^t*M →
      ∀ p : ℕ, p.Prime → p ∣ M → ¬(p%3=2 ∧ p ∣ 2^(2^t)+1) →
        p^(M.factorization p) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3.H1 := by
  rintro ⟨B,dyadic⟩ ⟨C,primePower⟩
  refine ⟨B*C.factorial,?_⟩
  intro n unit S rep card weight noThree parity large simple evenFactors seed count source
    mod8 small257 small65537 d m oddM exponent nonrepresented
  have nd : d ≠ 0 := by intro h; rw [h,zero_mul] at exponent; omega
  obtain ⟨t,o,oddO,hd⟩ := Nat.exists_eq_two_pow_mul_odd nd
  have split : padicValNat 2 n = 2^t*(o*m) := by rw [exponent,hd,mul_assoc]
  have oddOM : Odd (o*m) := oddO.mul oddM
  have evenE : Even (2^t : ℕ) := by
    apply Nat.not_odd_iff_even.mp
    intro oddE
    have bad : Odd (padicValNat 2 n) := split ▸ oddE.mul oddOM
    rw [Nat.odd_iff] at bad
    omega
  have boundE := dyadic n unit S rep card weight noThree parity large simple evenFactors
    seed count source mod8 small257 small65537 t (o*m) oddOM split
  have boundP := primePower n unit S rep card weight noThree parity large simple evenFactors
    seed count source mod8 small257 small65537 t (o*m) oddOM split
  have nz (v : ℕ) (hv : Odd v) : v ≠ 0 := by obtain ⟨k,hk⟩ := hv; omega
  have divide : o ∣ C.factorial := by
    apply (Nat.factorization_prime_le_iff_dvd (nz o oddO) (Nat.factorial_ne_zero C)).mp
    intro p hp
    by_cases po : p ∣ o
    · have notEligible : ¬(p%3=2 ∧ p ∣ 2^(2^t)+1) := by
        rintro ⟨h3,hf⟩
        exact nonrepresented (hd ▸ has_predecessor (pow_pos (by decide) _) evenE oddO hp po h3 hf)
      have full := boundP p hp (po.trans (dvd_mul_right o m)) notEligible
      have leExp := (Nat.factorization_le_iff_dvd (nz o oddO) (nz _ oddOM)).mpr
        (dvd_mul_right o m)
      have small := (Nat.pow_le_pow_right hp.pos (leExp p)).trans full
      exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero C)).mp
        (Nat.dvd_factorial (pow_pos hp.pos _) small)
    · simp [Nat.factorization_eq_zero_of_not_dvd po]
  rw [hd]
  exact Nat.mul_le_mul boundE (Nat.le_of_dvd (Nat.factorial_pos C) divide)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H1_R1
