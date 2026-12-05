import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @lokyll-social

/-!
# Splitting the isolated-prime bound into a valuation bound and an estimate

Write `a = padicValNat 2 n` and call a prime factor `p` of the seed
`2 ^ a + 1` isolated when it lies above the cutoff `B`, is `1` modulo `12`,
occurs to the first power in `n`, and divides no factor `1 + z ^ e` coming
from an odd prime power component of `n`.

The target H2 asks for one constant `C`, depending only on `B`, bounding the
product of the isolated primes by `C * 2 ^ (a / 2)` uniformly over the whole
branch. Two facts split this cleanly:

* If `a ≤ A` then the isolated product is at most `(2 ^ A + 1) * 2 ^ (a / 2)`:
  the isolated product divides the seed `2 ^ a + 1` (a product of distinct
  prime factors of the seed), and `2 ^ a + 1 ≤ (2 ^ A + 1) * 2 ^ (a / 2)`.
  This is H2 below; it is proved in the team notes for this step
  (lemma `isolated_of_bounded_val`, compiled with only the standard axioms).

* Conversely, an isolated bound with constant `C` bounds `a` itself:
  the seed splits as a smooth part dividing `(2 ^ (2 * B !) - 1) * a`
  (upstream `smooth_seed_part_dvd`, using `large_seed_prime`) times the
  isolated product, and `valuation_bound_of_seed_bound` then gives
  `a ≤ 8 * ((2 ^ (2 * B !) - 1) * C)`. So a uniform isolated bound and a
  uniform valuation bound are equivalent here, and the whole difficulty of
  the target is the uniform valuation bound, H1 below.

Neither hypothesis mentions the other or the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2

-- Uniform bound on the 2-adic valuation over the branch, for each cutoff B.
def H1 : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B) →
    padicValNat 2 n ≤ A

-- A bounded 2-adic valuation gives the isolated product bound.
def H2 : Prop :=
  ∀ B A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B) →
    padicValNat 2 n ≤ A →
    (∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors with B < p ∧ p % 12 = 1 ∧
      n.factorization p = 1 ∧ (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z), p) ≤
        (2 ^ A + 1) * 2 ^ (padicValNat 2 n / 2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 B
  obtain ⟨A, hA⟩ := h1 B
  refine ⟨2 ^ A + 1, ?_⟩
  intro n hn S hS hcard hnonadm hthree he hwit hsrc hcut
  exact h2 B A n hn S hS hcard hnonadm hthree he hwit hsrc hcut
    (hA n hn S hS hcard hnonadm hthree he hwit hsrc hcut)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2
