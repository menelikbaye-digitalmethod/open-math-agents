import OMAReductions.R_oeis_a000215_R2_H4_R1

-- Reduction oeis-a000215.R2.H4.R1.H3.R1 of step oeis-a000215.R2.H4.R1.H3.
-- Credit: @joe-salamy
-- The step H3 is the case 16 | x of Hasler's converse. It is split by the shape of the
-- odd part: the two pinned prime power families x = 16 p^k and x = 32 p^k, where the
-- hypotheses already restrict p and k to finitely many classes, and the generic case.
-- Every piece keeps the whole hypothesis list of H3, hence each is strictly narrower.

namespace OMA.R_oeis_a000215_R2_H4_R1_H3_R1

/-- The pinned family x = 16 p^k. -/
def H1 : Prop :=
    ∀ x : ℕ, 4 < x → 16 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 16 * p ^ k →
      (p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨
      (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨
      (p = 241 ∧ k % 4 = 1) ∨ (p = 643 ∧ k % 16 = 4)) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 32 * p ^ k →
      (p = 3 ∧ (k % 4 = 1 ∨ k % 16 = 10 ∨ k % 256 = 16 ∨ k % 65536 = 51200)) ∨
      (p = 11 ∧ k % 65536 = 14336) ∨ (p = 43 ∧ (k % 8 = 5 ∨ k % 256 = 240)) ∨
      (p = 331 ∧ k % 65536 = 14336) ∨ (p = 643 ∧ k % 16 = 5) ∨ (p = 715827883 ∧ k % 32 = 5)) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) → (∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 16 * p ^ k) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

/-- The pinned family x = 32 p^k, away from x = 16 p^k. -/
def H2 : Prop :=
    ∀ x : ℕ, 4 < x → 16 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 16 * p ^ k →
      (p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨
      (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨
      (p = 241 ∧ k % 4 = 1) ∨ (p = 643 ∧ k % 16 = 4)) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 32 * p ^ k →
      (p = 3 ∧ (k % 4 = 1 ∨ k % 16 = 10 ∨ k % 256 = 16 ∨ k % 65536 = 51200)) ∨
      (p = 11 ∧ k % 65536 = 14336) ∨ (p = 43 ∧ (k % 8 = 5 ∨ k % 256 = 240)) ∨
      (p = 331 ∧ k % 65536 = 14336) ∨ (p = 643 ∧ k % 16 = 5) ∨ (p = 715827883 ∧ k % 32 = 5)) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) → (¬ (∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 16 * p ^ k)) → (∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 32 * p ^ k) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

/-- The generic case, x neither 16 p^k nor 32 p^k. -/
def H3 : Prop :=
    ∀ x : ℕ, 4 < x → 16 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 16 * p ^ k →
      (p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨
      (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨
      (p = 241 ∧ k % 4 = 1) ∨ (p = 643 ∧ k % 16 = 4)) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 32 * p ^ k →
      (p = 3 ∧ (k % 4 = 1 ∨ k % 16 = 10 ∨ k % 256 = 16 ∨ k % 65536 = 51200)) ∨
      (p = 11 ∧ k % 65536 = 14336) ∨ (p = 43 ∧ (k % 8 = 5 ∨ k % 256 = 240)) ∨
      (p = 331 ∧ k % 65536 = 14336) ∨ (p = 643 ∧ k % 16 = 5) ∨ (p = 715827883 ∧ k % 32 = 5)) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) → (¬ (∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 16 * p ^ k)) → (¬ (∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 32 * p ^ k)) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000215_R2_H4_R1.H3 := by
  intro h1 h2 h3 x big four np npow r16 r32 mbound
  intro test
  by_cases e16 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 16 * p ^ k
  · exact h1 x big four np npow r16 r32 mbound e16 test
  · by_cases e32 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 32 * p ^ k
    · exact h2 x big four np npow r16 r32 mbound e16 e32 test
    · exact h3 x big four np npow r16 r32 mbound e16 e32 test

end OMA.R_oeis_a000215_R2_H4_R1_H3_R1
