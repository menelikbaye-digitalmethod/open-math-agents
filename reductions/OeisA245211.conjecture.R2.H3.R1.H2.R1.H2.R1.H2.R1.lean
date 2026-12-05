import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1

/-!
# Separate the counts below 99 and four larger counts from the remaining ones

Below 99 the odd counts that are at least 75 and not prime powers are
75, 77, 85, 87, 91, 93 and 95 (79, 83, 89 and 97 are prime and 81 = 3^4).
H1 covers these counts except 77, without the residue hypothesis on the
prime factors of 2^r+1; H2 is the 77-factor case, which needs a much larger
position search.

For r = 115, 133, 161, 185, 187, 205 and 295, three does not divide r, so
2^r + 1 has a single factor three, and at most three of its prime factors are
2 modulo 3; the cycle of primes modulo three then pins those factors down
(positions zero and one, or one factor at position one and two sharing a
position). H3 covers these seven counts. H4 is the parent hypothesis for the
other counts from 99 on.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-- No squarefree fixed point with an odd, non-prime-power count in [75, 99) other than 77. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 75 ≤ n.primeFactors.card → n.primeFactors.card < 99 →
    n.primeFactors.card ≠ 77 → Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    OeisA245211.a n ≠ n

/-- The squarefree 77-factor case has no fixed point. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 77 →
    OeisA245211.a n ≠ n

/-- No squarefree fixed point with 115, 133, 161, 185, 187, 205 or 295 prime factors. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n →
    (n.primeFactors.card = 115 ∨ n.primeFactors.card = 133 ∨
      n.primeFactors.card = 161 ∨ n.primeFactors.card = 185 ∨
      n.primeFactors.card = 187 ∨ n.primeFactors.card = 205 ∨
      n.primeFactors.card = 295) →
    OeisA245211.a n ≠ n

/-- The remaining counts are at least 99. -/
def H4 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 295 →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hs h75 hodd hnp hex
  by_cases h77 : n.primeFactors.card = 77
  · exact h2 n hs h77
  · by_cases h99 : n.primeFactors.card < 99
    · exact h1 n hs h75 h99 h77 hodd hnp
    · by_cases hc : n.primeFactors.card = 115 ∨ n.primeFactors.card = 133 ∨
          n.primeFactors.card = 161 ∨ n.primeFactors.card = 185 ∨
          n.primeFactors.card = 187 ∨ n.primeFactors.card = 205 ∨
          n.primeFactors.card = 295
      · exact h3 n hs hc
      · push_neg at hc
        exact h4 n hs (by omega) hodd hnp hex hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
          hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
