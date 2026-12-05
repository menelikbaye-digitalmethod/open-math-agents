import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1

/-!
# Split the large squarefree counts by the residues modulo three of the prime factors of 2^r+1

Let r be the number of prime factors of a squarefree n. A fixed point forces a
single cycle of primes with 2 * p (f i) + 1 = p i * d i and the product of the
cofactors d i equal to 2^r+1. Modulo three, a cofactor divisible by three can
only be followed by another one unless some cofactor is 2 modulo three. So if
no prime factor of 2^r+1 is 2 modulo three, all r cofactors are divisible by
three, which is impossible since 2^r+1 is below 3^r. This is H1, and it holds
for every r at least 3. It covers for example every r = 3^a * q with a at least 1
and q in 7, 13, 19, 31, 37, 43, 61 (so r = 93, 111, 117, 129, 147, 171, 183, 189, ...).
H2 is the parent hypothesis for the remaining counts.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1

/-- No squarefree fixed point when no prime factor of 2^r+1 is 2 modulo 3. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ n.primeFactors.card + 1 → p % 3 ≠ 2) →
    OeisA245211.a n ≠ n

/-- The remaining counts: some prime factor of 2^r+1 is 2 modulo 3. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 75 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hs h75 hodd hnp
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2
  · exact h2 n hs h75 hodd hnp hex
  · exact h1 n hs (by omega) (fun p hp hd h2 => hex ⟨p, hp, hd, h2⟩)

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1
