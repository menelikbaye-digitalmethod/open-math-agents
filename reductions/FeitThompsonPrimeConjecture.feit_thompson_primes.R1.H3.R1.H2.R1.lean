import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1

-- Reduction FeitThompsonPrimeConjecture.feit_thompson_primes.R1.H3.R1.H2.R1 of step FeitThompsonPrimeConjecture.feit_thompson_primes.R1.H3.R1.H2
-- Credit: @Oceanswave

/-!
# Division-Free Odd-Prime Geometric-Sum Reduction of the Feit–Thompson Prime Conjecture (`FeitThompsonPrimeConjecture`)

Rules out `p = 2` in `OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1.H2` (any
prime `q > 2` is odd, forcing `q % 2 = 1` and contradicting `q % p ≠ 1`) to obtain `3 ≤ p`, and
eliminates both integer divisions `(q ^ p - 1) / (q - 1)` and `(p ^ q - 1) / (p - 1)` via the
exact geometric sums `∑ i ∈ Finset.range p, q ^ i` and `∑ j ∈ Finset.range q, p ^ j`.
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1

def H1 : Prop :=
  (∀ (p q : ℕ), 3 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ ∑ i ∈ Finset.range p, q ^ i → q ∣ r - 1) →
    ¬ (∑ i ∈ Finset.range p, q ^ i) ∣ (∑ j ∈ Finset.range q, p ^ j)) →
  (∀ (p q : ℕ), p.Prime → q.Prime → p < q → q % p ≠ 1 → ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ (q ^ p - 1) / (q - 1) → q ∣ r - 1) →
    ¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1))

def H2 : Prop :=
  ∀ (p q : ℕ), 3 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ ∑ i ∈ Finset.range p, q ^ i → q ∣ r - 1) →
    ¬ (∑ i ∈ Finset.range p, q ^ i) ∣ (∑ j ∈ Finset.range q, p ^ j)

theorem main : H1 → H2 → OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1
