import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2

open scoped ArithmeticFunction.Omega

/-- Each prime power dividing a contributes all of its lower powers as
divisors, so bounded divisor count controls multiplicities on a finite support. -/
def H1 : Prop :=
  ∀ P D : ℕ, {a : ℕ | 0 < a ∧ a.divisors.card ≤ D ∧
    ∀ r ∈ a.primeFactors, r ≤ P}.Finite

/-- At a fixed core, bound the prime indices dividing an admissible odd
binary exponent. For each such index r, the seed 2^r+1 divides 2^a+1. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ P : ℕ, ∀ a : ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
      Odd a → a.divisors.card-1 ≤ Ω (c/c.gcd (3*C)) → 5 ≤ a →
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ r ∈ a.primeFactors, r ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12.H2 := by
  intro finiteSmooth primeBound c hc powerful
  obtain ⟨P, hP⟩ := primeBound c hc powerful
  let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
  apply (finiteSmooth P (Ω (c/c.gcd (3*C)) + 1)).subset
  rintro a ⟨odd, count, large, S, card, interval, primes, balance⟩
  exact ⟨odd.pos, by change a.divisors.card ≤ Ω (c/c.gcd (3*C)) + 1; dsimp only [C] at *; omega,
    hP a odd count large S card interval primes balance⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2
