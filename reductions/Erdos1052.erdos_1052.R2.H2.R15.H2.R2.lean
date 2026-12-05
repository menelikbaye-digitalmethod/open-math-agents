import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2

open scoped ArithmeticFunction.Omega

/-- Bounded prime support and divisor count give a uniform size bound.
Indeed every prime exponent is strictly less than the divisor count. -/
def H1 : Prop :=
  ∀ P T : ℕ, ∃ B : ℕ, ∀ k : ℕ, 0 < k → k.divisors.card ≤ T →
    (∀ p ∈ k.primeFactors, p ≤ P) → k ≤ B

/-- Bound the primes in the half-exponent using the fixed-core balance. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ P : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ p ∈ k.primeFactors, p ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15.H2 := by
  classical
  intro size support c odd powerful
  obtain ⟨P, hP⟩ := support c odd powerful
  let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
  let T := 2*(Ω (c/c.gcd (5*C))+(if 7∣c*C then 0 else 1))+1
  obtain ⟨B, hB⟩ := size P T
  apply (Set.finite_Iic (2*B)).subset
  intro a ha
  obtain ⟨⟨k, ok, rfl, _, _, count⟩, height, S, card, interval, primes, balance⟩ := ha
  exact Nat.mul_le_mul_left 2 (hB k ok.pos count (hP k ok height S card interval primes balance))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2
