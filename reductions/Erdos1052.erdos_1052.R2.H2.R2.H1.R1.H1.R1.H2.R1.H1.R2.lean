import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1
-- Credit: @survexman

/-!
Split on the fixed odd powerful core c.

For c = 1 the number 2^a * prod S is a unitary perfect number with squarefree odd part.
S. W. Graham, Unitary perfect numbers with squarefree odd part, Fibonacci Quarterly 27 (1989),
no. 4, 317-322, proves that 6, 60 and 87360 are the only such numbers, so this case is a
theorem of the literature (stated here without the range condition on S and in closed form).

For c > 1 the statement is not vacuous: a = 18, c = 5^4,
S = {3, 7, 11, 13, 19, 37, 79, 109, 157, 313} (the fifth unitary perfect number) satisfies
every hypothesis, with odd part 9 of the exponent composite.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (split_core_sum)

/-- Graham's case: trivial core, the odd part of the number is squarefree. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    5 ≤ a → 4 ≤ S.card → (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    (1 + 2 ^ a) * (∏ q ∈ S, (1 + q)) = 2 ^ (a + 1) * (∏ q ∈ S, q) →
    a.divMaxPow 2 ≠ 1 → ¬ (a.divMaxPow 2).Prime → S.card ≤ K

/-- The remaining case: a nontrivial odd powerful core. -/
def H2 : Prop :=
  ∀ c : ℕ, 1 < c → Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      a.divMaxPow 2 ≠ 1 → ¬ (a.divMaxPow 2).Prime → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro graham rest c odd core
  by_cases hc : c = 1
  · subst hc
    obtain ⟨K, bound⟩ := graham
    refine ⟨K, ?_⟩
    intro a S b u amin cards _ primes balance notOne notPrime
    have balance' : (∏ q ∈ (2 ^ a * 1).primeFactors, (1 + q ^ (2 ^ a * 1).factorization q)) *
        (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * 1)) * (∏ q ∈ S, q) := balance
    rw [split_core_sum (by omega) odd_one] at balance'
    simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one] at balance'
    refine bound a S amin cards ?_ ?_ notOne notPrime
    · intro q hq
      have hp := primes q hq
      refine ⟨hp.1, ?_⟩
      rintro rfl
      exact hp.2 (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) 1)
    · rw [balance', pow_succ]
      ring
  · have pos : 1 < c := by
      have := odd.pos
      omega
    exact rest c pos odd core

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R2
