import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H3.R2 of step Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2

/-- Above the exceptional exponent six, a primitive divisor detects the
full three-part of an odd exponent in the order of the base. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Prime p → Odd e → 2 ≤ padicValNat 3 e →
    ∃ q : ℕ, Nat.Prime q ∧ q ∣ p ^ e + 1 ∧
      orderOf (p : ZMod q) = 2 * 3 ^ padicValNat 3 e

/-- Bound the levels of pure twice-three-power orders occurring at
prime divisors of a unitary divisor-sum factor. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) →
      ∀ q k : ℕ, Nat.Prime q → q ∣ p ^ n.factorization p + 1 →
        orderOf (p : ZMod q) = 2 * 3 ^ k → k ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H3 := by
  rintro h ⟨C, hC⟩
  refine ⟨max 1 C, ?_⟩
  intro n hn p hp hr he
  by_cases hk : 2 ≤ padicValNat 3 (n.factorization p)
  · obtain ⟨q, hq, hd, ho⟩ := h p _ (Nat.prime_of_mem_primeFactors hp) he hk
    exact (hC n hn p hp hr he q _ hq hd ho).trans (le_max_right _ _)
  · exact le_trans (by omega : padicValNat 3 (n.factorization p) ≤ 1) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2
