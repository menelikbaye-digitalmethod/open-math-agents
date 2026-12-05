import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R3.H2
-- Credit: @Lenqth

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R1

/-- In a unitary-perfect number, the odd-prime valuation contributed by the
`2`-primary component cannot exceed the valuation on the number itself. -/
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    p ∣ 2 ^ n.factorization 2 + 1 →
    (2 ^ n.factorization 2 + 1).factorization p ≤ n.factorization p

/-- The remaining lifting problem after collapsing the minimum to the valuation
of the Fermat-type factor. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ p ∈ R, p ∣ 2 ^ n.factorization 2 + 1 →
      0 < n.factorization 2 →
      2 ^ (padicValNat 2 (n.factorization 2) + 1) ∣ p - 1 →
      p ∣ 2 ^ (n.factorization 2 % (p - 1)) + 1 →
      p ^ (2 ^ n.factorization 2 + 1).factorization p ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3.H2 := by
  rintro hval ⟨M, hM⟩
  refine ⟨M, fun n hn => ?_⟩
  dsimp only
  intro hcard p hpR hpdvd ha hperiod hresidue
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpR).1
  have hp2 : p ≠ 2 := (Finset.mem_filter.mp hpR).2.1
  have hle := hval n p hn hp hp2 hpdvd
  rw [Nat.min_eq_right hle]
  exact hM n hn hcard p hpR hpdvd ha hperiod hresidue

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R1
