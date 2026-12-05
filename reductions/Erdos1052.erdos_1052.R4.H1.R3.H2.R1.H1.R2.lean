import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2

/-- Each counted odd prime supplies a factor of six in the unitary divisor sum.
The adjustment accounts for the prime two and the multiplier in the sum. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    6 ^ ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card - 2) ∣ n

/-- Uniformly exclude a power of six as a divisor of unitary perfect numbers. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 6 ^ k ∣ n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H1 := by
  rintro h ⟨k, hk⟩
  refine ⟨k + 2, fun n hn => ?_⟩
  by_contra! hc
  apply hk n hn
  exact dvd_trans (pow_dvd_pow 6 (by omega)) (h n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2
