import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R3.H3.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R3.H3
-- Credit: @Lenqth

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3_H3_R1

/-- Every simple donor of `q` consumes at least one unit of the `q`-adic
valuation budget of a unitary-perfect number. -/
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    q ∣ c → (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q

/-- The residual uniformity problem: the exponent of each fixed prime in the
repeated odd core is uniformly bounded on this branch. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → q.Prime → q ∣ c → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3.H3 := by
  intro hdonor hexponent _ _ q
  obtain ⟨E, hE⟩ := hexponent q
  refine ⟨E, fun n hn => ?_⟩
  dsimp only
  intro hcard hq hqc
  exact (hdonor n q hn hq hqc).trans (hE n hn hcard hq hqc)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3_H3_R1
