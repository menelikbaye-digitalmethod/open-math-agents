import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    (n.primeFactors.filter (fun q => q ≠ p ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ n.factorization p

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 3 →
    2 ≤ n.factorization p →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4.H2 := by
  rintro hval ⟨K, hK⟩
  refine ⟨max 1 K, ?_⟩
  intro n hn hfour p hp hodd hmod _
  by_cases hrep : 2 ≤ n.factorization p
  · exact (hK n hn hfour p hp hodd hmod hrep).trans (Nat.le_max_right _ _)
  · exact (hval n p hn hp hodd).trans
      (le_trans (by omega : n.factorization p ≤ 1) (Nat.le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1
