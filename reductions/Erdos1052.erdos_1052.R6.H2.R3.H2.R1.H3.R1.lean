import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R1

-- Control the dyadic exponent using the two odd-prime budgets.
def H1 : Prop :=
  ∀ B R : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → n.factorization 3 ≤ B →
    (((n.primeFactors.erase 2).erase 3).filter (fun p =>
      1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R →
    n.factorization 2 ≤ A

-- Each shifted odd prime power in the unitary divisor product is even.
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1.H3 := by
  intro cap count B R
  obtain ⟨A, hA⟩ := cap B R
  refine ⟨A + 1, ?_⟩
  intro n hn h3 h5 hb hr
  have sub : n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1) ⊆
      n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hp, hmod, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨by omega, hp⟩
  exact (Finset.card_le_card sub).trans ((count n hn).trans
    (Nat.add_le_add_right (hA n hn h3 h5 hb hr) 1))

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R1
