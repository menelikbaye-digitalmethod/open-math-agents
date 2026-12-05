import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1

/-!
# Three exclusions above the thirteenth two-adic layer

The parent asks for a uniform bound once the exponent of two in a unitary perfect number
reaches fourteen. Excluding the exponents fourteen, fifteen and seventeen leaves sixteen
and the exponents at least eighteen.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ (n.factorization 2 = 14 ∨ n.factorization 2 = 15 ∨ n.factorization 2 = 17)

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    4 ≤ S.card → R.Nonempty → (n.factorization 2 = 16 ∨ 18 ≤ n.factorization 2) →
      ∀ p ∈ A, w p ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
  rintro h1 ⟨K, h2⟩
  refine ⟨K, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha
  have hex := h1 n hn
  exact h2 n hn hS hR (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1
