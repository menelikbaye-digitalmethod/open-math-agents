import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2

/-!
Every odd prime power p^e contributes at least one factor 2 to 1 + p^e, and the 2-adic valuation of
2n is v2(n) + 1, so a unitary perfect n has at most v2(n) + 1 odd prime factors (H1). The number of prime
factors is therefore bounded once v2(n) is bounded (H2); the 3-adic hypotheses of the step are not needed.
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3
  intro _ _
  obtain ⟨A, hA⟩ := h2
  refine ⟨A + 2, fun n hn => ?_⟩
  have c1 := h1 n hn
  have c2 := hA n hn
  have c3 := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
