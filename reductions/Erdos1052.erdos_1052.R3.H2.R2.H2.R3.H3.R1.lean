import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3

/-!
The unitary divisor sum of n is multiplicative: for a unitary perfect n it equals
∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n (H1). With the step's own 2-adic count
(odd primes ≤ v2(n) + 1) the number of prime factors is bounded as soon as v2(n) is (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3.H3
  intro _ hB
  obtain ⟨A, hA⟩ := h2
  refine ⟨A + 2, fun n hn => ?_⟩
  have c1 := hB n hn.2 (h1 n hn)
  have c2 := hA n hn
  have c3 := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1
