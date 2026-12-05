import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2

/-!
A unitary perfect n has at most v2(n) + 1 odd prime factors: each odd prime power p^e makes
1 + p^e even, and the 2-adic valuation of 2n is v2(n) + 1 (H1). So the number of odd prime factors is
bounded as soon as v2(n) is bounded for unitary perfect numbers with a repeated odd prime (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H3
  intro _
  obtain ⟨A, hA⟩ := h2
  refine ⟨A + 1, fun n hn _ hrep => ?_⟩
  intros
  have c1 := h1 n hn
  have c2 := hA n hn hrep
  rw [Nat.factorization_def n Nat.prime_two] at c1
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1
