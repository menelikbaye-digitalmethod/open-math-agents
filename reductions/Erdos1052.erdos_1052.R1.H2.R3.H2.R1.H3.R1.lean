import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1

/-!
Each odd prime p gives an even 1 + p^e, so the sum of the 2-adic valuations of the
factors 1 + p^e over a set of odd primes is at least its cardinality (H1). With the step's own 2-adic
balance (that sum equals v2(n) + 1) the number of odd prime factors is at most v2(n) + 1, so it is bounded
as soon as v2(n) is bounded for unitary perfect numbers with a repeated odd prime (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    P.card ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H3
  intro _
  obtain ⟨A, hA⟩ := h2
  refine ⟨A + 1, fun n hn _ hrep _ hsum => ?_⟩
  have c1 := h1 (n.primeFactors.erase 2) (fun p => n.factorization p)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩)
  have c2 := hA n hn hrep
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1
