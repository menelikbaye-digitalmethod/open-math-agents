import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1

/-!
Split the 3-adic residue witness according to whether the qualifying index
lies in the low table or the high table. Each branch keeps the same repeated
prime count bound with a strictly smaller existential witness set.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors,
      p ∣ 1+r^n.factorization r ∧ p ∣ n.factorization r))).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors,
      p ∣ 1+r^n.factorization r ∧ p ∣ n.factorization r))).card ≤ B

lemma witness_split :
    ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17} : Finset ℕ) ∨
        d ∈ ({20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ) := by
  decide

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1.H1 := by
  intro h₁ h₂ q
  obtain ⟨B₁, b₁⟩ := h₁ q
  obtain ⟨B₂, b₂⟩ := h₂ q
  refine
    ⟨max B₁ B₂, ?_⟩
  intro n hn h9 hq hq2 hqdiv hq3 htable
  obtain ⟨d, hd, he⟩ := htable
  rcases witness_split d hd with hlo | hhi
  · exact Nat.le_trans (b₁ n hn h9 hq hq2 hqdiv hq3 ⟨d, hlo, he⟩) (Nat.le_max_left _ _)
  · exact Nat.le_trans (b₂ n hn h9 hq hq2 hqdiv hq3 ⟨d, hhi, he⟩) (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R1