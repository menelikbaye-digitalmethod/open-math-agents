import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R3.H1.R2.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2_H1_R1

open Finset Filter Topology
open Erdos1052.ForcedCore
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ) , StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1=m j*f j) →
    (∀ j, m j ≤ M) → (∀ N d : ℕ, 0 < d → ∃ j ≥ N, m (j+d) ≠ m j) →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ k : ℕ,
      let C := (1+3^d)*(∏ i ∈ Finset.range k, m i)
      let F := C.primeFactors.erase 2
      (({3,q} : Finset ℕ) ∪ F).card ≤ B+W ∧
      (({3,q} : Finset ℕ) ∪ (F.filter fun r => r^2 ∣ C)).card ≤ B) →
    (∃ (D : ℤ) (t : ℕ → ℤ), (∀ i, 0 < t i ∧ t i ≤ D) ∧
      ∀ i, (m i:ℤ)*t i = D+t (i+1)) →
    (∀ N a b : ℕ, ∃ i ≥ N, m i ≠ a ∧ m i ≠ b) →
    (∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, m i < m j ∧ m j < 2*m i) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
      A < n.factorization 2 → ∃ j ≤ k, f j ∉ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2_H1_R1
