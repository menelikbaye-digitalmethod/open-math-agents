import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction Erdos396....H2.R1.H2.R1: even vs odd thresholds K

The parent asserts cofinal large-prime carry existence for every threshold
`K`. That family splits into even thresholds (H1) and odd thresholds (H2).
-/

-- Credit: @josephabickel

open Finset
open scoped Classical

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ K : ℕ, Even K → ∃ k : ℕ, max K 2 ≤ k ∧ ∃ C : ℕ, 2 ≤ C ∧
    ∀ d A : ℕ, ∃ B Q T : ℕ, 2 * k + 1 ≤ B ∧ B ≤ Q ∧ A ≤ Q ∧
      let M := B.factorial ^ (k + 1)
      M * A ^ 2 + A + 2 ≤ T ∧ Q ^ (2 * d + 1) ≤ T ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧ T ≤ C * G.card ∧
        ∀ u ∈ G,
          let n := M * (u + 1) - 1
          ∀ p : ℕ, p.Prime → Q < p → ∀ i ≤ k, p ∣ n - i →
            ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ K : ℕ, Odd K → ∃ k : ℕ, max K 2 ≤ k ∧ ∃ C : ℕ, 2 ≤ C ∧
    ∀ d A : ℕ, ∃ B Q T : ℕ, 2 * k + 1 ≤ B ∧ B ≤ Q ∧ A ≤ Q ∧
      let M := B.factorial ^ (k + 1)
      M * A ^ 2 + A + 2 ≤ T ∧ Q ^ (2 * d + 1) ≤ T ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧ T ≤ C * G.card ∧
        ∀ u ∈ G,
          let n := M * (u + 1) - 1
          ∀ p : ℕ, p.Prime → Q < p → ∀ i ≤ k, p ∣ n - i →
            ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro heven hodd K
  rcases Nat.even_or_odd K with h | h
  · exact heven K h
  · exact hodd K h

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
