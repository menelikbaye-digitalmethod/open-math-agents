import OMAReductions.R_Erdos101_erdos_101_R3
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Locally algebraically independent anchors

For generic anchor placements, the geometry suggests a linear bound:
each four-point line is an anchor secant. The moving-coordinate test
for one triple of generated points uses at most twelve anchors. This
separates the linear estimate under local independence from the
remaining case with a small dependent subset.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6

open EuclideanGeometry

/-- Few rich lines when the coordinates of every subset of at most twelve anchors
are algebraically independent over the rationals. -/
def H1 : Prop :=
  ∀ T B : Finset ℝ², B ⊆ T →
    (∀ A : Finset ℝ², A ⊆ B → A.card ≤ 12 →
      AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A} × Fin 2 => z.1.val.ofLp z.2)) →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ B.card.choose 2

/-- The remaining sparsity assertion for anchors with a small dependent subset. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∃ A : Finset ℝ², A ⊆ B ∧ A.card ≤ 12 ∧
      ¬ AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A} × Fin 2 => z.1.val.ofLp z.2)) →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  classical
  intro structured exceptional s C hs
  obtain ⟨N, hN⟩ := exceptional s C hs
  refine ⟨max N (s * C + 1), ?_⟩
  intro T B hLarge hCap hBT hBudget hGenerated
  by_cases hLocal : ∀ A : Finset ℝ², A ⊆ B → A.card ≤ 12 →
      AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A} × Fin 2 => z.1.val.ofLp z.2)
  · have hCut := Nat.lt_of_succ_le ((le_max_right N (s * C + 1)).trans hLarge)
    have hPositive := (Nat.zero_le (s * C)).trans_lt hCut
    calc
      s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ s * (C * T.card) :=
        Nat.mul_le_mul_left s ((structured T B hBT hLocal hGenerated).trans
          ((Nat.choose_le_pow B.card 2).trans hBudget))
      _ = (s * C) * T.card := (Nat.mul_assoc _ _ _).symm
      _ < T.card ^ 2 := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_right hCut hPositive
  · push Not at hLocal
    exact hN T B ((le_max_left _ _).trans hLarge) hCap hBT hBudget hLocal hGenerated

end OMA.R_Erdos101_erdos_101_R3_H2_R6
