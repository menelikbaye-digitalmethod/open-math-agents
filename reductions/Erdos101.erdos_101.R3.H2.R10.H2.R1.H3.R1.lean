import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R10.H2.R1.H3.R1 of step Erdos101.erdos_101.R3.H2.R10.H2.R1.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Averaging over four-colorings retains at least a sixteenth of the rows. -/
def H1 : Prop :=
  ∀ {P E : Type} [DecidableEq P] (F : Finset E) (row : E → Finset P),
    (∀ e ∈ F, (row e).card = 4) →
    ∃ color : P → Fin 4, ∃ G ⊆ F, F.card ≤ 16 * G.card ∧
      ∀ e ∈ G, ∀ i : Fin 4, ((row e).filter (fun p => color p = i)).card = 1

/-- Sparsity for lines transversal to four disjoint color classes. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ,
    ∀ T B V : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → V ⊆ T \ B → 2 * (T \ B).card ≤ B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
      ∀ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
        (∀ p ∈ V, (W p).card = 2 ∧ ∀ K ∈ W p, p ∈ K ∧
          ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ K = line[ℝ, a, b]) →
        (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) →
        ∀ F : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (V.filter (fun p => p ∈ L)).card = 4) →
          ∀ color : ℝ² → Fin 4,
          (∀ L ∈ F, ∀ i : Fin 4,
            (V.filter (fun p => p ∈ L ∧ color p = i)).card = 1) →
          4 * s * F.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1.H3 := by
  classical
  intro partition sparse s C hs
  obtain ⟨N, bound⟩ := sparse (s * 16) C (by positivity)
  refine ⟨N, ?_⟩
  intro T B V hN hnc hB hV hlo hhi W hw hd F hf _
  obtain ⟨color, G, hG, hsize, hcolors⟩ := partition F
    (fun L => V.filter (fun p => p ∈ L)) (fun L hL => (hf L hL).2)
  have h := bound T B V hN hnc hB hV hlo hhi W hw hd G
    (fun L hL => hf L (hG hL)) color (by
      intro L hL i
      simpa only [Finset.filter_filter] using hcolors L hL i)
  calc
    4 * s * F.card ≤ 4 * s * (16 * G.card) := Nat.mul_le_mul_left _ hsize
    _ = 4 * (s * 16) * G.card := by ring
    _ < T.card ^ 2 := h

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1
