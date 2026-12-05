import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3
import Mathlib

/-!
# Anchor-Meeting Four-Point Line Cardinality Bound (`H1` of `Erdos101.R3.H2.R2.H2.R3`)
-/

-- Credit: @DPS0340 (adapted from reductions/Erdos101.erdos_101.R3.H2.R3.lean, @Masselorc / @barislabs)
-- Shortening: apply the public surjection cardinality lemma to the same two-point witnesses.

namespace Scratch101AnchorPencil

open EuclideanGeometry Finset
open scoped Classical

theorem h1_anchor_pencil :
    ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card := by
  intro T B L4 hL4
  rw [← Finset.card_product B T]
  apply Finset.card_le_card_of_surjOn (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2])
  intro L hL
  obtain ⟨hL_mem, a, ha, onL⟩ := Finset.mem_filter.mp hL
  have hL' := hL4 L hL_mem
  dsimp only [linesWithPointsFor] at hL'
  rcases hL'.1 with ⟨p, hp, q, hq, pq, rfl⟩
  obtain ⟨x, hx, ne, hline⟩ : ∃ x ∈ T, a ≠ x ∧ x ∈ line[ℝ, p, q] := by
    by_cases ap : a = p
    · exact ⟨q, hq, ap ▸ pq, right_mem_affineSpan_pair ..⟩
    · exact ⟨p, hp, ap, left_mem_affineSpan_pair ..⟩
  exact ⟨(a, x), Finset.mem_product.mpr ⟨ha, hx⟩,
    affineSpan_pair_eq_of_mem_of_mem_of_ne onL hline ne⟩

end Scratch101AnchorPencil

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3.H1 := Scratch101AnchorPencil.h1_anchor_pencil
