import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2
import Mathlib

/-!
# Anchor-Meeting Four-Point Line Cardinality Bound (`H1` of `Erdos101.R3.H2.R2.H2.R3`)
-/

-- Credit: @DPS0340 (adapted from reductions/Erdos101.erdos_101.R3.H2.R3.lean, @Masselorc / @barislabs)

namespace Scratch101AnchorPencil

open EuclideanGeometry Finset
open scoped Classical

theorem h1_anchor_pencil :
    ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card := by
  intro T B L4 hL4
  let candidates := (B ×ˢ T).image (fun e => line[ℝ, e.1, e.2])
  have incl : L4.filter (fun L => ∃ a ∈ B, a ∈ L) ⊆ candidates := by
    intro L hL
    obtain ⟨hL_mem, a, ha, onL⟩ := Finset.mem_filter.mp hL
    have hL' := hL4 L hL_mem
    dsimp only [linesWithPointsFor] at hL'
    rcases hL'.1 with ⟨p, hp, q, hq, pq, rfl⟩
    obtain ⟨x, hx, ne, hline⟩ : ∃ x ∈ T, a ≠ x ∧ x ∈ line[ℝ, p, q] := by
      by_cases ap : a = p
      · exact ⟨q, hq, ap ▸ pq, right_mem_affineSpan_pair ..⟩
      · exact ⟨p, hp, ap, left_mem_affineSpan_pair ..⟩
    exact Finset.mem_image.mpr
      ⟨(a, x), Finset.mem_product.mpr ⟨ha, hx⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne onL hline ne⟩
  calc (L4.filter (fun L => ∃ a ∈ B, a ∈ L)).card
      ≤ candidates.card := Finset.card_le_card incl
    _ ≤ (B ×ˢ T).card := Finset.card_image_le
    _ = B.card * T.card := Finset.card_product ..

end Scratch101AnchorPencil

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2.H2 := Scratch101AnchorPencil.h1_anchor_pencil
