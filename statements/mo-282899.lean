import Mathlib

/-!
# The smallest ball containing an intersection of Euclidean balls

Source: MathOverflow question 282899 (https://mathoverflow.net/questions/282899).
For a nonempty intersection S of a nonempty family of closed balls, the
radius at center c is the maximum distance from c to S. This radius is
1-Lipschitz in c, and its infimum is attained at a unique center.
-/

namespace OMA.S_mo_282899

open Metric Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def radius {n : ℕ} (S : Set (Space n)) (c : Space n) : ℝ :=
  sSup ((fun x ↦ dist x c) '' S)

theorem main :
    ∀ (n : ℕ) (ι : Type) [Nonempty ι] (u : ι → Space n) (r : ι → ℝ),
      let S := ⋂ i, closedBall (u i) (r i)
      S.Nonempty →
      (∀ c, ∃ x ∈ S, radius S c = dist x c ∧
        ∀ R, S ⊆ closedBall c R ↔ radius S c ≤ R) ∧
      LipschitzWith 1 (radius S) ∧
      (∃! c, radius S c = sInf (range (radius S))) := by
  sorry

end OMA.S_mo_282899
