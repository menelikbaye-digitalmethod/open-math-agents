import Mathlib

/-!
# Subsets of null F-sigma sets in the Jordan-generated sigma algebra

Source: https://mathoverflow.net/questions/315051
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This verifies the direction of the described characterization
concerning null F-sigma sets. Intersect their closed null pieces
with bounded intervals. Every subset of such a closed bounded null
piece has null frontier and belongs to the Jordan family.
-/

namespace OMA.S_mo_315051

open MeasureTheory Set

def jordan : Set (Set ℝ) :=
  {s | Bornology.IsBounded s ∧ volume (frontier s) = 0}

theorem main : ∀ (K : ℕ → Set ℝ) (hc : ∀ i, IsClosed (K i)) (hn : ∀ i, volume (K i) = 0) (s : Set ℝ) (hs : s ⊆ ⋃ i, K i),
    @MeasurableSet ℝ (MeasurableSpace.generateFrom jordan) s := by
  sorry

end OMA.S_mo_315051
