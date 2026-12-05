import Mathlib

/-!
# Hadwiger's covering conjecture (translates of the interior)

Source: https://arxiv.org/abs/2108.13277
(On Hadwiger's covering functional for the simplex and the cross-polytope)
Credit: @faddat

From the abstract: in 1957, Hadwiger made a conjecture that every n-dimensional convex
body can be covered by 2^n translations of its interior.

An n-dimensional convex body is a compact convex subset of n-dimensional Euclidean space
with nonempty interior. Covered by 2^n translations means covered by at most 2^n
translates (a cover by fewer translates can be padded by repeating one).
-/

namespace OMA.S_arxiv_2108_13277

/-- Hadwiger's covering conjecture: a convex body in `ℝ^n` (`n ≥ 1`) is covered by at
most `2 ^ n` translates of its interior. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T.card ≤ 2 ^ n ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K := by
  sorry

end OMA.S_arxiv_2108_13277
