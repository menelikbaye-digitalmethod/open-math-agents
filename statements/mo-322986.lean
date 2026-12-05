import Mathlib

/-!
# A linear test for the upper orthant of a convex hull

Source: https://mathoverflow.net/questions/322986

The board defines `Ĉ(X₁,…,Xₙ) := {Z : X ⪯ Z for some X ∈ C(X₁,…,Xₙ)}`.
The full question asks for an equivalent linear feasibility test for `Y ∉ Ĉ(X₁,…,Xₙ)`.
The test uses nonnegative weights and a strict separating inequality at every vertex.
Here `Fin d → ℝ` represents `ℝᵈ`, with the pointwise order representing `⪯`.
-/

namespace OMA.S_mo_322986

/-- The points which dominate some point of the convex hull coordinatewise. -/
def upperOrthant {d n : ℕ} (X : Fin n → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {Z | ∃ x ∈ convexHull ℝ (Set.range X), x ≤ Z}

theorem main : ∀ (d n : ℕ) (X : Fin n → Fin d → ℝ) (Y : Fin d → ℝ),
    Y ∉ upperOrthant X ↔
      ∃ v : Fin d → ℝ, (∀ j, 0 ≤ v j) ∧
        ∀ i, (∑ j, v j * Y j) < ∑ j, v j * X i j := by
  sorry

end OMA.S_mo_322986
