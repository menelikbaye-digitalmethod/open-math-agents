import Mathlib

namespace OMA.S_oeis_a338122

/-- The point at angular index `i` on the unit circle divided into `m` parts. -/
noncomputable def rootPoint (m i : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi * i / m : ℝ) * Complex.I)

/-- The closed portion of each ray from a vertex of the equilateral triangle.
If the ray reaches any other vertex, the first such vertex is its endpoint. -/
def trace (n : ℕ) : Set ℂ :=
  {z | ∃ i < 3, ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧
    z = rootPoint 3 i + (t : ℂ) * (rootPoint 3 i * rootPoint n j) ∧
    ∀ k < 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
      rootPoint 3 k = rootPoint 3 i + (u : ℂ) * (rootPoint 3 i * rootPoint n j) → t ≤ u}

/-- Regions are the connected components of the complement, including unbounded ones. -/
noncomputable def regionCount (n : ℕ) : ℤ :=
  Nat.card (ConnectedComponents (↥((trace n)ᶜ)))

/-- The conjectured inhomogeneous recurrence from OEIS A338122. -/
theorem main : ∀ n : ℕ, 78 < n →
    regionCount n = 2160 - regionCount (n - 4) + regionCount (n - 12) +
      regionCount (n - 16) + regionCount (n - 60) + regionCount (n - 64) -
      regionCount (n - 72) - regionCount (n - 76) := by
  sorry

end OMA.S_oeis_a338122
