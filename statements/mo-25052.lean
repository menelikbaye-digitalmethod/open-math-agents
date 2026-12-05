import Mathlib

/-!
The question asks about constructive aspects of Carathéodory's theorem in convex analysis. This
file states the theorem in ℝⁿ: the convex hull of s is the union of the convex hulls of the
affinely independent finite subsets of s (each has at most n + 1 points).

Source: https://mathoverflow.net/questions/25052
-/

namespace OMA.S_mo_25052

/-- Carathéodory's theorem. -/
theorem main : ∀ (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))),
    convexHull ℝ s = ⋃ (t : Finset (EuclideanSpace ℝ (Fin n))) (_ : ↑t ⊆ s)
      (_ : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin n))), convexHull ℝ ↑t := by
  sorry

end OMA.S_mo_25052
