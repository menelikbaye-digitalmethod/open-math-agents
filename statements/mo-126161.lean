import Mathlib

/-!
# Interior lattice points in a triangle

For the two-dimensional simplex in the question with positive odd integer
intercepts 2m+1 and 2n+1, the m·n points with 1 ≤ x ≤ m and 1 ≤ y ≤ n lie
strictly inside the triangle. This gives a lower bound on the number of
interior integer lattice points for this family of triangles.

Source: https://mathoverflow.net/questions/126161
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_126161

theorem main : ∀ m n : ℕ, ∃ points : Finset (ℕ × ℕ), points.card = m * n ∧
    ∀ z ∈ points, 0 < z.1 ∧ 0 < z.2 ∧
      (2*n+1)*z.1 + (2*m+1)*z.2 < (2*m+1)*(2*n+1) := by sorry

end OMA.S_mo_126161