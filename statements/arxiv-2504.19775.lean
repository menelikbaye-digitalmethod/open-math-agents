import Mathlib

/-!
# Boundary lattice points of dilated unit simplices in dimensions two, three and four

Source: https://arxiv.org/abs/2504.19775, Section 3.3, subsections 3.3.1, 3.3.2 and 3.3.3
(Jonathan Weitsman, "Lattice points in polytope boundaries and formal geometric quantization of
singular Calabi Yau hypersurfaces in toric varieties")

For a lattice polytope Δ the paper writes R_∂Δ(k) for the number of lattice points on the boundary
of the dilate kΔ, k a positive integer. Section 3.3 computes this polynomial for the unit lattice
simplex Δ_d (the convex hull of the origin and the d standard basis vectors of ℝ^d) in dimensions
two, three and four:

  R_∂Δ_2(k) = 3k,   R_∂Δ_3(k) = 2k² + 2,   R_∂Δ_4(k) = (5/6)k³ + (25/6)k.

All three evaluations are stated here, for every positive integer k. The paper's general lacunarity
theorem (Theorem 1.1) and its open Questions 3.1 and 3.2 are not what is formalized.

Modelling notes. The dilate kΔ_d is the set of points of ℝ^d with nonnegative coordinates and
coordinate sum at most k. Its boundary is the union of its facets, so a lattice point of kΔ_d is on
the boundary exactly when one of the defining inequalities is an equality: some coordinate is zero or
the coordinate sum equals k. The count in dimension four is stated with the denominator 6 cleared.
-/

namespace OMA.S_arxiv_2504_19775

/-- The number of lattice points on the boundary of the `k`-th dilate of the unit lattice simplex
in `ℝ^d`: integer points with nonnegative coordinates and coordinate sum at most `k` for which some
coordinate vanishes or the coordinate sum equals `k`. -/
noncomputable def boundaryCount (d k : ℕ) : ℕ :=
  Set.ncard {x : Fin d → ℤ |
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ (k : ℤ) ∧ ((∃ i, x i = 0) ∨ ∑ i, x i = (k : ℤ))}

theorem main : ∀ k : ℕ, 1 ≤ k →
    boundaryCount 2 k = 3 * k ∧
    boundaryCount 3 k = 2 * k ^ 2 + 2 ∧
    6 * boundaryCount 4 k = 5 * k ^ 3 + 25 * k := by
  sorry

end OMA.S_arxiv_2504_19775
