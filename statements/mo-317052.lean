import Mathlib

/-!
# Optimal placement of points on the sphere to minimize the size of projections

Source: https://mathoverflow.net/questions/317052
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Place `N` points `p₁, …, p_N` on the unit sphere in `ℝ³` and project along a unit direction `n` to
a plane. The distance of the image of `p` from the centre of the projected circle is
`d_n(p) = √(1 − (p·n)²) = |p × n|`, and the size of the projection is `max_i d_n(p_i)`. For each
placement choose the direction minimizing this size. `B(N)` is the worst case over placements:
`B(N) = max_{p} min_n max_i d_n(p_i)`. The source asks whether there is a closed expression for
`B(N)` for all `N` (and, if not, for an upper bound). `main` states the closed expression
`B(N) = cos(π / (2N))` for every `N ≥ 1`. The source's values `B(1) = 0`, `B(2) = 1/√2` and
`B(3) = √3/2` agree with it. Its claimed tetrahedral value `4/(3√2)` for `N = 4` is a
miscalculation: projecting the regular tetrahedron along a coordinate axis puts all four vertices
at distance `√(2/3) ≈ 0.816` from the centre, below `cos(π/8) ≈ 0.924`.

What is known: the answer is the equal-width case of L. Fejes Tóth's zone conjecture, proved by
Jiang and Polyanskii (2017). The upper bound is also Theorem 1.3 of Ortega-Moreno's optimal plank
theorem (arXiv 2019). The case `N = 4` goes back to Linhart (1974).

Conventions.
* Points and directions are unit vectors of `EuclideanSpace ℝ (Fin 3)`, and `d_n(p) = √(1 − ⟪p, n⟫²)`.
* The maximum over placements and the minimum over directions are written as `⨆` and `⨅` over the
  unit sphere. Every value lies in `[0, 1]`, so these are genuine suprema and infima of bounded,
  nonempty families. They are attained by compactness, so they are the source's max and min.
* `N ≥ 1`. For `N = 0` there are no points and the size of a projection is not defined.
-/

namespace OMA.S_mo_317052

open scoped RealInnerProductSpace

/-- The distance of the projection of `p` along `n` from the centre: `√(1 − ⟪p, n⟫²)`. -/
noncomputable def projDist (p n : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (1 - ⟪p, n⟫ ^ 2)

/-- `B(N) = max over placements of min over directions of max over points of `d_n(p_i)`. -/
noncomputable def B (N : ℕ) : ℝ :=
  ⨆ p : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ⨅ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⨆ i : Fin N, projDist (p i) n

/-- The closed expression: `B(N) = cos(π / (2N))`. -/
theorem main : ∀ N : ℕ, 1 ≤ N → B N = Real.cos (Real.pi / (2 * N)) := by
  sorry

end OMA.S_mo_317052
