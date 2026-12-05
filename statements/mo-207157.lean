import Mathlib

/-!
# Expressing a convex polytope as a sublevel set

Source: https://mathoverflow.net/questions/207157
Credit: @jaredwilder

READING CHOICES:
- The source requests a constructive function f with the original polytope exactly equal to {x | f(x) ≤ 1}.
- Two input formats are requested: a nonempty finite vertex set, and a finite intersection of affine halfspaces.
- The ambient space is Euclidean R^n with its metric, represented by EuclideanSpace ℝ (Fin n).
- For vertices, f is an explicit finite-data optimization formula:
  1 + inf over all nonnegative barycentric coefficients summing to 1 of the
  Euclidean distance from x to their weighted sum of the input vertices.
- This is a finite-dimensional convex quadratic optimization formula, not claimed to be an
  expression with finitely many elementary operations or the finite-facet formula.
- The barycentric formula uses the vertices directly, not convexHull or P as an input.
- For halfspaces a_i(x) ≤ b_i, f is an explicit finite sum of nonnegative violations
  1 + sum_i max(0, a_i(x) - b_i), which works also for an empty list of halfspaces.
- All equalities are exact and valid in every dimension, with no generic-position assumption.
- For a vertex input the finite set is assumed nonempty, as a nonempty polytope requires.
-/

namespace OMA.S_mo_207157

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def vertexMixtures {n : ℕ} (s : Finset (E n)) : Set (E n) :=
  {y | ∃ w : E n → ℝ,
      (∀ v ∈ s, 0 ≤ w v) ∧
      (∑ v ∈ s, w v) = 1 ∧
      (∑ v ∈ s, w v • v) = y}

noncomputable def fromVertices {n : ℕ} (s : Finset (E n)) (x : E n) : ℝ :=
  1 + Metric.infDist x (vertexMixtures s)

noncomputable def fromHalfspaces {n m : ℕ}
    (a : Fin m → E n →ₗ[ℝ] ℝ) (b : Fin m → ℝ) (x : E n) : ℝ :=
  1 + ∑ i : Fin m, max 0 (a i x - b i)

/-- Exact sublevel formulas for both vertex and halfspace presentations of any
nonempty finite-dimensional convex polytope. -/
theorem main :
    (∀ (n : ℕ) (s : Finset (E n)), s.Nonempty →
       ∀ x : E n, (fromVertices s x ≤ 1 ↔
         x ∈ convexHull ℝ (s : Set (E n)))) ∧
    (∀ (n m : ℕ) (a : Fin m → E n →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
       ∀ x : E n, (fromHalfspaces a b x ≤ 1 ↔
         ∀ i : Fin m, a i x ≤ b i)) := by
  sorry

end OMA.S_mo_207157
