import Mathlib

/-!
# Smallest area (n-1)-gon containing a convex n-gon

Source: https://arxiv.org/abs/2108.00326
Credit: @max-otc

Conjecture: for every n ≥ 6, every convex n-gon of area 1 in the plane is contained in a
convex (n-1)-gon of area at most 1 + tan(2π/n) sec(π/n) / n.
Conventions: a convex k-gon is the convex hull of a set of k points in the plane, none of
which lies in the hull of the others. Area is Lebesgue measure on EuclideanSpace ℝ (Fin 2).
Not stated here: the proved results for n = 5 and n = 6 (3/√5 and 7/6).
-/

namespace OMA.S_arxiv_2108_00326

/-- A finite set of `k` points of the plane in strictly convex position (vertices of a convex k-gon). -/
def IsVertexSet (k : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  S.card = k ∧ ∀ p ∈ S, p ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin 2))) \ {p})

/-- The conjectured area bound `1 + tan(2π/n) sec(π/n) / n`. -/
noncomputable def bound (n : ℕ) : ℝ :=
  1 + Real.tan (2 * Real.pi / n) * (1 / Real.cos (Real.pi / n)) / n

theorem main : ∀ n : ℕ, 6 ≤ n →
    ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet n S →
      MeasureTheory.volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) = 1 →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet (n - 1) T ∧
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
        MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          ENNReal.ofReal (bound n) := by
  sorry

end OMA.S_arxiv_2108_00326
