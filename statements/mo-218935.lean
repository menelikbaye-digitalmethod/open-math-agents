import Mathlib

/-!
# Approximation of convex cones by polyhedral convex cones

Source: https://mathoverflow.net/questions/218935

The question asks whether for any convex cone `K` in `ℝ^n`, there exists a sequence of
polyhedral convex cones `K_i` such that for every compactly supported continuous function `f`,
`lim_{i → ∞} ∫_{∂ K_i} f(x) dx = ∫_{∂ K} f(x) dx`, where the integrals are taken with respect
to the restriction of `(n - 1)`-dimensional Lebesgue (Hausdorff) measure to the boundary.

Translation choices.
* The ambient Euclidean space is `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`.
* A polyhedral convex cone is defined via its H-representation as a finite intersection of
  closed linear half-spaces `{x | ∀ a ∈ S, 0 ≤ inner ℝ a x}` for a finite set `S` of vectors
  (equivalent to a finitely generated convex cone by Minkowski-Weyl).
* The boundary Lebesgue measure on `∂ K = frontier (K : Set _)` is the `(n - 1)`-dimensional
  Hausdorff measure `MeasureTheory.Measure.hausdorffMeasure ((n : ℝ) - 1)`. Because Mathlib's
  Hausdorff measure differs from the volume-normalized Hausdorff measure only by a positive
  constant depending solely on `n`, the limit identity is unaffected by normalization.
-/

namespace OMA.S_mo_218935

/-- A convex cone in `ℝ^n` is polyhedral if it is the intersection of finitely many closed
homogeneous half-spaces. -/
def IsPolyhedralCone {n : ℕ} (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
    (K : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ a ∈ S, 0 ≤ inner ℝ a x}

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin n))),
        ∃ K_seq : ℕ → ConvexCone ℝ (EuclideanSpace ℝ (Fin n)),
          (∀ i, IsPolyhedralCone (K_seq i)) ∧
          ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
            Continuous f → HasCompactSupport f →
              Filter.Tendsto
                (fun i =>
                  ∫ x in frontier (K_seq i : Set (EuclideanSpace ℝ (Fin n))), f x
                    ∂MeasureTheory.Measure.hausdorffMeasure ((n : ℝ) - 1))
                Filter.atTop
                (nhds
                  (∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin n))), f x
                    ∂MeasureTheory.Measure.hausdorffMeasure ((n : ℝ) - 1))) := by
  sorry

end OMA.S_mo_218935
