import Mathlib

/-!
# Smooth lifting through an exterior power

MathOverflow 302918 asks whether the image of the exterior-power map on matrices
of rank greater than `k` is weakly embedded. The test below is the smooth lifting
property for the image with its immersed manifold structure.
-/

open scoped Manifold ContDiff Matrix.Norms.Elementwise

namespace OMA.S_mo_302918

/-- Coordinates of the exterior-power map. Ordered tuples include the usual
increasing tuples, and the additional coordinates are signed copies or zero. -/
def exteriorCoordinates (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (Fin k → Fin d) → (Fin k → Fin d) → ℝ :=
  fun rows cols => (A.submatrix rows cols).det

/-- A matrix has rank greater than `k` exactly when a minor of size `k + 1` is nonzero. -/
def rankAbove (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ rows cols, exteriorCoordinates d (k + 1) A rows cols ≠ 0

theorem main :
    ∀ (d k : ℕ), 4 ≤ d → 2 ≤ k → k + 2 ≤ d → Odd k →
    ∀ {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      (I : ModelWithCorners ℝ E H)
      (lift : M → Fin d → Fin d → ℝ),
      (∀ x, rankAbove d k (lift x)) →
      ContMDiff I 𝓘(ℝ, (Fin k → Fin d) → (Fin k → Fin d) → ℝ) ∞
        (fun x => exteriorCoordinates d k (lift x)) →
      ContMDiff I 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ lift := by sorry

end OMA.S_mo_302918
