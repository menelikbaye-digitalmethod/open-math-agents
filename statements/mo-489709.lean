import Mathlib
/-! # Finite-Dvoretzky theorem variant with codomain of prespecified dimension
Source: https://mathoverflow.net/questions/489709

In fact every k-point metric space admits an isometric embedding in dimension
max(1,k-1), independently of the ambient Euclidean dimension.
-/
namespace OMA.S_mo_489709
 theorem main : ∀ (X : Type) [MetricSpace X] (k : ℕ), 0 < k →
    ∀ (u : Fin k → X), Function.Injective u → ∀ D : ℝ, 1 < D →
    ∃ (N : ℕ), 0 < N ∧ N ≤ max 1 (k - 1) ∧
      ∃ φ : Fin k → (Fin N → ℝ), Function.Injective φ ∧
        ∀ x y, dist (u x) (u y) ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ D * dist (u x) (u y) := by sorry
end OMA.S_mo_489709
