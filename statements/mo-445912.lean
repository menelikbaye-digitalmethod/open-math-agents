import Mathlib

open scoped InnerProductSpace

namespace OMA.S_mo_445912

/-- A symmetric operator on a real inner product space has no genuinely complex eigenvalues:
the real system `T x = a x - b y`, `T y = a y + b x` (the real and imaginary parts of
`T (x + i y) = (a + i b) (x + i y)`) has a nonzero solution only if `b = 0`, and then exactly
when `a` is an eigenvalue of `T`. -/
theorem main :
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (T : V →ₗ[ℝ] V),
      (∀ x y : V, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) →
      (∀ (a b : ℝ) (x y : V),
          T x = a • x - b • y →
          T y = a • y + b • x →
          (x, y) ≠ (0, 0) →
          b = 0) ∧
      (∀ (a b : ℝ),
          (∃ x y : V,
            (x, y) ≠ (0, 0) ∧
            T x = a • x - b • y ∧
            T y = a • y + b • x) ↔
          (b = 0 ∧ ∃ v : V, v ≠ 0 ∧ T v = a • v)) := by
  sorry

end OMA.S_mo_445912
