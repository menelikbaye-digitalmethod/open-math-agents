import Mathlib

/-!
# A determinant for separable integral kernels
Source: https://mathoverflow.net/questions/501946

On a common source and target interval, a finite sum of separable
continuous kernels defines a finite-rank operator K. Its Fredholm
determinant det(I + K) is the determinant of a finite matrix whose
entries are integrals of products. This scalar is independent of the
number and choice of terms used to express the kernel.
-/

namespace OMA.S_mo_501946

open MeasureTheory

noncomputable def kernelDet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m : ℕ} (μ : Measure X) (u v : Fin m → C(X, ℝ)) : ℝ :=
  (1 + Matrix.of fun i j => ∫ x, v i x * u j x ∂μ : Matrix (Fin m) (Fin m) ℝ).det

theorem main : ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (m n : ℕ)
    (u v : Fin m → C(X, ℝ)) (u' v' : Fin n → C(X, ℝ)),
    (∀ x y, ∑ i, u i y * v i x = ∑ i, u' i y * v' i x) →
    kernelDet μ u v = kernelDet μ u' v' := by
  sorry

end OMA.S_mo_501946
