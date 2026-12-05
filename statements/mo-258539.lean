import Mathlib
/-! # Gradient of spectral function on noncompact homogeneous space
https://mathoverflow.net/questions/258539

Kernel formulation, valid more generally for smooth invariant real kernels with L² section derivatives. `K x` is the y-section; homogeneity is expressed by transport of sections by volume-preserving changes of variables. At the chosen x, `c i` are geodesics with initial velocities an orthonormal basis. Thus `V i 0` are the components of the x-gradient and the negative trace of their derivatives is the positive x-Laplacian in normal coordinates. No property specific to the spectral cutoff beyond covariance and regularity is needed.
-/
namespace OMA.S_mo_258539
open MeasureTheory
theorem main : ∀ {M : Type*} [MeasurableSpace M] (μ : Measure M) (K : M → Lp ℝ 2 μ),
    (∀ a b, ∃ (s : M → M) (h : MeasurePreserving s μ μ), K b = Lp.compMeasurePreserving s h (K a)) →
    ∀ (x : M) {n : ℕ} (c : Fin n → ℝ → M), (∀ i, c i 0 = x) →
    ∀ (V : Fin n → ℝ → Lp ℝ 2 μ) (A : Fin n → Lp ℝ 2 μ),
    (∀ i t, HasDerivAt (fun r => K (c i r)) (V i t) t) →
    (∀ i, HasDerivAt (V i) (A i) 0) →
    (∫ y, ∑ i, (V i 0 y)^2 ∂μ) = ∫ y, K x y * (-(∑ i, A i y)) ∂μ := by sorry
end OMA.S_mo_258539
