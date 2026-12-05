import Mathlib

/-! # What is a good way to measure how much the geometry of the fibers of a family vary?
Source: https://mathoverflow.net/questions/301132

An infinitesimal answer is the image of the differential of the classifying map
(the Kodaira–Spencer image in the smooth fine-moduli setting). We model smooth
moduli charts by finite-dimensional real vector spaces. The image is taken at
an arbitrary base point, vanishes for a locally constant classifying map, is the
whole moduli tangent space for the universal family, and behaves under pullback
by restricting to the image of the differential of the base change.
-/

namespace OMA.S_mo_301132

 theorem main :
    ∀ (E M P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup M] [NormedSpace ℝ M]
      [NormedAddCommGroup P] [NormedSpace ℝ P]
      [FiniteDimensional ℝ E] [FiniteDimensional ℝ M] [FiniteDimensional ℝ P],
    ∀ (c : E → M) (x : E), DifferentiableAt ℝ c x →
      (∀ m : M, (∀ᶠ y in nhds x, c y = m) →
        LinearMap.range (fderiv ℝ c x).toLinearMap = ⊥) ∧
      LinearMap.range (fderiv ℝ (id : M → M) (c x)).toLinearMap = ⊤ ∧
      (∀ (g : P → E) (p : P), DifferentiableAt ℝ g p → g p = x →
        LinearMap.range (fderiv ℝ (c ∘ g) p).toLinearMap =
          (LinearMap.range (fderiv ℝ g p).toLinearMap).map (fderiv ℝ c x).toLinearMap) := by sorry

end OMA.S_mo_301132
