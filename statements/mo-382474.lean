import Mathlib

/-!
# Poincaré's lemma for tempered distributions

Source: https://mathoverflow.net/questions/382474 (Kosh M. Woldfrid, 2021-01-28; CC BY-SA).
Credit: @Toolbloxindex

Does the same result still hold with $f\in \mathcal{S}'(\mathbb{R}^3,\mathbb{R}^3)$ and $u\in \mathcal{S}'(\mathbb{R}^3)$? In other words, every real vector-valued tempered distribution on all of ℝ³ with zero distributional curl is the distributional gradient of a real scalar tempered distribution on ℝ³.

Conventions: ℝ³ is Mathlib's `EuclideanSpace ℝ (Fin 3)`, with indices 0, 1, 2 in Cartesian order. Scalar tempered distributions are continuous ℝ-linear functionals on Mathlib's real `SchwartzMap` space with its Schwartz topology. Vector-valued tempered distributions are triples of these functionals, with equality and zero taken componentwise. The distributional partial derivative acts by the negative transpose of the corresponding coordinate derivative, built from Mathlib's `SchwartzMap.fderivCLM` and `SchwartzMap.evalCLM` at a standard unit vector. The gradient collects these three derivatives, and the curl uses the standard Cartesian orientation.

Not stated here: the recalled Poincaré lemma for ordinary distributions on compactly supported smooth test functions.
-/

namespace OMA.S_mo_382474

/-- Real three-dimensional Euclidean space with its ordered Cartesian coordinates. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A real scalar tempered distribution, as a continuous functional on real Schwartz functions. -/
abbrev ScalarDistribution := SchwartzMap Space ℝ →L[ℝ] ℝ

/-- A real vector-valued tempered distribution given by its three Cartesian components. -/
abbrev VectorDistribution := Fin 3 → ScalarDistribution

/-- The distributional partial derivative in coordinate `i`, by duality with test functions. -/
noncomputable def partialDerivative (i : Fin 3) (T : ScalarDistribution) : ScalarDistribution :=
  -T.comp
    ((SchwartzMap.evalCLM ℝ Space ℝ (EuclideanSpace.single i 1)).comp
      (SchwartzMap.fderivCLM ℝ Space ℝ))

/-- The distributional gradient of a scalar tempered distribution. -/
noncomputable def gradient (u : ScalarDistribution) : VectorDistribution :=
  fun i => partialDerivative i u

/-- The Cartesian curl of a vector-valued tempered distribution. -/
noncomputable def curl (f : VectorDistribution) : VectorDistribution :=
  ![partialDerivative 1 (f 2) - partialDerivative 2 (f 1),
    partialDerivative 2 (f 0) - partialDerivative 0 (f 2),
    partialDerivative 0 (f 1) - partialDerivative 1 (f 0)]

theorem main :
    ∀ f : VectorDistribution, (curl f = 0 → ∃ u : ScalarDistribution, gradient u = f) := by
  sorry

end OMA.S_mo_382474
