import Mathlib

/-!
# Radial Jacobian in four dimensions

Nikita Kalinin, *Affine Spherical Mass and a Gaussian Kinematic Formula for Tropical Two-Fans*,
Lemma 4.1(1).
https://arxiv.org/abs/2609.28498

In orthonormal coordinates, take two unit-speed spherical arcs with tangent vectors
at their respective parameters. The absolute Jacobian of the difference of their
radial parametrizations is the product of the two radii and the absolute flag determinant.
-/

namespace OMA.S_arxiv_2609_28498

open scoped BigOperators

abbrev Coord := Fin 4 → ℝ

noncomputable def jacobian (f : Coord → Coord) (p : Coord) : ℝ :=
  |((fderiv ℝ f p).toLinearMap.toMatrix (Pi.basisFun ℝ (Fin 4))
    (Pi.basisFun ℝ (Fin 4))).det|

theorem main : ∀ (x y : ℝ → Coord) (r s ρ a : ℝ) (t u : Coord)
    (hr : 0 < r) (hρ : 0 < ρ)
    (hx : HasDerivAt x t s) (hy : HasDerivAt y u a)
    (_hxSphere : ∑ i, x s i ^ 2 = 1) (_hySphere : ∑ i, y a i ^ 2 = 1)
    (_htUnit : ∑ i, t i ^ 2 = 1) (_huUnit : ∑ i, u i ^ 2 = 1),
    jacobian (fun p => p 0 • x (p 1) - p 2 • y (p 3)) ![r, s, ρ, a] =
      r * ρ * |(Matrix.of ![x s, t, y a, u]).det| := by
  sorry

end OMA.S_arxiv_2609_28498
