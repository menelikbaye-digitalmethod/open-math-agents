import Mathlib

/-!
# Linear lower bound for the integral of the Gromov product

Source: https://mathoverflow.net/questions/317049/integral-of-gromov-product
Credit: @romechenko

This states a negative answer to the proposed linear lower bound. The
path interval is translated to [0,T], with no upper bound on T.

A candidate counterexample is the hyperbolic plane of curvature -1/4.
For endpoints on a geodesic at distance L, go a normal distance R
from the geodesic, follow its hypercycle, and then return to the
geodesic. The hyperbolic right triangle law bounds the integrand
along the hypercycle by a constant times exp(-R), while its length is
L cosh(R/2). The normal segments have uniformly bounded integrals.
-/

namespace OMA.S_mo_317049

open Set

/-- Geodesics are parametrized by distance from their initial point. -/
def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ p : ℝ → X,
    p 0 = x ∧ p (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y),
        dist (p s) (p t) = |s - t|

noncomputable def gromovProduct {X : Type*} [MetricSpace X] (o x y : X) : ℝ :=
  (dist o x + dist o y - dist x y) / 2

/-- Gromov hyperbolicity in the four-point formulation. -/
def IsGromovHyperbolic (X : Type*) [MetricSpace X] : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ ∀ o x y z : X,
    min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z

/-- Infimum of the weighted integrals over all unit-speed-bounded paths. -/
noncomputable def weightedPathInf {X : Type*} [MetricSpace X] (x y : X) : ℝ :=
  sInf {r | ∃ (T : ℝ) (p : ℝ → X),
    0 ≤ T ∧ p 0 = x ∧ p T = y ∧ LipschitzOnWith 1 p (Icc 0 T) ∧
      r = ∫ t in (0 : ℝ)..T, Real.exp (-gromovProduct (p t) x y)}

theorem main :
    ¬ (∀ (X : Type*) [MetricSpace X], IsGeodesic X → IsGromovHyperbolic X →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x y : X,
        A * dist x y - B ≤ weightedPathInf x y) := by
  sorry

end OMA.S_mo_317049
