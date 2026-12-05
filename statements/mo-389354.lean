import Mathlib

/-!
# Definition of quasi-geodesics

Source: https://mathoverflow.net/questions/389354
Credit: @xor2k

The question compares two definitions. From Coornaert, Delzant, Papadopoulos:
  Let X be a metric space and f: [a,b] to X a continuous path, with -infinity <= a <= b <= infinity.
  We say that f is a (lambda,k)-quasi-geodesic (where lambda >= 1 and k >= 0) if for every
  sub-interval [a',b'] of [a,b], we have: l(f([a',b'])) <= lambda |f(a') - f(b')| + k.
  We say that f is a global quasi-geodesic, or simply a quasi-geodesic, if there exists a couple
  (lambda,k) such that f is a (lambda,k)-quasi-geodesic.
From Bridson and Haefliger:
  A (lambda, epsilon)-quasi-geodesic in a metric space X is a (lambda,epsilon)-quasi-isometric
  embedding c : I to X, where I is an interval of the real line (bounded or unbounded) [...]
  1/lambda d(t,t') - epsilon <= d(c(t),c(t')) <= lambda d(t,t') + epsilon for all t, t' in I.
  Are these definitions equivalent?

Reading choices.
* Equivalent is read literally: the same continuous maps are quasi-geodesics under both
  definitions (no reparametrization allowed).
* The parameter interval is taken to be the whole real line (a = -infinity, b = infinity, which
  both definitions allow), so this is the special case of the question for that interval.
* The length l(f([a',b'])) of the path f restricted to [a',b'] is the variation
  `eVariationOn f (Set.Icc a' b')` (an extended nonnegative real, possibly infinite); the
  inequality is required for all a' <= b'.
* The parameters of the second definition are taken with lambda >= 1 and epsilon >= 0.
-/

namespace OMA.S_mo_389354

/-- The definition of Coornaert, Delzant, Papadopoulos for a path parametrized by the real line. -/
def IsCDPQuasiGeodesic {X : Type} [MetricSpace X] (lam k : ℝ) (f : ℝ → X) : Prop :=
  ∀ a' b' : ℝ, a' ≤ b' →
    eVariationOn f (Set.Icc a' b') ≤ ENNReal.ofReal (lam * dist (f a') (f b') + k)

/-- The definition of Bridson and Haefliger for a map defined on the real line. -/
def IsBHQuasiGeodesic {X : Type} [MetricSpace X] (lam ε : ℝ) (c : ℝ → X) : Prop :=
  ∀ t t' : ℝ, 1 / lam * dist t t' - ε ≤ dist (c t) (c t') ∧
    dist (c t) (c t') ≤ lam * dist t t' + ε

theorem main : ∀ (X : Type) [MetricSpace X] (f : ℝ → X), Continuous f →
    ((∃ lam k : ℝ, 1 ≤ lam ∧ 0 ≤ k ∧ IsCDPQuasiGeodesic lam k f) ↔
      (∃ lam ε : ℝ, 1 ≤ lam ∧ 0 ≤ ε ∧ IsBHQuasiGeodesic lam ε f)) := by
  sorry

end OMA.S_mo_389354
