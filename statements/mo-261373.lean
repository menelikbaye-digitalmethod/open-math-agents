import Mathlib

/-!
# Convex support of an exponential family and its mean parameter space M

Source: https://mathoverflow.net/questions/261373
Credit: @pankajarm

What is stated:
Positive confirmation of the relationship between the mean parameter space M and the convex
support K of a sigma-finite Borel measure nu on R^d conjectured by the asker:
M subseteq K subseteq closure M, and moreover interior K subseteq M (so K and M can differ
only on the boundary of K).

Reading choices:
We work on EuclideanSpace R (Fin d) with its Borel measurable space and assume nu is a
sigma-finite Borel measure (needed so that open balls of positive nu-measure admit measurable
subsets of positive finite measure, hence probability densities w.r.t. nu). The support of nu
is Mathlib's Measure.support, which on the second-countable space R^d coincides with the
smallest closed set whose complement has nu-measure zero. The mean parameter space M consists
of expectations integral x dP over probability measures P << nu for which the identity map is
P-integrable (so the Bochner integral is genuinely defined). The convex support K is the
closed convex hull closure (convexHull R nu.support).

Asks left out:
The terminology question asking whether convex support is standard terminology, the reference
request on boundary behavior and Choquet theory, and Brown's Theorem 3.6 realizing interior
points specifically via the exponential family (which the asker already cites as known).

How it is settled:
Proved directly in three parts: (1) M subseteq K via Jensen's inequality (Convex.integral_mem)
since P << nu implies P is supported on nu.support subseteq K; (2) K subseteq closure M by
showing M is convex and every x_0 in nu.support is approximated arbitrarily closely by the
mean of the normalized restriction of nu to a positive-finite-measure subset of ball(x_0, eps/2);
(3) interior K = interior (closure M) subseteq M using finite-dimensional convexity
(interior_nonempty_iff_affineSpan_eq_top and interior_closure_eq_interior_of_nonempty_interior).
-/

namespace OMA.S_mo_261373

def meanSpace {d : ℕ} (ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {μ | ∃ P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)),
    MeasureTheory.IsProbabilityMeasure P ∧
    MeasureTheory.Measure.AbsolutelyContinuous P ν ∧
    MeasureTheory.Integrable id P ∧ ∫ x, x ∂P = μ}

def convexSupport {d : ℕ} (ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closure (convexHull ℝ ν.support)

theorem main :
    ∀ (d : ℕ) (ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))),
      MeasureTheory.SigmaFinite ν →
        meanSpace ν ⊆ convexSupport ν ∧
        convexSupport ν ⊆ closure (meanSpace ν) ∧
        interior (convexSupport ν) ⊆ meanSpace ν := by
  sorry

end OMA.S_mo_261373
