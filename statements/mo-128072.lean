import Mathlib

/-!
# A sufficient condition for a polynomial sublevel set to be bounded

Source: https://mathoverflow.net/questions/128072
Credit: @joaonevess

given a polynomial p, over R, multi-variate, is there a sufficient condition
on its parameters such that {$x~ | ~p(x)\leq 0$} is bounded?

The score-two answer supplies the requested sufficient condition:
If you require that $[p](u)>0$ for any $u\in\mathbb{R}^n$ of length $1$
then you get the desired conclusion. Here $[p]$ is its top-degree
homogeneous part. We use Mathlib's multivariate polynomials, total degree,
and homogeneous component. Length and boundedness are Euclidean, and
polynomial evaluation uses the point's coordinates.

On the compact unit sphere, the leading part has a uniform positive
lower bound and the sum of the absolute values of the lower-degree
parts has a uniform upper bound. Scaling from the sphere then gives
positivity outside a ball. There is no numerical source data to check.
-/

namespace OMA.S_mo_128072

open Metric Bornology

theorem main : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ),
    (∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      MvPolynomial.eval (fun i => u i) (MvPolynomial.homogeneousComponent p.totalDegree p) > 0) →
    IsBounded {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval (fun i => x i) p ≤ 0} := by
  sorry

end OMA.S_mo_128072
