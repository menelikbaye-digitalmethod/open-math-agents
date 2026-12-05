import Mathlib

/-!
# What is the boundary of the set of points at distance more than alpha from the boundary?

Source: https://mathoverflow.net/questions/321329
Credit: @xor2k

The question (MathOverflow 321329) reads, in its revised version:
  Let Omega is a bounded and convex open domain in R^n, and alpha >= 0 a real number, alpha is
  smaller than some epsilon > 0, what (regularity) assumptions should imposed on Omega and
  partial Omega to ensure that
  partial { x in Omega : dist(x, partial Omega) > alpha } = { x in Omega : dist(x, partial Omega) = alpha }?

What is stated: the answer that no regularity assumption is needed. For every nonempty bounded
convex open set Omega in R^n there is an epsilon > 0 such that the equality holds for every alpha
with 0 < alpha < epsilon. The earlier parts of the post (the boundary for a general domain, the
reduced boundary) are not stated: they ask for descriptions, not for a definite claim.

Reading choices:
* R^n is `EuclideanSpace ℝ (Fin n)`, the boundary is `frontier`, dist(x, A) is
  `Metric.infDist x A`.
* alpha = 0 is excluded: then the left side is the boundary of Omega and the right side is empty,
  so the equality fails for every nonempty bounded open set in R^n with n >= 1; the question
  asks for small alpha, and the strict inequality 0 < alpha is the only case where an answer
  can hold.
* The epsilon may depend on Omega (the question says some epsilon > 0).
-/

namespace OMA.S_mo_321329

open Metric

/-- For every nonempty bounded convex open set `Ω` there is `ε > 0` such that for `0 < α < ε`
the boundary of `{x ∈ Ω | dist(x, ∂Ω) > α}` is `{x ∈ Ω | dist(x, ∂Ω) = α}`. -/
theorem main : ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen Ω →
    Bornology.IsBounded Ω → Convex ℝ Ω → Ω.Nonempty →
    ∃ ε > 0, ∀ α : ℝ, 0 < α → α < ε →
      frontier {x | x ∈ Ω ∧ α < infDist x (frontier Ω)} =
        {x | x ∈ Ω ∧ infDist x (frontier Ω) = α} := by
  sorry

end OMA.S_mo_321329
