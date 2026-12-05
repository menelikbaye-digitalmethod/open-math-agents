import Mathlib

/-!
# "Snowflaked" Hausdorff metric

Source: https://mathoverflow.net/questions/393133 (TomCat, 18 May 2021).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, quoted from the source:

> Let `(X, d_X)` be a compact metric space and let `Comp(X)` be the set of closed subsets of
> `X` with the Hausdorff metric
> `D(A,B) = max { sup_{b ∈ B} d_A(b), sup_{a ∈ A} d_B(a) }`.
> Let `α > 0` and define `D_α` on `Comp(X)` as follows:
> `D_α(A,B) = max { sup_{b ∈ B} d_A^α(b), sup_{a ∈ A} d_B^α(a) }`.
> The metric `D_α` seems to just be the Hausdorff distance on the snowflake `(X, d_X^α)`.
> But I wonder, has anyone else seen this object in the literature before?

The literature request is not a mathematical statement. The definite claim is the sentence
"`D_α` seems to just be the Hausdorff distance on the snowflake `(X, d_X^α)`". In the comments
the asker confirms that this means `D_α(A,B) = D(A,B)^α`, and says that the case `α > 1`
(where `d_X^α` need not be a metric) is meant too. So `α` ranges over all reals `α > 0`.
Both readings of the claim are stated, as a conjunction:

1. `D_α(A,B) = D(A,B)^α`;
2. `D_α(A,B)` is the Hausdorff distance computed with `d_X^α` in place of `d_X`, that is
   `max { sup_{b ∈ B} inf_{a ∈ A} d_X(a,b)^α, sup_{a ∈ A} inf_{b ∈ B} d_X(b,a)^α }`.

How the notions are read:

* `d_A(b) = inf_{a ∈ A} d_X(a,b)` is Mathlib's `Metric.infDist b A`, and `d_A^α(b)` is
  `(d_A(b))^α`, the real power `Real.rpow`.
* `D` is Mathlib's `Metric.hausdorffDist`. For nonempty subsets of a compact (hence bounded)
  space it is exactly the max of the two suprema in the question.
* `Comp(X)` is read as the nonempty closed subsets of `X`, the standard domain of the
  Hausdorff metric. For the empty set the suprema and infima above are not finite reals.
* Suprema and infima are real `⨆`/`⨅` over subtypes. All the families involved are nonempty
  and bounded, so these are the true suprema and infima.
-/

namespace OMA.S_mo_393133

open Metric

universe u

/-- The question's `D_α(A,B) = max { sup_{b ∈ B} d_A(b)^α, sup_{a ∈ A} d_B(a)^α }`. -/
noncomputable def snowD {X : Type u} [MetricSpace X] (α : ℝ) (A B : Set X) : ℝ :=
  max (⨆ b : B, infDist (b : X) A ^ α) (⨆ a : A, infDist (a : X) B ^ α)

/-- The Hausdorff distance on the snowflake `(X, d_X^α)`: the Hausdorff formula with
`d_X(x,y)^α` in place of `d_X(x,y)`. -/
noncomputable def snowflakeHausdorff {X : Type u} [MetricSpace X] (α : ℝ) (A B : Set X) : ℝ :=
  max (⨆ b : B, ⨅ a : A, dist (a : X) (b : X) ^ α) (⨆ a : A, ⨅ b : B, dist (b : X) (a : X) ^ α)

theorem main : ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (α : ℝ), 0 < α →
    ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty →
      snowD α A B = hausdorffDist A B ^ α ∧ snowD α A B = snowflakeHausdorff α A B := by
  sorry

end OMA.S_mo_393133
