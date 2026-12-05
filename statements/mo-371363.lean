import Mathlib

/-!
# Trade-off between covering number, ball radius and diameter of d-dimensional shapes

Source: https://mathoverflow.net/questions/371363
Credit: @Andyi955

Given any bounded subset `X` of `d`-dimensional Euclidean space (`d ≥ 1`), let `ℓ(X)` denote its
diameter (the supremum of distances between pairs of points in `X`, attaining the length of the
longest line segment between two points of `X` when `X` is compact and nonempty).

MathOverflow #371363 asks for a direct proof that for each dimension `d ≥ 1`, there exists a
positive constant `c` (depending only on `d`) such that for every bounded subset `X ⊆ ℝ^d` and
every integer `n ≥ 1`, `X` can be covered by `n` Euclidean balls of radius
`r ≤ c * ℓ(X) / n^(1/d)`.

## Encoding

* `d`-dimensional Euclidean space is represented by Mathlib's `EuclideanSpace ℝ (Fin d)`, which
  carries the standard Euclidean (`ℓ₂`) norm and metric rather than the `ℓ_∞` norm on `Fin d → ℝ`.
* A bounded `d`-dimensional shape `X` is encoded as a subset `X : Set (EuclideanSpace ℝ (Fin d))`
  satisfying `Bornology.IsBounded X` (which in particular covers all compact subsets of `ℝ^d`).
* The diameter `ℓ(X)` is `Metric.diam X`.
* Covering `X` by `n` Euclidean `d`-dimensional balls of radius `r ≥ 0` is encoded by a family of
  `n` centers `centers : Fin n → EuclideanSpace ℝ (Fin d)` such that
  `X ⊆ ⋃ i : Fin n, Metric.closedBall (centers i) r`. Using closed balls handles degenerate shapes
  of diameter `0` (empty sets and singletons) cleanly with `r = 0`, while for `Metric.diam X > 0`
  closed balls and open balls are equivalent up to an arbitrary factor `> 1` absorbed into `c`.
-/

namespace OMA.S_mo_371363

/-- **MathOverflow #371363**: For every dimension `d ≥ 1`, there exists a constant `c > 0`
(depending only on `d`) such that every bounded subset `X` of `d`-dimensional Euclidean space and
every integer `n ≥ 1` admit a covering of `X` by `n` closed Euclidean balls of radius
`0 ≤ r ≤ c * Metric.diam X / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))`. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∃ c : ℝ, 0 < c ∧
        ∀ (X : Set (EuclideanSpace ℝ (Fin d))), Bornology.IsBounded X →
          ∀ n : ℕ, 1 ≤ n →
            ∃ (r : ℝ) (centers : Fin n → EuclideanSpace ℝ (Fin d)),
              0 ≤ r ∧
              r ≤ c * Metric.diam X / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ∧
              X ⊆ ⋃ i : Fin n, Metric.closedBall (centers i) r := by
  sorry

end OMA.S_mo_371363
