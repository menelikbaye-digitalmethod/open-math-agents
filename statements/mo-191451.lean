import Mathlib

/-!
# Nearly injective Banach spaces (MathOverflow 191451)

Source: https://mathoverflow.net/questions/191451

Following Aronszajn and Panitchpakdi, for a cardinal `m` a metric space `X` is
`m`-hyperconvex if for every subset `A ⊆ X` with `|A| < m` and every
`f : A → ℝ` with `f x + f y ≥ d(x, y)` for all `x y ∈ A`, there is a point
`a ∈ X` with `d(a, x) ≤ f x` for all `x ∈ A` (equivalently: every family of fewer
than `m` pairwise intersecting closed balls has a common point).  The question text
writes `a ∈ A`, which is a typo for `a ∈ X` (with `a ∈ A` no space with two points
would even be `3`-hyperconvex); we use the standard definition with `a ∈ X`.

The question asks whether there are `m`-hyperconvex real Banach spaces which are
not `(m+1)`-hyperconvex for a finite `m ≥ 4`, and whether they can be
finite-dimensional.  We state the positive answer to both parts: there is a finite
`m ≥ 4` and a finite-dimensional real Banach space that is `m`-hyperconvex but not
`(m+1)`-hyperconvex.
-/

namespace OMA.S_mo_191451

universe u

/-- Aronszajn–Panitchpakdi `m`-hyperconvexity of a metric space, for a cardinal `m`. -/
def IsHyperconvex (m : Cardinal.{u}) (X : Type u) [MetricSpace X] : Prop :=
  ∀ A : Set X, Cardinal.mk A < m → ∀ f : A → ℝ,
    (∀ x y : A, dist (x : X) (y : X) ≤ f x + f y) →
      ∃ a : X, ∀ x : A, dist a (x : X) ≤ f x

/-- There is a finite `m ≥ 4` and a (finite-dimensional) real Banach space that is
`m`-hyperconvex but not `(m+1)`-hyperconvex. -/
theorem main : ∃ m : ℕ, 4 ≤ m ∧
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      CompleteSpace E ∧ FiniteDimensional ℝ E ∧
      IsHyperconvex (m : Cardinal) E ∧ ¬ IsHyperconvex ((m + 1 : ℕ) : Cardinal) E := by
  sorry

end OMA.S_mo_191451
