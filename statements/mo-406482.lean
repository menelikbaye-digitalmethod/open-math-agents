import Mathlib

/-!
# MathOverflow 406482: Realizing Gromov-Hausdorff convergence as Hausdorff convergence

Source: https://mathoverflow.net/questions/406482
Credit: @YevhenDiachenko0

Main question: given metric spaces `X_n` converging to `X_∞` in the Gromov-Hausdorff sense, can
all the `X_n` be embedded isometrically in one metric space `Z` so that
`d_H(X_n, X_m) = d_GH(X_n, X_m)` for all `n`, `m`? Auxiliary question 1 of the post asks the same
for any `N` compact metric spaces. The statement is that at least one of the two holds.

Conventions. Spaces are nonempty compact metric spaces, taken as points of Mathlib's
Gromov-Hausdorff space `GHSpace` (`dist` there is the Gromov-Hausdorff distance, `(X n).Rep` a
representative). `Z` ranges over metric spaces in `Type`; this loses nothing, since the union of
the copies is separable and embeds isometrically in the space of bounded real sequences.
The post phrases auxiliary question 1 with a metric on the disjoint union; such a metric gives a
space `Z` as here, so the form with an arbitrary `Z` is the more permissive one.
-/

namespace OMA.S_mo_406482

open GromovHausdorff

/-- The main question: every Gromov-Hausdorff convergent sequence of (nonempty compact) metric
spaces can be embedded isometrically into one metric space `Z` so that the Hausdorff distance of
the copies of `X n` and `X m` equals their Gromov-Hausdorff distance, for all `n`, `m`. -/
def SeqRealizable : Prop :=
  ∀ (X : ℕ → GHSpace) (Xinf : GHSpace),
    Filter.Tendsto X Filter.atTop (nhds Xinf) →
    ∃ (Z : Type) (_ : MetricSpace Z) (f : (n : ℕ) → (X n).Rep → Z),
      (∀ n, Isometry (f n)) ∧
      ∀ n m, Metric.hausdorffDist (Set.range (f n)) (Set.range (f m)) = dist (X n) (X m)

/-- Auxiliary question 1: the same for any `N` compact metric spaces. -/
def FinRealizable : Prop :=
  ∀ (N : ℕ) (X : Fin N → GHSpace),
    ∃ (Z : Type) (_ : MetricSpace Z) (f : (n : Fin N) → (X n).Rep → Z),
      (∀ n, Isometry (f n)) ∧
      ∀ n m, Metric.hausdorffDist (Set.range (f n)) (Set.range (f m)) = dist (X n) (X m)

theorem main : SeqRealizable ∨ FinRealizable := by
  sorry

end OMA.S_mo_406482
