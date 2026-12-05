import Mathlib

/-!
# Erdős Problem 953

Source: https://www.erdosproblems.com/953 ([Er77c])
Credit: @Ezio99

## The problem

Let $A\subset \{ x\in \mathbb{R}^2 : \lvert x\rvert <r\}$ be a measurable set with no integer
distances, that is, such that $\lvert a-b\rvert \not\in \mathbb{Z}$ for any distinct $a,b\in A$.
How large can the measure of $A$ be?

A problem of Erdős and Sárközi. The source page records that the trivial upper bound is $O(r)$,
and that Koizumi and Kovač observed (in the forum comments) that Sárközy's lower bound for
Problem 466 adapts to give a lower bound $\gg_\epsilon r^{1/2-\epsilon}$ for every $\epsilon>0$.
In the forum thread (April and May 2026) Chojecki gave a proof of the upper bound
$M(r) \ll r^{1/2}$ for $r \geq 1$ (Delsarte's method with a positive definite radial kernel built
from dilates of the Bessel function $J_0$), checked by Kovač, so that $M(r) = r^{1/2+o(1)}$.
A forum comment (AllenHart, May 2026) reports a Lean formalization of that upper bound. These
forum results are not refereed publications.

## Formalization notes

* The plane is `EuclideanSpace ℝ (Fin 2)` with its Euclidean distance and Lebesgue measure
  `MeasureTheory.volume`. The region $\{x : \lvert x\rvert < r\}$ is the open ball
  `Metric.ball 0 r`.
* No integer distances: for distinct `a b ∈ A`, `dist a b` is not equal to any integer. Since
  `dist a b > 0` for distinct points, this is the same as never being a positive integer.
* `maxMeasure r` is the supremum, in `ℝ≥0∞`, of `volume A` over all admissible `A`. It is at
  most the area of the ball, so it is finite; the empty set is admissible, so the supremum is
  over a nonempty family.
* The question asks for the order of magnitude of `maxMeasure r`. It is open-ended, so, as for
  other open-ended problems, `main` states the strongest recorded answer: an upper bound
  `maxMeasure r ≤ C * sqrt r` for all `r ≥ 1` (some constant `C`), and for every `ε > 0` a lower
  bound `c * r ^ (1/2 - ε) ≤ maxMeasure r` for all large `r` (some constant `c > 0` depending on
  `ε`). Together these say `maxMeasure r = r ^ (1/2 + o(1))`. Whether `maxMeasure r` is of exact
  order `sqrt r` is not stated.
-/

namespace OMA.S_erdos_953

open MeasureTheory Filter

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `A` has no integer distances: no two distinct points of `A` are an integer distance apart. -/
def NoIntegerDistances (A : Set Plane) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ n : ℤ, dist a b ≠ n

/-- `A` is admissible for radius `r`: measurable, inside the open disc of radius `r` about the
origin, and with no integer distances. -/
def Admissible (r : ℝ) (A : Set Plane) : Prop :=
  MeasurableSet A ∧ A ⊆ Metric.ball (0 : Plane) r ∧ NoIntegerDistances A

/-- The largest measure of an admissible set for radius `r` (a supremum in `ℝ≥0∞`). -/
noncomputable def maxMeasure (r : ℝ) : ENNReal :=
  ⨆ (A : Set Plane) (_ : Admissible r A), volume A

/-- Erdős Problem 953: the largest measure of a measurable subset of the disc of radius `r` with
no integer distances is `r ^ (1/2 + o(1))`; precisely, it is `O(sqrt r)` for `r ≥ 1`, and for every
`ε > 0` it is at least a positive constant times `r ^ (1/2 - ε)` for all large `r`. -/
theorem main :
    (∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → maxMeasure r ≤ ENNReal.ofReal (C * Real.sqrt r)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ r : ℝ in atTop, ENNReal.ofReal (c * r ^ ((1 : ℝ) / 2 - ε)) ≤ maxMeasure r) := by
  sorry

end OMA.S_erdos_953
