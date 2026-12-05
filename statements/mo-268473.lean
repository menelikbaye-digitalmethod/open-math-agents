import Mathlib

/-!
# A gradient trajectory connecting boundary components in an annulus

Source: https://mathoverflow.net/questions/268473 (aglearner, 28 April 2017)
Credit: @sobrien032

> Lemma. Let $C$ be an annulus in $\mathbb R^2$ given by inequalities $1\le x^2+y^2\le 2$.
> Let $f$ be a smooth function on $C$, whose gradient vanishes only in the interior of $C$ and
> whose only critical points are isolated minima. Then there is a gradient trajectory of $f$
> that joins two boundaries of the annulus.

`main` states that every such function has a gradient trajectory joining the two boundary circles.

Conventions:
* `Plane` is the real Euclidean plane with its standard inner product. Its squared norm is
  $x^2+y^2$, so `annulus` is the prescribed closed annulus with radii $1$ and $\sqrt{2}$.
* Smoothness on the closed annulus means smoothness on an open neighborhood `U` containing it.
  The index `∞` means $C^\infty$. The values outside the annulus are used to represent a smooth
  extension, and the gradient on the annulus is independent of that choice.
* The critical set inside the closed annulus is the zero set of the Euclidean gradient there.
  Its points have both radial inequalities strict and satisfy Mathlib's `IsLocalMin`.
  Mathlib's `IsDiscrete` says that each point of the critical set is isolated in that set.
  The critical set may be empty and the minima may be degenerate.
* A joining trajectory is an integral-curve segment for the positive gradient on a compact
  time interval of positive length. It stays in the closed annulus and has one endpoint on
  each circle. Mathlib's `HasDerivWithinAt` gives the endpoint derivatives
  within the time interval. The definition permits tangencies and either order of traversal.
* The requests for a reference or a five-line proof are expository. The statement gives the lemma.
-/

namespace OMA.S_mo_268473

open Set
open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def annulus : Set Plane := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt 2}

def JoinsBoundaries (f : Plane → ℝ) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → Plane), a < b ∧ MapsTo γ (Icc a b) annulus ∧
    ((‖γ a‖ = 1 ∧ ‖γ b‖ = Real.sqrt 2) ∨
      (‖γ a‖ = Real.sqrt 2 ∧ ‖γ b‖ = 1)) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt γ (gradient f (γ t)) (Icc a b) t

theorem main :
    ∀ (f : Plane → ℝ) (U : Set Plane), IsOpen U → annulus ⊆ U →
    ContDiffOn ℝ ∞ f U →
    (∀ x ∈ annulus, gradient f x = 0 →
      1 < ‖x‖ ∧ ‖x‖ < Real.sqrt 2 ∧ IsLocalMin f x) →
    IsDiscrete {x | x ∈ annulus ∧ gradient f x = 0} →
    JoinsBoundaries f := by
  sorry

end OMA.S_mo_268473
