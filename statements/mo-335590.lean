import Mathlib

/-!
# Extension of a δ-subharmonic function that is subharmonic on a reduced domain

Source: https://mathoverflow.net/questions/335590
Credit: @yhay81

The question: let `B` be a ball in `ℝ^m` and let `u` and `s` be subharmonic on `B`. Let `F` be a
closed subset of the closure of `B` with empty interior, and suppose that `v = u - s` is
subharmonic on `B \ F`. Is `v` subharmonic on `B`?

`ℝ^m` is `EuclideanSpace ℝ (Fin m)` with Lebesgue measure. A function `f` is subharmonic on an
open set `U` when it is upper semicontinuous on `U` and satisfies the sub-mean-value inequality
on every closed ball contained in `U`, the function being integrable on that ball. For
real-valued functions on open sets this is the usual notion (a real-valued subharmonic function
is locally integrable, and the local sub-mean-value property gives it on every ball in `U`).

Here `u` and `s` are real-valued, so that `v = u - s` is defined everywhere; subharmonic
functions taking the value `-∞` are not considered. `B` is the open ball of center `c` and
radius `ρ > 0`. The statement below is the claim that the answer is yes.
-/

namespace OMA.S_mo_335590

open MeasureTheory Metric

/-- `f` is subharmonic on `U`: upper semicontinuous on `U`, integrable on every closed ball
inside `U`, and not larger at the center than its average over that ball. -/
def SubharmonicOn {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  UpperSemicontinuousOn f U ∧
    ∀ x r, 0 < r → closedBall x r ⊆ U →
      IntegrableOn f (closedBall x r) ∧ f x ≤ ⨍ y in closedBall x r, f y

theorem main :
    ∀ (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (u s : EuclideanSpace ℝ (Fin m) → ℝ)
      (F : Set (EuclideanSpace ℝ (Fin m))),
      0 < ρ → SubharmonicOn u (ball c ρ) → SubharmonicOn s (ball c ρ) →
      IsClosed F → F ⊆ closure (ball c ρ) → interior F = ∅ →
      SubharmonicOn (fun x => u x - s x) (ball c ρ \ F) →
      SubharmonicOn (fun x => u x - s x) (ball c ρ) := by
  sorry

end OMA.S_mo_335590
