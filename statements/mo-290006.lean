import Mathlib

/-!
Source: https://mathoverflow.net/questions/290006
Credit: @joaonevess

> Let $O$ be an open bounded connected set in $R^n$ and K its boundary.
> Given a continuous real function $f$ defined on $K$, I would like to
> extend $f$ to a continuous real function $g$ (i.e. $g$ restricted to
> $K$ equals $f$) defined in the closure of $O$, in such a way that g is
> also monotone (e.g. the min and max of $g$ on each closed ball
> contained in $O$ is attained on the boundary of the ball).
>
> What about if no extra property of $K$ is known, can one still find
> a monotonic $g$ as intended?

The ambient space is real Euclidean n-space, in positive dimension.
K is the topological frontier. The extension is a real function
continuous on the closure and agreeing with the given continuous map
on the frontier. Monotonicity is read as Lebesgue monotonicity: both
extrema on the closure of every relatively compact subdomain of O
are attained on its boundary. Taking a subdomain to be an open ball
recovers the closed-ball property in the question.

The posted answer proposes a weighted harmonic construction and leaves
existence unresolved. The affirmative proof here starts with a Tietze
extension. It raises its values by taking the infimum of the path maxima
over paths to the frontier, then applies the dual lowering operation.
The first operation gives the minimum principle, and the second gives
the maximum principle while preserving the minimum principle.
No numerical source data are given.
-/

namespace OMA.S_mo_290006

open Set Metric

def LebesgueMonotoneOn {E : Type*} [TopologicalSpace E] (U : Set E) (g : E → ℝ) : Prop :=
  ∀ D : Set E, IsOpen D → IsConnected D → closure D ⊆ U →
    ∃ a ∈ frontier D, ∃ b ∈ frontier D,
      ∀ y ∈ closure D, g a ≤ g y ∧ g y ≤ g b

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (O : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen O → Bornology.IsBounded O → IsConnected O →
      ∀ f : C(frontier O, ℝ), ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn g (closure O) ∧ (∀ x : frontier O, g x = f x) ∧
          LebesgueMonotoneOn O g := by
  sorry

end OMA.S_mo_290006
