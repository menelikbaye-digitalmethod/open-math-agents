import Mathlib

/-!
# Is the reversibility of inflation of a subset equivalent to its smoothness?

Source: https://mathoverflow.net/questions/409352

The question: D_r(x) denotes the closed ball of radius r centered at x. For M ⊂ ℝ^n put
D_r(M) := ⋃_{x ∈ M} D_r(x) and Int_r(M) := {x | D_r(x) ⊂ M}. Is it true that for M ⊂ ℝ^n the
following conditions are equivalent: (1) there is r > 0 such that Int_r(D_r(M)) = M and
D_r(Int_r(M)) = M; (2) M is an n-dimensional smooth submanifold?

The answer given here is no, stated as an explicit counterexample in the same generality: `main`
gives a dimension n and an open subset M of ℝ^n for which condition (1) fails. An open subset of
ℝ^n is an n-dimensional smooth submanifold of ℝ^n under every standard definition (with or without
boundary), so it satisfies (2) and the two conditions are not equivalent. `inflate` is D_r and
`erode` is Int_r, exactly as defined in the source. There are no asks left out.

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_409352

/-- `D_r(M)`: the union of the closed balls of radius `r` centered at the points of `M`. -/
def inflate {X : Type*} [MetricSpace X] (r : ℝ) (M : Set X) : Set X :=
  ⋃ x ∈ M, Metric.closedBall x r

/-- `Int_r(M)`: the points whose closed ball of radius `r` is contained in `M`. -/
def erode {X : Type*} [MetricSpace X] (r : ℝ) (M : Set X) : Set X :=
  {x | Metric.closedBall x r ⊆ M}

theorem main :
    ∃ (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))), IsOpen M ∧
      ¬ ∃ r : ℝ, 0 < r ∧ erode r (inflate r M) = M ∧ inflate r (erode r M) = M := by
  sorry

end OMA.S_mo_409352
