import Mathlib

/-!
# The product of two completely monotone functions is completely monotone

Source: https://arxiv.org/abs/2411.17670, Theorem 2.3 (V. E. Sándor Szabó, "Completely and
logarithmically completely monotone functions")

A real function f on an interval I is completely monotone (Definition 1.1 of the paper) if it has
derivatives of all orders on I and (-1)^n f^(n)(x) ≥ 0 for every n = 0, 1, 2, ... and every x in I.
Theorem 2.3 states that if f and g are completely monotone on an interval I, then so is their
product f g.

Modelling notes. The interval I is an arbitrary order-connected subset of ℝ (open, closed,
half-open, bounded or unbounded). Functions are total functions ℝ → ℝ, and only their values on I
matter: smoothness is `ContDiffOn ℝ ∞ f I` and the derivatives are taken within I
(`iteratedDerivWithin`), which at an endpoint belonging to I gives the one-sided derivative. This
is the theorem of the paper itself; the open problem on the psi function posed at the end of the
paper is not what is stated here.
-/

namespace OMA.S_arxiv_2411_17670

open scoped ContDiff

/-- `f` is completely monotone on `I`: it is smooth on `I` and `(-1)^n f^(n)(x) ≥ 0` for all
`n ≥ 0` and all `x ∈ I`, derivatives being taken within `I`. -/
def CompletelyMonotoneOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ f I ∧ ∀ n : ℕ, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n f I x

theorem main : ∀ (I : Set ℝ) (f g : ℝ → ℝ), I.OrdConnected →
    CompletelyMonotoneOn f I → CompletelyMonotoneOn g I →
    CompletelyMonotoneOn (fun x => f x * g x) I := by
  sorry

end OMA.S_arxiv_2411_17670
