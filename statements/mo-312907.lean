import Mathlib

/-!
# Dual representation of problems involving f-divergences
Source: https://mathoverflow.net/questions/312907

Counterexample to a finite minimum in both questions, in density coordinates.
Use Lebesgue probability on [0,1] and payoff Z=0. A nonnegative measurable d
with integral one represents the probability with density d. Its mean under
the reference is one, so its variance is the displayed integral. This integral
is also the divergence for φ(t)=(t-1)^2 on t≥0, extended by +∞ on t<0
(the latter branch is never used on a density).
-/
namespace OMA.S_mo_312907
open MeasureTheory

theorem main : ∀ B : ℝ, ∃ d : unitInterval → ℝ,
    Measurable d ∧ (∀ x, 0 ≤ d x) ∧ MemLp d 2 volume ∧
    (∫ x, d x) = 1 ∧ B < ∫ x, (d x - 1)^2 := by sorry

end OMA.S_mo_312907
