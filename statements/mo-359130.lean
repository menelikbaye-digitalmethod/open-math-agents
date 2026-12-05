import Mathlib

/-!
# First moments of the uniform distribution on a curve from (0,0) to (1,1)
Source: https://mathoverflow.net/questions/359130

The curve Γ is the graph of a continuous, monotonically increasing f on [0,1]
with f(0) = 0 and f(1) = 1, and (X, Y) is uniformly distributed on Γ with
respect to arc length, so E(X) = (1/M) ∫_Γ x ds and E(Y) = (1/M) ∫_Γ y ds with
M the length of Γ. The post asks which pairs (E(X), E(Y)) occur and, as its
one concrete claim, states that no such curve exists when both E(X) and E(Y)
are strictly less than 1/2. There is no posted answer.

This file states that this claim is false: there is such an f with E(X) < 1/2
and E(Y) < 1/2. It does not address the general question of characterizing all
attainable pairs (E(X), E(Y)).

Modelling: f is required to be Lipschitz, so that the graph has arc-length
element ds = √(1 + f'(x)²) dx; then M, E(X) and E(Y) are the integrals `len`,
`EX`, `EY` below (without such a regularity condition this formula would not
compute arc length). `0 < len f` is part of the statement, so no division by
zero is involved. The function is required to be strictly increasing, which
covers both readings of monotonically increasing.
-/
namespace OMA.S_mo_359130

open MeasureTheory

/-- The arc-length density `√(1 + f'(x)²)` of the graph of `f`. -/
noncomputable def ds (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (1 + deriv f x ^ 2)

/-- The length `M` of the graph of `f` over `[0, 1]`. -/
noncomputable def len (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, ds f x

/-- `E(X) = (1/M) ∫_Γ x ds`. -/
noncomputable def EX (f : ℝ → ℝ) : ℝ := (∫ x in (0 : ℝ)..1, x * ds f x) / len f

/-- `E(Y) = (1/M) ∫_Γ y ds`. -/
noncomputable def EY (f : ℝ → ℝ) : ℝ := (∫ x in (0 : ℝ)..1, f x * ds f x) / len f

theorem main :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∃ K : ℝ, ∀ x y : ℝ, |f x - f y| ≤ K * |x - y|) ∧
      0 < len f ∧ EX f < 1 / 2 ∧ EY f < 1 / 2 := by
  sorry

end OMA.S_mo_359130
