import Mathlib

/-!
# Waring problem for real exponents

Source: https://mathoverflow.net/questions/405241
Credit: @jagraj28

Roland Bacher (MathOverflow, 2021-10-01): Given λ > 1 and d ∈ ℕ, we consider the set
W(λ,d) = { x_1^λ + ... + x_d^λ : 0 ≤ x_1 ≤ x_2 ≤ ... ≤ x_d } of all possible sums of
(at most) d integers to the power λ.
Question: Does there always exist a smallest integer w(λ) such that W(λ, w(λ)) has only
bounded gaps?

Interpretation choices:
- The x_i range over the nonnegative integers (0 ≤ x_1 ≤ ... ≤ x_d); the ordering only removes
  repetitions, so we sum over arbitrary functions `Fin d → ℕ`. Zero summands give the
  sums of at most d powers, since 0 ^ λ = 0 for λ > 1.
- x ^ λ (written x ^ l) is the real power `Real.rpow` of the natural number x cast to ℝ, l ∈ ℝ, l > 1.
- A smallest such integer exists iff some d ∈ ℕ works (well-ordering of ℕ), so the question
  is stated as: for every real λ > 1 there is d ∈ ℕ with W(λ, d) having bounded gaps.
- W(λ, d) is a subset of [0, ∞); it has bounded gaps iff there is a bound B such that every
  interval [t, t + B] with t ≥ 0 meets W(λ, d) (equivalently, consecutive elements of
  W(λ, d) differ by at most B).
- Only the main (bold) question is formalized; the follow-up about w'(λ) for non-integral λ
  is not part of this statement.
-/

namespace OMA.S_mo_405241

/-- `W l d` is the set of all sums `x_1 ^ l + ... + x_d ^ l` with nonnegative integers `x_i`. -/
def W (l : ℝ) (d : ℕ) : Set ℝ :=
  {s | ∃ x : Fin d → ℕ, s = ∑ i, ((x i : ℕ) : ℝ) ^ l}

/-- A set of reals has bounded gaps on `[0, ∞)`: some `B` such that every `[t, t + B]`,
`t ≥ 0`, meets the set. -/
def BoundedGaps (S : Set ℝ) : Prop :=
  ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ s ∈ S, t ≤ s ∧ s ≤ t + B

theorem main : ∀ l : ℝ, 1 < l → ∃ d : ℕ, BoundedGaps (W l d) := by
  sorry

end OMA.S_mo_405241
