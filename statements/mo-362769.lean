import Mathlib

/-!
# Overbidding can pay off when the losers share the winner's surplus payment

Source: https://mathoverflow.net/questions/362769, the question body. Three roommates bid
for the big room; the winner pays `p/3 + δ` and each of the two losers pays `p/3 - δ/2`. The
question asks whether, if `δ` is set by an English auction, it still holds that each bidder
`i` is never incentivized to bid higher than their value `vᵢ`. The comments answer no
("bidding your true value is no longer weakly dominant").

The model (the outcome of an English auction): bids `b : Fin 3 → ℝ`; the winner is a highest
bidder, ties going to the smallest index; `δ` is the second-highest bid (the price at which
the last opponent drops out). Measured against paying `p/3`, bidder `i` with value `v` gets
`v - δ` on winning and `δ/2` on losing. The statement is the property the question asks
about: for every bidder, value `v ≥ 0`, nonnegative bids of the others and every bid
`c ≥ v`, bidding `v` gives at least the utility of bidding `c` (truthful bidding weakly
dominates overbidding).

Credit: @yhay81

Not stated: the comment's and the answer's Nash equilibrium `δ = v/2` for values drawn
uniformly from `[0, 1]`.
-/

namespace OMA.S_mo_362769

/-- The second-highest of three bids. -/
noncomputable def secondBid (b : Fin 3 → ℝ) : ℝ :=
  max (min (b 0) (b 1)) (max (min (b 0) (b 2)) (min (b 1) (b 2)))

/-- Bidder `i` wins: a highest bid, ties going to the smallest index. -/
def Wins (b : Fin 3 → ℝ) (i : Fin 3) : Prop :=
  (∀ j, j < i → b j < b i) ∧ (∀ j, i < j → b j ≤ b i)

open Classical in
/-- Utility of bidder `i` with value `v` under bids `b`, relative to paying `p/3`. -/
noncomputable def utility (v : ℝ) (b : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if Wins b i then v - secondBid b else secondBid b / 2

theorem main : ∀ (i : Fin 3) (v : ℝ), 0 ≤ v → ∀ b : Fin 3 → ℝ, (∀ j, 0 ≤ b j) →
    ∀ c : ℝ, v ≤ c → utility v (Function.update b i c) i ≤ utility v (Function.update b i v) i := by
  sorry

end OMA.S_mo_362769
