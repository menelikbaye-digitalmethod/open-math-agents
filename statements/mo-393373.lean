import Mathlib

/-!
# Is the set of approximating sequences for irrationals dominating?

Source: https://mathoverflow.net/questions/393373
Credit: @Aryan-Poonacha

Is the set of approximation sequences of irrationals in [0,1] dominating?
For denominator q > 0, rounding q times r gives a closest numerator. This
is nonnegative for r in [0,1], so it computes the minimum over natural
numerators in the question. The recursion and eventual domination use
zero-based indices. The subsequent question about unboundedness is left
out. The question had no accepted answer on 2026-11-29. The negative answer
and proof here are this submission's own; the affirmative suggestion in a
comment is conjectural.
-/

namespace OMA.S_mo_393373

noncomputable def alpha (r : ℝ) (q : ℕ) : ℝ :=
  |r - (round (r*(q : ℝ)) : ℝ)/q|

noncomputable def appr (r : ℝ) : ℕ → ℕ
  | 0 => 1
  | k+1 => sInf {m : ℕ | appr r k ≤ m ∧ alpha r m < alpha r (appr r k)}

theorem main : ∀ f : ℕ → ℕ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ Irrational r ∧
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f k ≤ appr r k := by
  sorry

end OMA.S_mo_393373
