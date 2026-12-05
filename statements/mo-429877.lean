import Mathlib

/-!
# Are there rational a,b with a+be=1/ln 2?

Source: https://mathoverflow.net/questions/429877
Credit: @JeremyDevs

Question (MathOverflow 429877, 2022). Are there rational `a` and `b` with `a + b e = 1/ln 2`?
The absence of such rationals follows from Schanuel's conjecture; is there a proof without that
conjecture?

`main` states that there are no such rational numbers.
-/

namespace OMA.S_mo_429877

/-- There are no rational numbers `a, b` with `a + b e = 1 / ln 2`. -/
theorem main : ¬ ∃ a b : ℚ, (a : ℝ) + (b : ℝ) * Real.exp 1 = 1 / Real.log 2 := by
  sorry

end OMA.S_mo_429877
