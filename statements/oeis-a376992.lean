import Mathlib

/-!
# OEIS A376992: least n-digit prime of the form j^2 + (j+1)^2

Source: https://oeis.org/A376992
Credit: @max-otc

Claim: a(n) is the least n-digit prime of the form j^2 + (j+1)^2, and the conjecture is that a(n+1)/a(n) ~ 10, i.e. the ratio tends to 10 as n tends to infinity.
Conventions: offset 1, with j ranging over the natural numbers. The ratio is taken in ℝ. The value a 0 is junk (sInf of the empty set, which is 0) and does not affect the limit.
-/

namespace OMA.S_oeis_a376992

/-- `a n` is the least n-digit prime of the form j^2 + (j+1)^2. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (Nat.digits 10 p).length = n ∧ ∃ j : ℕ, p = j ^ 2 + (j + 1) ^ 2}

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a376992
