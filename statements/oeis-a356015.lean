import Mathlib

/-!
# OEIS A356015: a(n) ~ c * n!

Source: https://oeis.org/A356015
Credit: @max-otc

Claim: a(n) = n! * Sum_{k=1..n} 1/(k * floor(n/k)!) satisfies a(n) ~ c * n! with c = 0.95488757...
Conventions: offset 1, a is valued in ℚ (the values are integers), n / k is floor division in ℕ.
The constant is only given to 8 digits, so it is formalized as some real c in [0.95488757, 0.95488758].
Not stated here: any closed form for c.
-/

namespace OMA.S_oeis_a356015

/-- a(n) = n! * Sum_{k=1..n} 1/(k * floor(n/k)!), computed in ℚ. -/
def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * ((n / k).factorial : ℚ))

theorem main : ∃ c : ℝ, (0.95488757 : ℝ) ≤ c ∧ c ≤ 0.95488758 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * (n.factorial : ℝ)) := by
  sorry

end OMA.S_oeis_a356015
