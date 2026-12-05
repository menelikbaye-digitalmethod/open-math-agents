import Mathlib

/-!
# OEIS A356459: a(n) ~ c * n! * n^2

Source: https://oeis.org/A356459
Credit: @max-otc

Claim: a(n) ~ c * n! * n^2 for a constant c = 0.5732..., where a(n) = n! * Sum_{k=1..n} Sum_{d|k} d/(k/d)!.
Conventions: offset 1; a(n) is computed in ℕ as Sum_{k=1..n} Sum_{d|k} d * (n! / (k/d)!), which is exact because k/d ≤ n.
The constant c is stated as: some real c with 0.5732 ≤ c < 0.5733.
Not stated here: any further digits of c.
-/

namespace OMA.S_oeis_a356459

/-- A356459: a(n) = n! * Sum_{k=1..n} Sum_{d|k} d/(k/d)!, computed exactly in ℕ. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, d * (n.factorial / (k / d).factorial)

theorem main : ∃ c : ℝ, 0.5732 ≤ c ∧ c < 0.5733 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * (n.factorial : ℝ) * (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a356459
