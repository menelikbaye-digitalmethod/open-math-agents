import Mathlib

/-!
# A161961 conjecture: pi(n^2)/(n*pi(n)) ~ 1/2

Source: https://oeis.org/A161961
Credit: @max-otc

Claim: S(n) = pi(n^2)/(n*pi(n)) ~ 1/2 as n tends to infinity, where pi is the prime counting function.
Conventions: S(n) is computed in ℝ for n ≥ 2 (the OEIS offset), and the claim is stated as convergence to 1/2 along atTop. This is equivalent to S(n) ~ 1/2 because 1/2 is a nonzero constant.
Not stated here: the denominators in lowest terms (the sequence A161961 itself).
-/

namespace OMA.S_oeis_a161961

/-- S(n) = pi(n^2) / (n * pi(n)) as a real number, with pi = Nat.primeCounting. -/
noncomputable def S (n : ℕ) : ℝ :=
  (Nat.primeCounting (n ^ 2) : ℝ) / ((n : ℝ) * (Nat.primeCounting n : ℝ))

theorem main : Filter.Tendsto S Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a161961
