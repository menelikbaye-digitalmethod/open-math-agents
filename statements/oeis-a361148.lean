import Mathlib

/-!
# A361148: c(k) * log(k) converges

Source: https://oeis.org/A361148
Credit: @max-otc

Here c(k) is the constant with sum_{m<=n} phi(m)^k ~ c(k) * n^(k+1) / (k+1).
It is given by the Euler product c(k) = prod_p (1 - 1/p + (1 - 1/p)^k / p). For k = 4 this
equals the product in the OEIS formula. The claim is that c(k) * log k tends to some real
limit as k tends to infinity.
Not stated here: the vague numerical value 'around 0.534' of the limit.
-/

namespace OMA.S_oeis_a361148

/-- The constant c(k) as an Euler product over primes. -/
noncomputable def c (k : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p : ℝ) + (1 - 1 / (p : ℝ)) ^ k / (p : ℝ))

theorem main : ∃ L : ℝ, Filter.Tendsto (fun k : ℕ => c k * Real.log (k : ℝ)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a361148
