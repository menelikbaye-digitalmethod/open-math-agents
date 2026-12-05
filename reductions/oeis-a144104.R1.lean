import OMAStatements.S_oeis_a144104

/-!
# OEIS A144104: an integer core for the root comparison

The first part says `p(n+1)^(1/(n+1)) < p(n)^(1/n)` for the primes `p(n)`. `H2` states it without
real roots, `p(n+1)^n < p(n)^(n+1)`, keeping the second part (the logarithm ratio bound) as is.
`H1` is the bridge: raising both real roots to the power `n(n+1)` gives exactly the two sides of
the integer inequality, and `t ↦ t^(n(n+1))` is strictly increasing on `[0, ∞)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a144104_R1

open OMA.S_oeis_a144104

/-- Integer core of the first part, with the second part unchanged. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    prime (n + 1) ^ n < prime n ^ (n + 1) ∧
    ((Real.log (prime (n + 1) : ℝ) / Real.log (prime n : ℝ)) ^ n < Real.exp 1)

/-- Bridge: the integer comparison gives the comparison of real roots. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    prime (n + 1) ^ n < prime n ^ (n + 1) ∧
    ((Real.log (prime (n + 1) : ℝ) / Real.log (prime n : ℝ)) ^ n < Real.exp 1)) →
  ∀ n : ℕ, 1 ≤ n →
    ((prime (n + 1) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) < (prime n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ∧
    ((Real.log (prime (n + 1) : ℝ) / Real.log (prime n : ℝ)) ^ n < Real.exp 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144104.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a144104_R1
