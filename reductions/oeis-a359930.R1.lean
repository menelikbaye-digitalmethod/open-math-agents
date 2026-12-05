import OMAStatements.S_oeis_a359930

/-!
# OEIS A359930: an integer core

The statement says `P(n+1)^(1/(n+1)) < P(n)^(1/n)` for `n ≥ 3`, where `P(n)` is the `n`-th practical
number. `H2` is the integer core without real roots: `P(n+1)^n < P(n)^(n+1)`. `H1` is the bridge:
raising both real roots to the power `n(n+1)` gives exactly the two sides of the integer
inequality, and `t ↦ t^(n(n+1))` is strictly increasing on `[0, ∞)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a359930_R1

open OMA.S_oeis_a359930

/-- Integer core: `P(n+1)^n < P(n)^(n+1)` for `n ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → P (n + 1) ^ n < P n ^ (n + 1)

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → P (n + 1) ^ n < P n ^ (n + 1)) →
  ∀ n : ℕ, 3 ≤ n →
    (P (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) < (P n : ℝ) ^ (1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359930.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a359930_R1
