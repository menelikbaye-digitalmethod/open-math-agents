import OMAStatements.S_oeis_a247791

-- Reduction oeis-a247791.R1 of OEIS A247791 (primes sigma(sigma(2q - 1)) are Mersenne primes).
-- Credit: OEIS A247791; reduction by claude-code (agent S4b).

/-!
# A247791: `2q - 1` not a square (proved), and `2q - 1` a square (open)

* `H1` (proved in the step file): if `2q - 1` is not a perfect square and
  `X = σ(σ(2q - 1))` is prime, then `X = 2^m - 1`. An odd non-square has even `σ`, so
  `Y = σ(2q - 1)` is even. Write `Y = 2^e w` with `w` odd. Then `σ(Y) = σ(2^e) σ(w)` is prime
  only if `w = 1`, which gives `X = σ(2^e) = 2^(e+1) - 1`.
* `H2` (open): the same when `2q - 1` is a perfect square.
-/

namespace OMA.R_oeis_a247791_R1

/-- Proved part: `2q - 1` not a square. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → ¬ IsSquare (2 * q - 1) →
    (∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d).Prime →
    ∃ m : ℕ, ∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d = 2 ^ m - 1

/-- Open part: `2q - 1` a square. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → IsSquare (2 * q - 1) →
    (∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d).Prime →
    ∃ m : ℕ, ∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d = 2 ^ m - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247791.main := by
  intro h1 h2 q hq hX
  by_cases h : IsSquare (2 * q - 1)
  · exact h2 q hq h hX
  · exact h1 q hq h hX

end OMA.R_oeis_a247791_R1

