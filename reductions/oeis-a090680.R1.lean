import OMAStatements.S_oeis_a090680
import Mathlib

/-! # Reduction oeis-a090680.R1 - primes in the divisor interval, table vs tail

The conjecture ("no `a(n)` is zero"): for every `n ≥ 2` there is a prime `p`
strictly between `n` and `n + A033677 n`, where `A033677 n` is the smallest
divisor of `n` at least `√n`. Split at `n = 100`:

* `H1` : `2 ≤ n ≤ 100`, discharged by a finite table of prime witnesses
  (for each `n` in this range a prime in the interval is computationally
  checkable; `A033677 n` is a finite infimum).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a090680_R1

/-- Table range: `2 ≤ n ≤ 100` are witnessed by a prime in the interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 100 → ∃ p : ℕ, p.Prime ∧ n < p ∧
    p < n + OMA.S_oeis_a090680.A033677 n

/-- Tail: every `n > 100` is witnessed by a prime in the interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧
    p < n + OMA.S_oeis_a090680.A033677 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090680.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a090680_R1
