import OMAStatements.S_oeis_a087596
import Mathlib

/-! # Reduction oeis-a087596.R1 - n-digit primes with prime digit-difference

The conjecture: for every `n ≥ 2` there is an `n`-digit prime `p` such that
`dd p` - the numeral formed by the absolute differences of successive digits -
is prime (the sequence is infinite). Split at `n = 100`:

* `H1` : `2 ≤ n ≤ 100`, discharged by a finite table of prime witnesses
  (each `n` in this range has a computationally checkable prime witness;
  primality of a table entry and of its `dd`-value is certifiable).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a087596_R1

/-- Table range: digit counts `2 ≤ n ≤ 100` are witnessed by a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 100 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    (OMA.S_oeis_a087596.dd p).Prime

/-- Tail: every digit count `n > 100` is witnessed by a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    (OMA.S_oeis_a087596.dd p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087596.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a087596_R1
