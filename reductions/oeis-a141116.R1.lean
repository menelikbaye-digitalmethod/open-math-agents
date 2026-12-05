import OMAStatements.S_oeis_a141116
import Mathlib

/-! # Reduction oeis-a141116.R1 - n-digit primes, no equal adjacent digits

The conjecture: for every `n ≥ 1` there is an `n`-digit prime with no two
identical adjacent decimal digits (`a(n) ≠ 0`). Split at `n = 100`:

* `H1` : `1 ≤ n ≤ 100`, discharged by a finite table of prime witnesses
  (each `n` in this range has a computationally checkable prime witness;
  primality and the chain condition on a table entry are certifiable).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a141116_R1

/-- Table range: digit counts `1 ≤ n ≤ 100` are witnessed by a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    List.IsChain (· ≠ ·) (Nat.digits 10 p)

/-- Tail: every digit count `n > 100` is witnessed by a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    List.IsChain (· ≠ ·) (Nat.digits 10 p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141116.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a141116_R1
