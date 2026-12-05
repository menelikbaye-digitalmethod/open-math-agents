import OMAStatements.S_oeis_a089763
import Mathlib

/-! # Reduction oeis-a089763.R1 - digit positions prime iff index prime

The conjecture ("no term is zero"): for every `n ≥ 2` there is an `n`-digit
prime with leading digit `1` whose `k`-th digit from the left (`2 ≤ k ≤ n`) is
a prime digit exactly when `k` is prime. Split at `n = 100`:

* `H1` : `2 ≤ n ≤ 100`, discharged by a finite table of prime witnesses
  (each `n` in this range has a computationally checkable prime witness;
  primality of a table entry is certifiable and the digit-position condition
  is a finite check per entry).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a089763_R1

/-- Table range: digit counts `2 ≤ n ≤ 100` are witnessed by a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 100 → ∃ p : ℕ, OMA.S_oeis_a089763.Good n p

/-- Tail: every digit count `n > 100` is witnessed by a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, OMA.S_oeis_a089763.Good n p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089763.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a089763_R1
