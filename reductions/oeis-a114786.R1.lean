import OMAStatements.S_oeis_a114786
import Mathlib

/-! # Reduction oeis-a114786.R1 - primes "digits 4 then prime(n)", table vs tail

The conjecture: for every `n > 3` there is some `k ≥ 1` such that the number
formed by `k` digits `4` followed by the decimal digits of `prime n` is prime.
Split at `n = 100`:

* `H1` : `3 < n ≤ 100`, discharged by a finite table of witnesses `k`
  (each `n` in this range has a computationally checkable `k`; primality of a
  table entry is certifiable).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a114786_R1

/-- Table range: indices `3 < n ≤ 100` are witnessed by some `k ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 100 → OMA.S_oeis_a114786.HasPrime n

/-- Tail: every index `n > 100` is witnessed by some `k ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → OMA.S_oeis_a114786.HasPrime n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114786.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a114786_R1
