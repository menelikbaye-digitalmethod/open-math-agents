import OMAStatements.S_oeis_a113889
import Mathlib

/-! # Reduction oeis-a113889.R1 - primes "digits 7 then prime(n)", table vs tail

The conjecture: for every `n > 4` there is some `k ≥ 1` such that the number
formed by `k` digits `7` followed by the decimal digits of `prime n` is prime
(the OEIS comment reports verification for `n < 100`). Split at `n = 100`:

* `H1` : `4 < n ≤ 100`, discharged by a finite table of witnesses `k`
  (each `n` in this range has a computationally checkable `k`; primality of a
  table entry is certifiable).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a113889_R1

/-- Table range: indices `4 < n ≤ 100` are witnessed by some `k ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 100 → OMA.S_oeis_a113889.HasPrime n

/-- Tail: every index `n > 100` is witnessed by some `k ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → OMA.S_oeis_a113889.HasPrime n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113889.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a113889_R1
