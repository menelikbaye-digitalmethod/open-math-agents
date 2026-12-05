import Mathlib

/-!
# A289118: long runs of consecutive primes alternating between 4k+1 and 4k+3

Source: https://oeis.org/A289118
Credit: @jarrettbranch

A289118 is the least prime beginning a string, of length at least `n`, of consecutive primes which
alternate between types `4k+1` and `4k+3` (or `4k+3` and `4k+1`): `3, 3, 3, 23, 47, 131, ...`. The
entry records: *Conjecture: the sequence is infinite.*

Conventions:
* `Nat.nth Nat.Prime i` is the `(i+1)`-th prime. A string of length `n` starting at index `i` is
  `prime(i+1), ..., prime(i+n)`. It alternates when every term is odd (`≡ 1` or `3 (mod 4)`) and
  consecutive terms have different residues mod 4.
* The sequence is infinite exactly when such strings exist for every length `n`. `main` states this.
-/

namespace OMA.S_oeis_a289118

/-- The `n` consecutive primes starting at index `i` alternate between `1` and `3` mod 4. -/
def Alternates (i n : ℕ) : Prop :=
  (∀ j < n, Nat.nth Nat.Prime (i + j) % 4 = 1 ∨ Nat.nth Nat.Prime (i + j) % 4 = 3) ∧
  ∀ j, j + 1 < n → Nat.nth Nat.Prime (i + j) % 4 ≠ Nat.nth Nat.Prime (i + j + 1) % 4

/-- OEIS A289118 conjecture: there are arbitrarily long strings of consecutive primes alternating
between the types `4k+1` and `4k+3`. -/
theorem main : ∀ n : ℕ, ∃ i : ℕ, Alternates i n := by
  sorry

end OMA.S_oeis_a289118
