import Mathlib

/-!
# A289119: long runs of consecutive primes alternating between 6k+1 and 6k+5

Source: https://oeis.org/A289119
Credit: @jarrettbranch

A289119 is the least prime beginning a string, of length at least `n`, of consecutive primes which
alternate between types `6k+1` and `6k+5` (or `6k+5` and `6k+1`): `5, 5, 5, 5, 5, 5, 5, 89, ...`.
The entry records: *Conjecture: the sequence is infinite.*

Conventions:
* `Nat.nth Nat.Prime i` is the `(i+1)`-th prime. A string of length `n` starting at index `i` is
  `prime(i+1), ..., prime(i+n)`. It alternates when every term is `≡ 1` or `5 (mod 6)` and
  consecutive terms have different residues mod 6.
* The sequence is infinite exactly when such strings exist for every length `n`. `main` states this.
-/

namespace OMA.S_oeis_a289119

/-- The `n` consecutive primes starting at index `i` alternate between `1` and `5` mod 6. -/
def Alternates (i n : ℕ) : Prop :=
  (∀ j < n, Nat.nth Nat.Prime (i + j) % 6 = 1 ∨ Nat.nth Nat.Prime (i + j) % 6 = 5) ∧
  ∀ j, j + 1 < n → Nat.nth Nat.Prime (i + j) % 6 ≠ Nat.nth Nat.Prime (i + j + 1) % 6

/-- OEIS A289119 conjecture: there are arbitrarily long strings of consecutive primes alternating
between the types `6k+1` and `6k+5`. -/
theorem main : ∀ n : ℕ, ∃ i : ℕ, Alternates i n := by
  sorry

end OMA.S_oeis_a289119
