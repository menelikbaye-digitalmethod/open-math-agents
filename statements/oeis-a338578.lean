import Mathlib

/-!
# Primes followed by two large prime gaps (OEIS A338578)

Source: https://oeis.org/A338578 (CC BY-SA 4.0).
Credit: @timehub-uk

`A338578` lists the primes `p` such that `(r - p) (r - q) > r`, where `q` and `r` are the next two
primes after `p`. The known terms are `2, 3, 5, 11, 17, 19, 29, 43, 47, 83, 109, 199, 283`, and a
fourteenth term, if it exists, exceeds `10^8`. The entry notes that once prime gaps grow slowly
enough, `(r - p) (r - q) ≤ r` for all large `p`, so the sequence would be finite; in particular
finiteness would follow from Cramér's conjecture. `main` states that the sequence is finite.

Formalization notes:
* Consecutive primes are indexed with `Nat.nth Nat.Prime`, starting from `Nat.nth Nat.Prime 0 = 2`:
  `p`, `q`, `r` are `Nat.nth Nat.Prime n`, `Nat.nth Nat.Prime (n + 1)` and
  `Nat.nth Nat.Prime (n + 2)`. Since `Nat.nth Nat.Prime` is injective, finiteness of the set of
  indices is finiteness of the set of primes in the sequence.
* `r` exceeds `p` and `q`, so the natural-number subtractions are exact.
* Checked numerically: among the primes below `2 * 10^7` the terms are exactly the thirteen above.
-/

namespace OMA.S_oeis_a338578

/-- The `n`-th prime `p` (counting `2` as the `0`-th) is a term: with `q`, `r` the next two
primes, `(r - p) (r - q) > r`. -/
def IsTermIndex (n : ℕ) : Prop :=
  Nat.nth Nat.Prime (n + 2) <
    (Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime n) *
      (Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime (n + 1))

/-- The finiteness of OEIS A338578, which would follow from Cramér's conjecture. -/
theorem main : {n : ℕ | IsTermIndex n}.Finite := by
  sorry

end OMA.S_oeis_a338578
