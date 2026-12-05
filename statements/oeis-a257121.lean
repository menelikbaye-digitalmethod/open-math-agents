import Mathlib

/-!
# A257121: Numbers m with 9*m + 3*r - 1 and 9*m + 3*r + 1 twin prime for some r = 0,1,2.

Source: https://oeis.org/A257121
Credit: @trnorga

The conjecture formalized here is the (only) Comment of A257121:

  By the conjecture in A257317, any positive integer should be the sum of two
  distinct terms of the current sequence one of which is even,

where a term is a natural `m` such that `9*m + 3*r - 1` and `9*m + 3*r + 1` are both
prime for some `r` in `{0,1,2}`. This is exactly the entry's Mathematica predicate
`PQ[m] := TQ[3m] || TQ[3m+1] || TQ[3m+2]`, `TQ[n] := PrimeQ[3n-1] && PrimeQ[3n+1]`,
with `3*(3m+r) = 9m + 3r`.

Conventions:
- Terms are indexed from `0` (the entry has offset 1 and a(1) = 0), and `0` is a term
  because `r = 2` gives the twin prime pair 5, 7.
- `9 * m + 3 * r - 1` is evaluated in `Nat`, so at `m = 0, r = 0` it truncates to `0`,
  which is not prime; only that one case is affected and it is not a twin prime pair
  over the integers either, so no spurious term is created.
- `Even` is used for the parity condition; the two summands are required to be
  distinct, as the Comment states.

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a257121

/-- `IsTerm m` holds when `9 * m + 3 * r - 1` and `9 * m + 3 * r + 1` are both prime
for some `r` in `{0, 1, 2}`. These `m` are the terms of A257121. -/
def IsTerm (m : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ 2 ∧ Nat.Prime (9 * m + 3 * r - 1) ∧ Nat.Prime (9 * m + 3 * r + 1)

/-- Any positive integer is the sum of two distinct terms of A257121, one of which is
even (the conjecture of A257317, as quoted in A257121). -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ x y : ℕ, IsTerm x ∧ IsTerm y ∧ x ≠ y ∧ (Even x ∨ Even y) ∧ x + y = n := by
  sorry

end OMA.S_oeis_a257121
