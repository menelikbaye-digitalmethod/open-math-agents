import Mathlib

/-!
# OEIS A335654: divisor sets whose Pythagorean quadruples use exactly the first k divisors

Source: https://oeis.org/A335654
Credit: Sudharsan Rajendiran

A Pythagorean quadruple is `(x, y, z, w)` of positive integers with `x^2 + y^2 + z^2 = w^2`; as in the
entry (note by Chai Wah Wu) the elements are assumed distinct. A335654 lists the numbers `m` whose set
of divisors contains a Pythagorean quadruple (A330893) and such that the set of all elements of all
Pythagorean quadruples contained in the divisors of `m` is exactly the set of the first `k` divisors of
`m`, for some `k < tau(m)`. It begins `504, 1008, 1512, 1872, ...`.
The entry conjectures: (1) every term is divisible by `72`; (2) for such `m` and `k`,
`k = tau(m) - 4` or `k = tau(m) - 5`. We state both as a conjunction.

Conventions: distinctness is imposed as `x < y < z` (then `w > z` automatically). `quadElems m` is
the set of all elements of such quadruples with `x, y, z, w` divisors of `m`. The first `k` divisors
are `((m.divisors.sort (· ≤ ·)).take k).toFinset`.
-/

namespace OMA.S_oeis_a335654

/-- The set of all elements of Pythagorean quadruples `x^2 + y^2 + z^2 = w^2` with
`x < y < z` whose entries are all divisors of `m`. -/
def quadElems (m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun e => ∃ x ∈ m.divisors, ∃ y ∈ m.divisors, ∃ z ∈ m.divisors,
    ∃ w ∈ m.divisors, x < y ∧ y < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2 ∧
      (e = x ∨ e = y ∨ e = z ∨ e = w))

/-- The set of the `k` smallest divisors of `m`. -/
def firstDivisors (m k : ℕ) : Finset ℕ :=
  ((m.divisors.sort (· ≤ ·)).take k).toFinset

/-- `k < tau(m)` and the elements of all Pythagorean quadruples among the divisors of `m` form
exactly the first `k` divisors, with at least one such quadruple. -/
def Good (m k : ℕ) : Prop :=
  (quadElems m).Nonempty ∧ k < m.divisors.card ∧ quadElems m = firstDivisors m k

/-- Membership in A335654. -/
def InSeq (m : ℕ) : Prop := 0 < m ∧ ∃ k, Good m k

theorem main :
    (∀ m : ℕ, InSeq m → 72 ∣ m) ∧
      ∀ m k : ℕ, 0 < m → Good m k →
        k = m.divisors.card - 4 ∨ k = m.divisors.card - 5 := by
  sorry

end OMA.S_oeis_a335654
