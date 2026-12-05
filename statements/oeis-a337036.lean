import Mathlib

/-!
# OEIS A337036: divisor sets whose cubic quadruples fill exactly the first k divisors

Source: https://oeis.org/A337036
Credit: Sudharsan Rajendiran

A337036 lists the numbers `m` such that the elements of all quadruples `(x, y, z, w)` satisfying
`x^3 + y^3 + z^3 = w^3` contained in the set of divisors of `m` are exactly the first `k` divisors
of `m` for some `k`; by the comment of the entry, these are the members of A328149 (so at least one
such quadruple exists) with `k < tau(m)`. The entry states two conjectures:
1. every term is divisible by `144`;
2. for every term, `k = tau(m) - 5` or `k = tau(m) - 6`.
We state both, as a conjunction.

Conventions: `x, y, z, w` range over the divisors of `m` (positive integers), not necessarily
distinct (the entry notes this does not affect the sequence). `U m` is the set of divisors that
occur in some such quadruple. Being exactly the first `k` divisors with `0 < k < tau(m)` means:
`U m` is nonempty, is not the whole set of divisors, and is closed downwards within the divisors;
then `k` is the size of `U m`.
-/

namespace OMA.S_oeis_a337036

/-- The divisors of `m` that occur in some quadruple `(x, y, z, w)` of divisors of `m` with
`x^3 + y^3 + z^3 = w^3`. -/
def U (m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => ∃ x ∈ m.divisors, ∃ y ∈ m.divisors, ∃ z ∈ m.divisors,
    ∃ w ∈ m.divisors, x ^ 3 + y ^ 3 + z ^ 3 = w ^ 3 ∧ (d = x ∨ d = y ∨ d = z ∨ d = w))

/-- `m` is a term of A337036: `U m` consists of exactly the first `k` divisors of `m`, for some
`0 < k < tau(m)`. -/
def IsTerm (m : ℕ) : Prop :=
  (U m).Nonempty ∧ U m ≠ m.divisors ∧ ∀ d ∈ U m, ∀ e ∈ m.divisors, e ≤ d → e ∈ U m

theorem main :
    (∀ m : ℕ, IsTerm m → 144 ∣ m) ∧
      (∀ m : ℕ, IsTerm m →
        (U m).card = m.divisors.card - 5 ∨ (U m).card = m.divisors.card - 6) := by
  sorry

end OMA.S_oeis_a337036
