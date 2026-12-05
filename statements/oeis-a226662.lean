import Mathlib

/-!
# A226662: Smallest positive integer k (or 0 if no such k) with conjecturally exactly n primitive cycles of positive integers under iteration by the Collatz-like 3x+k function.

Source: https://oeis.org/A226662
Credit: @MBMMurad

Conjecture (Belaga and Mignotte, 2000, quoted in A226662): "the number of primitive cycles attains
all positive integer values", i.e. for every n ≥ 1 there is an odd k such that the 3x+k function has
exactly n primitive cycles of positive integers.

Formalization notes:
* As in the entry, `T k x = x / 2` for even `x` and `(3x + k) / 2` for odd `x`, with `k` odd
  (then `3x + k` is even for odd `x`). On positive integers `T k` stays positive.
* A cycle of positive integers is the orbit of a periodic point `x > 0`; `cycleOf k x` is the
  finite set of its elements, so two points of the same cycle give the same set.
* The entry calls a cycle primitive "if its elements are not a common multiple of the elements of
  another cycle". This is `gcd = 1`: if all elements share a factor `g > 1`, then `g ∣ k` (look at
  an odd element `x` and the next element `(3x + k) / 2`), `g` is odd, and dividing by `g` gives a
  cycle of `T (k / g)`; conversely `g` times a cycle has all elements divisible by `g`.
* "Exactly n primitive cycles" with `n ≥ 1` is `(primitiveCycles k).ncard = n`; `ncard` of an
  infinite set is `0`, so this also says there are only finitely many.
* Reading check (enumerating cycles from every start below 2 * 10^4 or 10^5): for the data values
  k = 1, 11, 23, 29, 5, 247, 47, 229, 13, 361 of A226662 one finds exactly 1, 2, ..., 10
  primitive cycles; for k = 1 it is the cycle {1, 2}.
-/

namespace OMA.S_oeis_a226662

/-- The 3x+k function: `x / 2` for even `x`, `(3x + k) / 2` for odd `x`. -/
def T (k x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + k) / 2

/-- The set of elements of the cycle through a periodic point `x` of `T k`. -/
noncomputable def cycleOf (k x : ℕ) : Finset ℕ :=
  (Finset.range (Function.minimalPeriod (T k) x)).image fun i => (T k)^[i] x

/-- The primitive cycles of positive integers of `T k`: orbits of periodic points `x > 0` whose
elements have no common factor `> 1`. -/
def primitiveCycles (k : ℕ) : Set (Finset ℕ) :=
  {C | ∃ x : ℕ, 0 < x ∧ x ∈ Function.periodicPts (T k) ∧ C = cycleOf k x ∧ C.gcd id = 1}

/-- Belaga–Mignotte: every positive number of primitive cycles occurs for some odd `k`. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, Odd k ∧ (primitiveCycles k).ncard = n := by
  sorry

end OMA.S_oeis_a226662
