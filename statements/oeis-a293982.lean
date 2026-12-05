import Mathlib

/-!
# A293982: Length (= size) of the orbit of n under iterations of A293975: x -> x/2 if even,
x + nextprime(x) if odd; or -1 if the orbit is infinite.

Source: https://oeis.org/A293982
Credit: @Squee451

Data (offset 0): 1, 5, 5, 5, 5, 8, 6, 13, 5, 11, 9, 9, 7, 10, 14, 8, 6, 14, 12, 14, 10, 12, 10, ...

Conjecture (in the entry's comments; the entry is by M. F. Hasler, Nov 05 2017): It is
conjectured that for f = A293975, the trajectory (f^k(x); k >= 0) ends in the cycle
1 -> 3 -> 8 -> 4 -> 2 -> 1 for any starting value x.

Conventions.
* `nextPrime x` is the least prime strictly greater than `x` (so `nextPrime 1 = 2`,
  `nextPrime 3 = 5`), and `f x = x / 2` for even `x`, `f x = x + nextPrime x` for odd `x`.
* The starting values are the positive integers: 0 is a fixed point of `f` (its orbit has size 1,
  as in the data), so it is excluded.
* "Ends in the cycle" is stated as: from some time `T` on, the trajectory runs through
  1, 3, 8, 4, 2, 1, 3, 8, 4, 2, ... in this order.
-/

namespace OMA.S_oeis_a293982

/-- The least prime strictly greater than `x`. -/
def nextPrime (x : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (x + 1))

/-- The map A293975. -/
def f (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else x + nextPrime x

/-- The trajectory of `x` under `f`. -/
def orbit (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t + 1 => f (orbit x t)

/-- The cycle 1 -> 3 -> 8 -> 4 -> 2 -> 1, indexed by time modulo 5. -/
def cycle (j : ℕ) : ℕ :=
  match j % 5 with
  | 0 => 1
  | 1 => 3
  | 2 => 8
  | 3 => 4
  | _ => 2

theorem main : ∀ x : ℕ, 1 ≤ x → ∃ T : ℕ, ∀ j : ℕ, orbit x (T + j) = cycle j := by
  sorry

end OMA.S_oeis_a293982
