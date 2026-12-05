import Mathlib

/-!
# OEIS A226676: primitive Collatz-like cycles under the 3x-k map

Source: https://oeis.org/A226676
Credit: @max-otc

Conjecture: for every n > 2 there is a positive integer k (necessarily odd) such that T_k has a primitive cycle of n positive integers, i.e. a(n) > 0.
Conventions: T_k(x) = x/2 for even x and (3x-k)/2 for odd x, computed over ℤ, with k odd.
A cycle is a point x of exact period n whose whole orbit is positive.
Primitive means the gcd of the orbit elements is 1. A cycle with common divisor g is g times a cycle of T_{k/g}, so this matches 'not a common multiple of another cycle'.
Not stated here: the exact values of a(n) (smallest k).
-/

namespace OMA.S_oeis_a226676

/-- The Collatz-like map T_k on integers. -/
def T (k : ℤ) (x : ℤ) : ℤ := if 2 ∣ x then x / 2 else (3 * x - k) / 2

/-- There is a primitive cycle of n positive integers under T_k. -/
def HasPrimCycle (n : ℕ) (k : ℤ) : Prop :=
  ∃ x : ℤ, 0 < x ∧ (T k)^[n] x = x ∧ (∀ m, 0 < m → m < n → (T k)^[m] x ≠ x) ∧
    (∀ i, 0 < (T k)^[i] x) ∧
    (Finset.range n).gcd (fun i => (T k)^[i] x) = 1

theorem main : ∀ n : ℕ, 2 < n → ∃ k : ℤ, 0 < k ∧ Odd k ∧ HasPrimCycle n k := by
  sorry

end OMA.S_oeis_a226676
