import Mathlib

/-!
# OEIS A276290: Products of odd primes p, q with p or q in the Collatz trajectory of p*q+1

Source: https://oeis.org/A276290
Credit: Sudharsan Rajendiran

A276290 lists the products `p*q` of odd primes `p`, `q` such that `p` or `q` lies in the trajectory
of `p*q + 1` under the Collatz map `T` of A014682 (`T(x) = x/2` for even `x`, `(3x+1)/2` for odd `x`).
Marina Ibrishimova conjectured (Aug 29 2016) that if `p = 3`, then neither `p` nor `q` is in the
trajectory of `p*q + 1`, i.e. no multiple of 3 occurs in this sequence.

Conventions: the trajectory of `x` is the set of iterates `T^[k] x` for `k ≥ 0`. We state: for every
odd prime `q` and every `k`, `T^[k] (3q + 1)` is neither `3` nor `q` (checked numerically for all
odd primes `q < 20000`).
-/

namespace OMA.S_oeis_a276290

/-- The Collatz map of A014682: `x/2` if `x` is even, `(3x+1)/2` if `x` is odd. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem main :
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ k : ℕ, T^[k] (3 * q + 1) ≠ 3 ∧ T^[k] (3 * q + 1) ≠ q := by
  sorry

end OMA.S_oeis_a276290
