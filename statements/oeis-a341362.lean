import Mathlib

/-!
# A341362: first starts of `n` consecutive integers with equal Collatz
`h`-value and `d`-value

Source: https://oeis.org/A341362
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` begins the first sequence of `n` consecutive
positive integers with the same `h`-value (flight height, A025586) and
the same `d`-value (flight duration, A006577) in the Collatz `3x+1`
problem.

Conjecture (verbatim in the comments of A341362): it is conjectured
that starting from any number, and repeatedly applying the Collatz
function on its previous result, we will always reach `1` (the
Collatz conjecture, needed for the `h`- and `d`-values to be defined).

## Encoding

* `collatz` is `x ↦ x/2` even, `x ↦ 3x+1` odd.
-/

namespace OMA.S_oeis_a341362

/-- The Collatz map: `x ↦ x/2` for even `x`, `x ↦ 3x+1` for odd `x`. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The conjecture of A341362 (the Collatz conjecture): iterating the
Collatz map from any positive integer eventually reaches `1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, Nat.iterate collatz t n = 1 := by
  sorry

end OMA.S_oeis_a341362
