import Mathlib

/-!
# A254068: every number 4n - 3 reaches 1 under the odd-to-odd 3x+1 map

Source: https://oeis.org/A254068
Credit: @Jakeybakeypants

Comments section of the entry:
  Definitions: Let v(y) denote the 2-adic valuation of y. Let N_1 denote the set
  of odd natural numbers. Let F : N_1 -> N_1 be the map defined by
  F(x) = (3*x + 1)/2^v(3*x + 1) (cf. A075677). Let F^(k)(x) denote k-fold
  iteration of F [...] with initial condition F^(0)(x) = x.

  Conjecture: For each natural number n, there exists a k >= 0, such that
  F^k(4*n - 3) = 1.

(The entry notes that this conjecture is equivalent to the 3x+1 conjecture.)
The triangle A254068 has offset 1 and its row n starts with 4n - 3, so the
natural numbers n range over n ≥ 1; then 4n - 3 is an odd natural number.

Formalization.
* `F x = (3x + 1) / 2 ^ v₂(3x + 1)`, with `padicValNat 2` the 2-adic valuation.
* `main`: for every `n ≥ 1` there is `k` with `F^[k] (4n - 3) = 1`.
-/

namespace OMA.S_oeis_a254068

/-- The map `F(x) = (3x + 1) / 2 ^ v(3x + 1)`, where `v` is the 2-adic valuation. -/
def F (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- Conjecture of A254068: for each natural number `n ≥ 1` some iterate of `F`
started at `4n - 3` equals 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, F^[k] (4 * n - 3) = 1 := by
  sorry

end OMA.S_oeis_a254068
