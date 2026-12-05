import Mathlib

/-!
# A228446: Least prime in an odd prime-plus-pronic decomposition.

Source: https://oeis.org/A228446
Name: `a(n)` is the smallest prime `p` such that
`2*n + 1 = p + x*(x + 1)` for some positive integer `x`, or `-1`
if no such prime exists (the sequence uses offset `n = 2`, so the
odd numbers considered are `5, 7, 9, ...`).

Conjecture (Zhi-Wei Sun): every odd integer greater than `3` is the
sum of a prime and a pronic number `x*(x + 1)` with `x > 0`; in
other words `a(n)` never takes the value `-1`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces all 999
terms of the b-file exactly; none of them is `-1`.  The value `0`
is used instead of `-1` for the impossible case, so that `a(n) = 0`
expresses the failure of the representation.  The body stays
`sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a228446

/-- `goodPrime n p` is the decomposition `2*n + 1 = p + x*(x + 1)`
with `x > 0`. -/
def goodPrime (n p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ x : ℕ, 0 < x ∧ 2 * n + 1 = p + x * (x + 1)

/-- `a228446 n` is the least prime witness, or `0` if none exists. -/
noncomputable def a228446 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ p, goodPrime n p then Nat.find h else 0

/-- Conjecture: every odd integer `2*n + 1 >= 5` is a prime plus a
positive pronic number, so the least witness always exists. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a228446 n ≠ 0 := by
  sorry

end OMA.S_oeis_a228446
