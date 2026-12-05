import Mathlib

/-!
# OEIS A167161: The Catapult Sequence

Source: https://oeis.org/A167161
Credit: Sudharsan Rajendiran

Begin with the nonnegative integers in their normal positions. Starting with `n = 0`, the number in
position `n`, which will be `a(n)`, catapults the neighbor to its right `a(n)` spaces further to the
right. Increment `n` and repeat. The OEIS entry states the conjecture that this sequence is a
permutation of the nonnegative integers. We state it as bijectivity of `a : ℕ → ℕ`.

Conventions: an arrangement is a function `f : ℕ → ℕ` (the number in position `i` is `f i`),
starting from the identity. Step `n` (following the SageMath program in the entry: pop position
`n+1`, then insert it at position `n + a(n) + 1`) keeps positions `≤ n`, shifts positions
`n+2, ..., n+1+a(n)` one place to the left, puts the catapulted number `f (n+1)` at position
`n+1+a(n)`, and keeps all later positions. Positions `≤ n` never change after step `n`, so
`a(n)` is the number in position `n` just before step `n` (offset 0).
-/

namespace OMA.S_oeis_a167161

/-- Step `n` of the catapult process applied to the arrangement `f`. -/
def step (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun i =>
  if i ≤ n then f i
  else if i < n + 1 + f n then f (i + 1)
  else if i = n + 1 + f n then f (n + 1)
  else f i

/-- The arrangement before step `n`: `arr 0` is the identity, `arr (n+1) = step n (arr n)`. -/
def arr : ℕ → ℕ → ℕ
  | 0 => id
  | n + 1 => step n (arr n)

/-- A167161(n): the number in position `n` just before step `n`. -/
def a (n : ℕ) : ℕ := arr n n

/-- The catapult sequence is a permutation of the nonnegative integers. -/
theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a167161
