import Mathlib

/-!
# OEIS A156344: Number of steps to reach a square starting from n and iterating the map x -> x*ceiling(sqrt(x))/floor(sqrt(x)) or zero if no square is reached

Source: https://oeis.org/A156344
Credit: Sudharsan Rajendiran

A156344(n) (offset 1) counts the terms of the trajectory `n, f(n), f(f(n)), ...` up to and
including the first perfect square, where `f(x) = x * ceiling(sqrt(x)) / floor(sqrt(x))`, and is
`0` if no square is ever reached. As in the entry's Mathematica and PARI programs, the iterates
are rational numbers (e.g. `f(5) = 15/2`) and a square means a value whose square root is an
integer. Benoit Cloitre (Feb 2009) conjectured that the sequence is never zero, i.e. that every
trajectory starting from a positive integer reaches a perfect square; this is stated here.

Conventions: `f` acts on `ℚ` using `Real.sqrt`, `Int.floor` and `Int.ceil`; a value `x` is a
square when `x = m^2` for some natural number `m` (for `x ≥ 0` this is equivalent to `sqrt x`
being an integer).
-/

namespace OMA.S_oeis_a156344

/-- The map `x ↦ x * ceiling(sqrt x) / floor(sqrt x)` on rationals. -/
noncomputable def f (x : ℚ) : ℚ :=
  x * (⌈Real.sqrt (x : ℝ)⌉ : ℚ) / (⌊Real.sqrt (x : ℝ)⌋ : ℚ)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ, ∃ m : ℕ, f^[i] (n : ℚ) = (m : ℚ) ^ 2 := by
  sorry

end OMA.S_oeis_a156344
