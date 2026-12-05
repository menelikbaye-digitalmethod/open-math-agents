import Mathlib

/-!
# OEIS A362527: a(1) = 2 and a(n+1) is the largest prime <= a(n) + n

Source: https://oeis.org/A362527
Credit: Sudharsan Rajendiran

A362527 (offset 1): `a(1) = 2` and `a(n+1)` is the largest prime `≤ a(n) + n`. The entry (sequence
by Ya-Ping Lu, Apr 2023) conjectures that `a(n+1) > a(n)`, i.e. the sequence is strictly increasing.
(Charles R Greathouse IV noted it holds for about 6*10^9 terms, and Mauro Torelli later remarked that
it follows from the bound `prime(n+1) ≤ prime(n) + n`.)

Conventions: the largest prime `≤ m` is `sSup {p | p.Prime ∧ p ≤ m}` (a finite nonempty set for
`m ≥ 2`). `a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a362527

/-- A362527(n) for `n ≥ 1`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => sSup {p : ℕ | p.Prime ∧ p ≤ a (n + 1) + (n + 1)}

theorem main : ∀ n : ℕ, 1 ≤ n → a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a362527
