import Mathlib

/-!
# OEIS A333309: Numbers that are not the sum of two distinct terms of A003622 (Fibonacci gaps)

Source: https://oeis.org/A333309
Credit: Sudharsan Rajendiran

A333309 lists the numbers that are not the sum of two distinct terms of A003622. Here A003622 (the first column of the Wythoff array, A035513) is
`w(n) = floor(n*phi^2) - 1` for `n ≥ 1` (`1, 4, 6, 9, 12, ...`), with `phi` the golden ratio. A333308
lists the numbers that are the sum of two distinct terms of A003622 and A333309 its complement in
the positive integers. The entry (Clark Kimberling) conjectures that the difference sequences of
this sequence and of its complement consist exclusively of Fibonacci numbers (A000045). We state
this for both sets: whenever `x < y` are consecutive elements of the set (no element strictly
between them), `y - x` is a Fibonacci number.

Conventions: `w n = ⌊n * phi^2⌋₊ - 1` with `phi = (1 + sqrt 5) / 2`; two distinct terms means `w i + w j` with
`1 ≤ i < j` (`w` is strictly increasing); `S` is the set of such sums and `T` the set of positive
integers not in `S`.
-/

namespace OMA.S_oeis_a333309

/-- A003622(n) = floor(n*phi^2) - 1. -/
noncomputable def w (n : ℕ) : ℕ := ⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2) ^ 2⌋₊ - 1

/-- A333308: the sums of two distinct terms of A003622. -/
def S : Set ℕ := {s | ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ s = w i + w j}

/-- A333309: the positive integers that are not such sums. -/
def T : Set ℕ := {n | 0 < n ∧ n ∉ S}

/-- The differences of consecutive elements of `A` are Fibonacci numbers. -/
def FibGaps (A : Set ℕ) : Prop :=
  ∀ x y : ℕ, x ∈ A → y ∈ A → x < y → (∀ z : ℕ, x < z → z < y → z ∉ A) → ∃ k : ℕ, y - x = Nat.fib k

theorem main : FibGaps S ∧ FibGaps T := by
  sorry

end OMA.S_oeis_a333309
