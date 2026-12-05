import Mathlib

/-!
# OEIS A259598: representations of n as a lower plus an upper Wythoff number

Source: https://oeis.org/A259598
Credit: Sudharsan Rajendiran

A259598(n) (offset 1) is the number of representations of `n` as `u(h) + v(k)`, where
`u(h) = floor(h phi)` (A000201, lower Wythoff numbers) and `v(k) = floor(k phi^2)` (A001950, upper
Wythoff numbers), `h ≥ 1`, `k ≥ 1`, `phi` the golden ratio (0, 0, 1, 0, 1, 2, 0, 3, ...). The entry
states three conjectures: the numbers that are not such a sum are 1, 2, 4, 7, 12, ... = A000071
(Fibonacci numbers minus 1); the numbers with exactly one representation are 3, 5, 9, 15, 25, 41,
... = A001595; the numbers with exactly two representations are 6, 10, 17, 28, 46, ... = A001610.
We state all three as set equalities over `n ≥ 1`.

Conventions: the listed values are `F(m) - 1` for `m ≥ 3`, `2 F(m) - 1` for `m ≥ 3` (A001595
after its two initial 1's), and `L(m) - 1 = F(m-1) + F(m+1) - 1` for `m ≥ 4` (A001610 after its
initial terms 0, 2, 3), with `F = Nat.fib`. In `r n` the indices range over `1..n`, which suffices
since `u(h) ≥ h` and `v(k) ≥ k`.
-/

namespace OMA.S_oeis_a259598

/-- The golden ratio. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- A259598(n): the number of pairs `(h, k)`, `h, k ≥ 1`, with `floor(h φ) + floor(k φ^2) = n`. -/
noncomputable def r (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    ⌊(p.1 : ℝ) * φ⌋ + ⌊(p.2 : ℝ) * φ ^ 2⌋ = n).card

theorem main :
    {n : ℕ | 1 ≤ n ∧ r n = 0} = {n : ℕ | ∃ m : ℕ, 3 ≤ m ∧ n = Nat.fib m - 1} ∧
    {n : ℕ | 1 ≤ n ∧ r n = 1} = {n : ℕ | ∃ m : ℕ, 3 ≤ m ∧ n = 2 * Nat.fib m - 1} ∧
    {n : ℕ | 1 ≤ n ∧ r n = 2} =
      {n : ℕ | ∃ m : ℕ, 4 ≤ m ∧ n = Nat.fib (m - 1) + Nat.fib (m + 1) - 1} := by
  sorry

end OMA.S_oeis_a259598
