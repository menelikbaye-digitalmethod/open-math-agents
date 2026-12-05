import Mathlib

/-!
# OEIS A272916: products of two Fibonacci numbers or of two Lucas numbers

Source: https://oeis.org/A272916
Credit: Sudharsan Rajendiran

A272916 lists, in increasing order, the numbers that are a product of two Fibonacci (A000045)
numbers or a product of two Lucas (A000032) numbers: `1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
15, ...` (offset 1). Clark Kimberling conjectured (May 10 2016) that if `c` and `d` are consecutive
terms, then `d - c` is a term.

Conventions: as in the Mathematica program of the entry (and matching the data), the factors are
the positive Fibonacci numbers `F(i)`, `i ≥ 1`, and the Lucas numbers `L(i)` with `i ≥ 1`
(`L(1) = 1, L(2) = 3, L(3) = 4, ...`; the value `L(0) = 2` is not used, so e.g. `14 = 2 * 7` is not
a term). `L` is defined by `L 0 = 2`, `L 1 = 1`, `L (n+2) = L (n+1) + L n`. `b n = Nat.nth IsTerm n`
is the `(n+1)`-st term, so consecutive terms are `b n` and `b (n+1)`.
-/

namespace OMA.S_oeis_a272916

/-- The Lucas numbers A000032. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- `k` is a product of two positive Fibonacci numbers, or of two Lucas numbers `L(i) L(j)` with
`i, j ≥ 1`. -/
def IsTerm (k : ℕ) : Prop :=
  (∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ k = Nat.fib i * Nat.fib j) ∨
    (∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ k = lucas i * lucas j)

/-- `b n = A272916(n+1)`: the `(n+1)`-st term in increasing order. -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth IsTerm n

/-- Kimberling's conjecture: the difference of consecutive terms is a term. -/
theorem main : ∀ n : ℕ, IsTerm (b (n + 1) - b n) := by
  sorry

end OMA.S_oeis_a272916
