import Mathlib

/-!
# Periods of the first row of bad Laver tables

Source: https://mathoverflow.net/questions/321773
Credit: @petepp2

The `n`-th bad Laver table is the operation `*` on `{1, …, n}` with `n * x = x`, `x * 1 = x + 1`
for `x < n`, and `x * (y + 1) = (x * y) * (x + 1)` for `x, y < n`; for `n = 2^N` these are the
classical Laver tables. The first row `1 * 1, 1 * 2, …` is periodic, with period `p_{n,1}` the
least `p` with `1 * p = n`. Under very large cardinal
hypotheses `sup_N p_{2^N,1} = ∞`. The question: for `m = 2^N`, is
`sup_n p_{m(2n+1),1} = ∞`?

We state the positive answer for every `N`. The table is computed row by row from the bottom:
`rows n k` is correct on the rows `x ≥ n - k`, and row `x` is obtained by iterating
`acc ↦ acc * (x + 1)` from `x * 1 = x + 1` using the rows above `x`.
-/

namespace OMA.S_mo_321773

/-- `rows n k x y = x * y` in the `n`-th bad Laver table for `x ≥ n - k`, `1 ≤ y` (junk `0`
elsewhere). -/
def rows (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => fun x y => if x = n then y else 0
  | k + 1 => fun x y =>
    if n - (k + 1) < x then rows n k x y
    else if x = n - (k + 1) ∧ 1 ≤ y then
      Nat.rec (motive := fun _ => ℕ) (x + 1) (fun _ acc => rows n k acc (x + 1)) (y - 1)
    else 0

/-- The operation `x * y` of the `n`-th bad Laver table. -/
def op (n x y : ℕ) : ℕ := rows n n x y

/-- The period `p_{n,1}` of the first row: the least `p ≥ 1` with `1 * p = n`. -/
noncomputable def period1 (n : ℕ) : ℕ := sInf {p : ℕ | 1 ≤ p ∧ op n 1 p = n}

/-- MathOverflow 321773: for every `N`, the periods `p_{2^N (2k+1), 1}` are unbounded. -/
theorem main : ∀ N B : ℕ, ∃ k : ℕ, B < period1 (2 ^ N * (2 * k + 1)) := by
  sorry

end OMA.S_mo_321773
