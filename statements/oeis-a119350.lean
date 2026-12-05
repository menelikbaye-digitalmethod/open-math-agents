import Mathlib

/-!
# OEIS A119350: first differences of A118374

Source: https://oeis.org/A119350
Credit: Sudharsan Rajendiran

A118374 (offset 1) is the lexicographically earliest positive integer sequence no two terms of
which sum to a term of `{k*2^k - 1 : k ≥ 1} = {1, 7, 23, 63, 159, ...}`: `A118374(1) = 1` and, for
`n > 1`, `A118374(n)` is the smallest integer greater than `A118374(n-1)` such that
`A118374(n) + A118374(i)` is not of the form `k*2^k - 1` for any `i < n`.
A119350(n) = A118374(n+1) - A118374(n) for `n ≥ 1`.

The OEIS formula section states the conjecture (verified for the first 1000 terms): define `g(1) = 1`,
`g(i) = 2 g(i-1) + 2^(i-2)` for `i > 1`, and `h(1) = 1`, `h(2) = 4`, `h(i) = h(i-1) + 2^(i-2)` for
`i > 2`. Then `a(n) = h(i)` if `n = g(i)`; `a(n) = 1` if `g(i) - 2^(i-2) ≤ n < g(i)`; and
`a(n) = a(n - g(i-1))` if `g(i-1) < n < g(i) - 2^(i-2)`. We state all three clauses, the last two
for `i ≥ 2` (where `2^(i-2)` and `g(i-1)` make sense).

Conventions: the greedy sequence is encoded by its membership indicator. `memo m` is the list of
membership flags for `0, ..., m-1`; a number `m ≥ 1` is a term iff no smaller term `j` has
`m + j` of the form `k*2^k - 1` (written `k*2^k = m + j + 1`, with `1 ≤ k ≤ m + j + 1`). Then
`A118374(n) = Nat.nth inS (n-1)`. Differences are taken in `ℤ`.
-/

namespace OMA.S_oeis_a119350

/-- `s` is of the form `k*2^k - 1` with `k ≥ 1`. -/
def isBad (s : ℕ) : Prop := ∃ k ∈ Finset.Icc 1 (s + 1), k * 2 ^ k = s + 1

instance (s : ℕ) : Decidable (isBad s) := by unfold isBad; infer_instance

/-- Membership flags of the greedy set for the numbers `0, ..., m-1`. -/
def memo : ℕ → List Bool
  | 0 => []
  | m + 1 =>
    memo m ++ [decide (1 ≤ m ∧ ∀ j < m, (memo m).getD j false = true → ¬ isBad (m + j))]

/-- `m` is a term of A118374. -/
def inS (m : ℕ) : Prop := (memo (m + 1)).getD m false = true

instance : DecidablePred inS := fun m => by unfold inS; infer_instance

/-- A118374(n) (offset 1): the `n`-th term of the greedy set. -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth inS (n - 1)

/-- A119350(n) (offset 1): first differences of A118374. -/
noncomputable def a (n : ℕ) : ℤ := (b (n + 1) : ℤ) - b n

/-- `g(1) = 1`, `g(i) = 2 g(i-1) + 2^(i-2)` for `i > 1` (`g 0` is an unused placeholder). -/
def g : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => 2 * g (i + 1) + 2 ^ i

/-- `h(1) = 1`, `h(2) = 4`, `h(i) = h(i-1) + 2^(i-2)` for `i > 2` (`h 0` is unused). -/
def h : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | i + 3 => h (i + 2) + 2 ^ (i + 1)

theorem main :
    (∀ i, 1 ≤ i → a (g i) = h i) ∧
    (∀ i, 2 ≤ i → ∀ n, g i ≤ n + 2 ^ (i - 2) → n < g i → a n = 1) ∧
    (∀ i, 2 ≤ i → ∀ n, g (i - 1) < n → n + 2 ^ (i - 2) < g i → a n = a (n - g (i - 1))) := by
  sorry

end OMA.S_oeis_a119350
