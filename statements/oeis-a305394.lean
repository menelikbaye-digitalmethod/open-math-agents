import Mathlib

/-!
# OEIS A305394: First differences of A140103 (greedy queens sum) and the ternary tribonacci word

Source: https://oeis.org/A305394

Let `(X, Y)` be the greedy complementary pair of sequences `(A140100, A140101)` defined by
`Y(0) = 0`, `X(1) = 1`, `Y(1) = 2`, and for `n ≥ 2`:
* `X(n)` is the least positive integer not in `{Y(0)} ∪ {X(k), Y(k) | 1 ≤ k < n}`;
* `Y(n)` is the least integer `> X(n)` not in that same used set such that `Y(n) - X(n)` is not in
  `{Y(k) - X(k), Y(k) + X(k) | 1 ≤ k < n}`.

The term-by-term sum `S(n) = X(n) + Y(n)` is OEIS A140103 (`3, 8, 12, 17, 20, 25, ...` for `n ≥ 1`),
and OEIS A305394 (`offset = 1`) is its first difference `S(n + 1) - S(n)` for `n ≥ 1`, starting
`5, 4, 5, 3, 5, 4, 5, 5, 4, 5, 3, ...`.

Dekking, Shallit, and Sloane (2020) conjectured and proved that A305394 is the ternary tribonacci
word `A080843` mapped to `{5, 4, 3}` via `0 ↦ 5, 1 ↦ 4, 2 ↦ 3`, i.e., for every `n : ℕ`
(corresponding to 1-based OEIS index `n + 1`):
`(X(n + 2) + Y(n + 2)) - (X(n + 1) + Y(n + 1)) = 5 - trib(n)`.
-/

namespace OMA.S_oeis_a305394

/-- The values used before step `n`: `Y(0)` and `X(k), Y(k)` for `1 ≤ k < n`. -/
def Used (X Y : ℕ → ℕ) (n m : ℕ) : Prop :=
  m = Y 0 ∨ ∃ k, 1 ≤ k ∧ k < n ∧ (m = X k ∨ m = Y k)

/-- The forbidden differences before step `n`: `Y(k) - X(k)` and `Y(k) + X(k)` for `1 ≤ k < n`. -/
def Forbidden (X Y : ℕ → ℕ) (n d : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k < n ∧ (d = Y k - X k ∨ d = Y k + X k)

/-- `(X, Y)` follow the greedy rule of A140100/A140101. -/
def IsGreedyPair (X Y : ℕ → ℕ) : Prop :=
  Y 0 = 0 ∧ X 1 = 1 ∧ Y 1 = 2 ∧ ∀ n, 2 ≤ n →
    IsLeast {x : ℕ | 0 < x ∧ ¬ Used X Y n x} (X n) ∧
    IsLeast {y : ℕ | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} (Y n)

/-- The tribonacci morphism `0 ↦ [0, 1]`, `1 ↦ [0, 2]`, `2 ↦ [0]`. -/
def tribStep : Fin 3 → List (Fin 3)
  | 0 => [0, 1]
  | 1 => [0, 2]
  | 2 => [0]

/-- The `k`-th iterate of `tribStep` starting from `[0]`. -/
def tribWord : ℕ → List (Fin 3)
  | 0 => [0]
  | k + 1 => (tribWord k).flatMap tribStep

/-- The `n`-th letter (0-indexed) of the infinite ternary tribonacci word (A080843). -/
def trib (n : ℕ) : Fin 3 :=
  (tribWord n).getD n 0

/-- Dekking-Shallit-Sloane theorem for OEIS A305394: the first differences of `X(n) + Y(n)`
equal `5 - trib(n - 1)` for `n ≥ 1` (reindexed at `n : ℕ`). -/
theorem main : ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ,
    (X (n + 2) + Y (n + 2)) - (X (n + 1) + Y (n + 1)) = 5 - (trib n : ℕ) := by
  sorry

end OMA.S_oeis_a305394
