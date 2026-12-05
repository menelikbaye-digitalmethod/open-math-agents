import Mathlib

/-!
# OEIS A276796: Partial sums of A276793 and A140100(n) - n

Source: https://oeis.org/A276796

`A276796` is the sequence of partial sums of `A276793` (the indicator of `0` in the 1-indexed
ternary tribonacci word `A080843`), with `a(0) = 0`, `a(1) = 1`, `a(2) = 1`, `a(3) = 2`, ...
N. J. A. Sloane conjectured, and Dekking, Shallit, and Sloane (2020) proved, that for the greedy
sequence `X = A140100` from the greedy pair `(X, Y)` of `A140100`/`A140101`,
`X(n) - n = a(n - 1)` for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a276796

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

/-- The indicator function `A276793` (`1` iff `n ≥ 1` and the `(n - 1)`-st letter of `A080843`
is `0`). -/
def a276793 (n : ℕ) : ℕ :=
  if 1 ≤ n ∧ trib (n - 1) = 0 then 1 else 0

/-- Partial sums of `A276793` (`OEIS A276796`, `a 0 = 0`, `a 1 = 1`, `a 2 = 1`, ...). -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), a276793 k

/-- Sloane's conjecture / Dekking-Shallit-Sloane (2020) theorem: for any greedy pair `(X, Y)`
and every `n ≥ 1`, `X n - n = a (n - 1)`. -/
theorem main : ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ, 1 ≤ n →
    X n - n = a (n - 1) := by
  sorry

end OMA.S_oeis_a276796
