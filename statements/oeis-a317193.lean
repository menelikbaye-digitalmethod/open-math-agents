import Mathlib

/-!
# OEIS A317193: first differences of A317192

Source: https://oeis.org/A317193
Credit: @CydeWeys

Let `(X, Y)` be the greedy complementary sequences of A140100 and A140101 (`Y(0) = 0`, `X(1) = 1`,
`Y(1) = 2`, and for `n > 1`, `X(n)` is the least unused positive integer and `Y(n) > X(n)` is the
least unused integer such that `Y(n) - X(n)` avoids all prior `Y(k) - X(k)` and `Y(k) + X(k)`).
Sequence A317192 is `A140100(n) - A140102(n) = X(n) - (Y(n) - X(n)) = 2 * X(n) - Y(n)` for `n ≥ 1`,
and A317193 consists of its first differences `A317192(n + 1) - A317192(n)` for `n ≥ 1`.

The entry conjectures that A317193 is the ternary tribonacci word A080843 (fixed point of
`0 ↦ 01`, `1 ↦ 02`, `2 ↦ 0`) encoded under `0 ↦ 1`, `1 ↦ -1`, `2 ↦ 0`.
-/

namespace OMA.S_oeis_a317193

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

/-- Encoding `0 ↦ 1`, `1 ↦ -1`, `2 ↦ 0` matching OEIS A317193. -/
def phi : Fin 3 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => 0

/-- Every greedy pair `(X, Y)` satisfies `(2 * X(n+1) - Y(n+1)) - (2 * X(n) - Y(n)) = phi (trib (n - 1))`
for all `n ≥ 1`. -/
theorem main : ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ, 1 ≤ n →
    (2 * (X (n + 1) : ℤ) - Y (n + 1)) - (2 * (X n : ℤ) - Y n) = phi (trib (n - 1)) := by
  sorry

end OMA.S_oeis_a317193
