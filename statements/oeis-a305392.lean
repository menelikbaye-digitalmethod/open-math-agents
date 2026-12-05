import Mathlib

/-!
# OEIS A305392: First differences of A140100

Source: https://oeis.org/A305392

Let `(X, Y)` be the greedy pair of sequences A140100 and A140101: `Y(0) = 0`, `X(1) = 1`,
`Y(1) = 2`, and for `n ≥ 2`, `X(n)` is the least positive integer not appearing in
`{Y(0)} ∪ {X(k), Y(k) : 1 ≤ k < n}` and `Y(n)` is the least integer `> X(n)` not appearing in
that set such that `Y(n) - X(n)` does not appear in `{Y(k) - X(k), Y(k) + X(k) : 1 ≤ k < n}`.
A305392 is the sequence of first differences `a(n) = X(n + 1) - X(n)` for `n ≥ 1`.

Let `x` be the ternary tribonacci word (A080843 / A092782), the fixed point of the morphism
`0 ↦ 01`, `1 ↦ 02`, `2 ↦ 0` starting from `0`, and let `delta` be Michel Dekking's morphism
`0 ↦ 2212121212121`, `1 ↦ 22121212121`, `2 ↦ 2212121`.
Dekking, Shallit, and Sloane (2020) proved both conjectures stated in the entry:
`(a(n))_{n ≥ 1} = 212121 delta(x)` and `(a(n))_{n ≥ 1} = TTW(2, 1, 1)` (replacing `0` by `2`
and `1, 2` by `1` in `x`).
-/

namespace OMA.S_oeis_a305392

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

/-- Dekking's morphism `delta` for A305392. -/
def delta : Fin 3 → List ℕ
  | 0 => [2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]
  | 1 => [2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]
  | 2 => [2, 2, 1, 2, 1, 2, 1]

/-- The `n`-th entry (0-indexed) of `212121 delta(x)`. -/
def dekkingWord (n : ℕ) : ℕ :=
  ([2, 1, 2, 1, 2, 1] ++ (tribWord n).flatMap delta).getD n 0

/-- First differences of A140100 equal both `212121 delta(x)` and `TTW(2, 1, 1)`. -/
theorem main : ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ, 1 ≤ n →
    X (n + 1) - X n = dekkingWord (n - 1) ∧
    X (n + 1) - X n = (if trib (n - 1) = 0 then 2 else 1) := by
  sorry

end OMA.S_oeis_a305392
