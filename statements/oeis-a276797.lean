import Mathlib

/-!
OEIS A276797: Partial sums of A276794 (indicator function of A003145 in 1-based indexing,
i.e., occurrences of `1` in the infinite ternary tribonacci word A080843).

Conjecture of N. J. A. Sloane, proved by Dekking, Shallit, and Sloane (2020):
for the complementary greedy queens sequences `(X, Y) = (A140100, A140101)` starting from
`Y(0) = 0, X(1) = 1, Y(1) = 2`, the shifted differences satisfy `(Y(n) - X(n)) - n = a(n - 1)`
for all `n ≥ 1`.
-/

namespace OMA.S_oeis_a276797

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

/-- Partial sums of A276794: `a(0) = 0`, `a(1) = 0`, `a(2) = 1`, ..., counting `1`s in the first
`n` 0-indexed positions of the infinite ternary tribonacci word `trib`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if trib k = 1 then 1 else 0

theorem main : ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ, 1 ≤ n →
    (Y n - X n) - n = a (n - 1) := by
  sorry

end OMA.S_oeis_a276797
