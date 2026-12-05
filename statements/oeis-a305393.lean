import Mathlib

/-!
# OEIS A305393: First differences of A140102

Source: https://oeis.org/A305393
Credit: N. J. A. Sloane, Michel Dekking, Jeffrey Shallit

A140100 (`X`) and A140101 (`Y`) are complementary sequences defined greedily starting from
`Y(0) = 0`, `X(1) = 1`, `Y(1) = 2`, where `X(n)` is the least positive integer not yet appearing
among `Y(0)` and `X(k), Y(k)` for `1 ≤ k < n`, and `Y(n) > X(n)` is the least unused integer such
that `Y(n) - X(n)` avoids all earlier differences `Y(k) - X(k)` and sums `Y(k) + X(k)` for
`1 ≤ k < n`. A140102 is the sequence `n ↦ Y(n) - X(n)`, and A305393 (`offset 1`) is its first
difference sequence `a(n) = (Y(n + 1) - X(n + 1)) - (Y(n) - X(n))` for `n ≥ 1`.

Michel Dekking conjectured (2019), and Dekking, Shallit, and Sloane (2020, Theorem 18 / P1.52)
proved, that `(a(n))_{n ≥ 1} = 12 delta(x)`, where `x = A092782` is the ternary tribonacci word
over `{0, 1, 2}` (representing `{1, 2, 3}`, the fixed point of `0 ↦ 01`, `1 ↦ 02`, `2 ↦ 0`)
and `delta` is the morphism `0 ↦ 1112`, `1 ↦ 112`, `2 ↦ 12`.
-/

namespace OMA.S_oeis_a305393

/-- Numbers already taken in `{Y(0)} ∪ {X(k), Y(k) | 1 ≤ k < n}`. -/
def Used (X Y : ℕ → ℕ) (n m : ℕ) : Prop :=
  m = Y 0 ∨ ∃ k, 1 ≤ k ∧ k < n ∧ (m = X k ∨ m = Y k)

/-- Differences forbidden for `Y(n) - X(n)` from earlier rows `1 ≤ k < n`. -/
def Forbidden (X Y : ℕ → ℕ) (n d : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k < n ∧ (d = Y k - X k ∨ d = Y k + X k)

/-- Exact greedy recurrence defining `X = A140100` and `Y = A140101`. -/
def IsGreedyPair (X Y : ℕ → ℕ) : Prop :=
  Y 0 = 0 ∧ X 1 = 1 ∧ Y 1 = 2 ∧
    ∀ n, 2 ≤ n →
      IsLeast {x | 0 < x ∧ ¬ Used X Y n x} (X n) ∧
        IsLeast {y | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} (Y n)

/-- Tribonacci substitution over `Fin 3` (`0, 1, 2` representing `1, 2, 3`). -/
def tribStep : Fin 3 → List (Fin 3)
  | 0 => [0, 1]
  | 1 => [0, 2]
  | 2 => [0]

/-- Finite iterates `τ^k(0)` generating prefixes of the ternary tribonacci word `A092782`. -/
def tribWord : ℕ → List (Fin 3)
  | 0 => [0]
  | k + 1 => (tribWord k).flatMap tribStep

/-- The `n`-th term (`0`-indexed) of the ternary tribonacci word `A092782` shifted to `Fin 3`. -/
def trib (n : ℕ) : Fin 3 :=
  (tribWord n).getD n 0

/-- Dekking's morphism `delta : 1 ↦ 1112, 2 ↦ 112, 3 ↦ 12` encoded over `Fin 3`. -/
def delta : Fin 3 → List ℕ
  | 0 => [1, 1, 1, 2]
  | 1 => [1, 1, 2]
  | 2 => [1, 2]

/-- First differences of `A140102`, `a(n) = (Y(n + 1) - X(n + 1)) - (Y(n) - X(n))` (`n ≥ 1`). -/
def a (X Y : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Y (n + 1) - X (n + 1)) - (Y n - X n)

/-- Theorem (Dekking–Shallit–Sloane 2020): `a(1..N)` is a prefix of `[1, 2] ++ delta(trib)` for
every `N : ℕ`. -/
theorem main :
    ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ N : ℕ,
      ((List.range N).map fun i => a X Y (i + 1)) <+:
        [1, 2] ++ ((List.range N).map trib).flatMap delta := by
  sorry

end OMA.S_oeis_a305393
