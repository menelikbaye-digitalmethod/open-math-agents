import Mathlib

/-!
# OEIS A305374: First differences of A140101

Source: https://oeis.org/A305374

Let `(X, Y)` be the greedy pair of sequences A140100 and A140101: `Y(0) = 0`, `X(1) = 1`,
`Y(1) = 2`, and for `n ≥ 2`, `X(n)` is the least positive integer not appearing in
`{Y(0)} ∪ {X(k), Y(k) : 1 ≤ k < n}` and `Y(n)` is the least integer `> X(n)` not appearing in
that set such that `Y(n) - X(n)` does not appear in `{Y(k) - X(k), Y(k) + X(k) : 1 ≤ k < n}`.
A305374 is the sequence of first differences `a(n) = Y(n + 1) - Y(n)` for `n ≥ 0`.

Let `x` be the ternary tribonacci word (A080843 / A092782), the fixed point of the morphism
`0 ↦ 01`, `1 ↦ 02`, `2 ↦ 0` starting from `0`, and let `A003144` be the 1-indexed positions of
`0` in `x` (prefixed by `0` at index `0`, so its first differences are `1` followed by A276788).
Let `THETA` (A275925) be the fixed point starting from `3` of `sigma`: `3 ↦ 3656`, `5 ↦ 365656`,
`6 ↦ 3656656`, encoded on `Fin 3` via `0 = 6`, `1 = 5`, `2 = 3`.
Dekking, Shallit, and Sloane (2020) proved all three conjectured characterizations stated in the
entry:
- `(a(n))_{n ≥ 0} = 2.TTW(3, 3, 2)` (prepending `2` to the image of `x` under `0, 1 ↦ 3`, `2 ↦ 2`);
- `(a(n))_{n ≥ 0} = THETA(3, 3, 2)` (replacing `6, 5 ↦ 3` and `3 ↦ 2` in A275925);
- `(a(n))_{n ≥ 0}` equals `(1` followed by `A276788)` with `1` added to every term.
-/

namespace OMA.S_oeis_a305374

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

/-- The A275925 morphism `sigma` on `{6, 5, 3}` encoded as `0 = 6`, `1 = 5`, `2 = 3`. -/
def sigma : Fin 3 → List (Fin 3)
  | 0 => [2, 0, 1, 0, 0, 1, 0]
  | 1 => [2, 0, 1, 0, 1, 0]
  | 2 => [2, 0, 1, 0]

/-- The `k`-th iterate of `sigma` starting from `[2]` (`3` in A275925). -/
def thetaWord : ℕ → List (Fin 3)
  | 0 => [2]
  | k + 1 => (thetaWord k).flatMap sigma

/-- The `n`-th entry (0-indexed) of `THETA(3, 3, 2)`. -/
def theta332 (n : ℕ) : ℕ :=
  if (thetaWord n).getD n 2 = 2 then 2 else 3

/-- A003144 prefixed with `0` at index `0`: `a003144 (n + 1)` is the `(n + 1)`-st 1-indexed
position of `0` in `trib`. -/
noncomputable def a003144 : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.nth (fun i => trib i = 0) n + 1

/-- First differences of A140101 equal `2.TTW(3, 3, 2)`, `THETA(3, 3, 2)`, and
`1 + (1 followed by A276788)`. -/
theorem main : ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ,
    Y (n + 1) - Y n = (match n with | 0 => 2 | k + 1 => if trib k = 2 then 2 else 3) ∧
    Y (n + 1) - Y n = theta332 n ∧
    Y (n + 1) - Y n = (a003144 (n + 1) - a003144 n) + 1 := by
  sorry

end OMA.S_oeis_a305374
