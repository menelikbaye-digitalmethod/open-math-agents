import Mathlib

/-!
# OEIS A381228: first row of A381227 containing n

Source: https://oeis.org/A381228
Credit: Sudharsan Rajendiran

A381228(n) is the smallest `k` such that `n` appears in row `k` of the triangle A381227, or `-1` if
`n` never appears in A381227. Row `k` of A381227 lists the distinct positive integers obtainable from
`k!` by optionally applying the operations square root, floor and ceiling, in any order (see A381226).
The entry conjectures: every positive integer appears in A381227 (equivalently, A381228 never takes
the value `-1`).

Conventions: an integer can only be produced from an integer `x` by taking `⌊√x⌋` or `⌈√x⌉`
(possibly after several square roots, but `⌊√⌊y⌋⌋ = ⌊√y⌋` and `⌈√⌈y⌉⌉ = ⌈√y⌉` for real `y ≥ 0`, and
`√x` itself is an integer only when it equals `⌊√x⌋`), so row `k` is the set of positive integers
reachable from `k!` (including `k!` itself) by finitely many steps `x ↦ ⌊√x⌋` or `x ↦ ⌈√x⌉`.
Rows are indexed by `k ≥ 1`. This reproduces the listed data of A381228.
-/

namespace OMA.S_oeis_a381228

/-- One move: from `x` to `⌊√x⌋` or to `⌈√x⌉`. -/
def step (x y : ℕ) : Prop :=
  y = ⌊Real.sqrt (x : ℝ)⌋₊ ∨ y = ⌈Real.sqrt (x : ℝ)⌉₊

/-- `m` appears in row `k` of A381227: `m` is positive and reachable from `k!` by moves. -/
def InRow (k m : ℕ) : Prop :=
  0 < m ∧ Relation.ReflTransGen step (Nat.factorial k) m

theorem main : ∀ m : ℕ, 0 < m → ∃ k : ℕ, 1 ≤ k ∧ InRow k m := by
  sorry

end OMA.S_oeis_a381228
