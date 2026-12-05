import Mathlib

/-!
# A284505: Fixed point of the morphism 0 -> 1, 1 -> 1100.

Source: https://oeis.org/A284505
Credit: @VestigeClub

## The conjecture

OEIS A284505 (offset 1, Clark Kimberling, Apr 04 2017) is the unique fixed point
`1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, ...` of the morphism `0 -> 1`, `1 -> 1100`.
Its COMMENT section states:

> Let u(n) = # 0's <= n and v(n) = # 1's <= n. Let r = (3+sqrt(3))/2 and s = sqrt(3),
> so that 1/r + 1/s = 1. Conjecture: -3 < n*r - u(n) < 4 and -2 < n*s - v(n) < 4 for n >= 1.

As confirmed by the companion sequences A284506 (positions of `0` in A284505, with comment
`-3 < n*r - a(n) < 4`) and A284507 (positions of `1` in A284505, with comment
`-2 < n*sqrt(3) - a(n) < 4`), `u(n)` is the 1-indexed position of the `n`-th `0` (A284506)
and `v(n)` is the 1-indexed position of the `n`-th `1` (A284507).

## Definitions

* `sigma` encodes `0 ↦ [1]` and `1 ↦ [1, 1, 0, 0]`.
* `iter k` is the `k`-th iterate of `sigma` on `[1]`.
* `a i` (for `i >= 1`) is the `i`-th letter (1-indexed) of the fixed point, read from `iter i`.
* `u n` and `v n` (for `n >= 1`) are the 1-indexed positions of the `n`-th `0` and `n`-th `1`
  in `a`, defined via `Nat.nth` at index `n - 1`.
-/

namespace OMA.S_oeis_a284505

/-- The morphism `0 -> 1, 1 -> 1100`. -/
def sigma : ℕ → List ℕ
  | 0 => [1]
  | _ => [1, 1, 0, 0]

/-- The `k`-th iterate of `sigma` applied to `[1]`. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [1]

/-- A284505(i) for `i >= 1`: the `i`-th letter of the fixed point (1-indexed). -/
def a (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- Position of the `n`-th `0` in A284505 (1-indexed, OEIS A284506). -/
noncomputable def u (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ a i = 0) (n - 1)

/-- Position of the `n`-th `1` in A284505 (1-indexed, OEIS A284507). -/
noncomputable def v (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ a i = 1) (n - 1)

noncomputable def r : ℝ := (3 + Real.sqrt 3) / 2
noncomputable def s : ℝ := Real.sqrt 3

theorem main : ∀ n : ℕ, 1 ≤ n →
    (-3 < (n : ℝ) * r - (u n : ℝ) ∧ (n : ℝ) * r - (u n : ℝ) < 4) ∧
    (-2 < (n : ℝ) * s - (v n : ℝ) ∧ (n : ℝ) * s - (v n : ℝ) < 4) := by
  sorry

end OMA.S_oeis_a284505
