import Mathlib

/-!
# A283966: Fixed point of the morphism 0 -> 1, 1 -> 10101.

Source: https://oeis.org/A283966
Credit: @VestigeClub

## The conjecture

OEIS A283966 (offset 1, Clark Kimberling, Mar 25 2017) is the unique fixed point
`1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, ...` of the morphism `0 -> 1`, `1 -> 10101`.
Its COMMENT section states:

> Let u(n) = # 0's <= n and v(n) = # 1's <= n. Let r = (7+sqrt(17))/4 and s = (-1+sqrt(17))/2,
> so that 1/r + 1/s = 1. Conjecture: -1 < n*r - u(n) < 3 and -1 < n*s - v(n) < 2 for n >= 1.

As in Kimberling's companion position sequences (A283967 for positions of `0` and A283968 for
positions of `1`), `u(n)` denotes the 1-indexed position of the `n`-th `0` and `v(n)` denotes
the 1-indexed position of the `n`-th `1` in A283966.

## Definitions

* `sigma` encodes `0 ↦ [1]` and `1 ↦ [1, 0, 1, 0, 1]`.
* `iter k` is the `k`-th iterate of `sigma` on `[1]`.
* `a i` (for `i >= 1`) is the `i`-th letter (1-indexed) of the fixed point, read from `iter i`.
* `u n` and `v n` (for `n >= 1`) are the 1-indexed positions of the `n`-th `0` and `n`-th `1`
  in `a`, defined via `Nat.nth` at index `n - 1`.
-/

namespace OMA.S_oeis_a283966

/-- The morphism `0 -> 1, 1 -> 10101`. -/
def sigma : ℕ → List ℕ
  | 0 => [1]
  | _ => [1, 0, 1, 0, 1]

/-- The `k`-th iterate of `sigma` applied to `[1]`. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [1]

/-- A283966(i) for `i >= 1`: the `i`-th letter of the fixed point (1-indexed). -/
def a (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- Position of the `n`-th `0` in A283966 (1-indexed, OEIS A283967). -/
noncomputable def u (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ a i = 0) (n - 1)

/-- Position of the `n`-th `1` in A283966 (1-indexed, OEIS A283968). -/
noncomputable def v (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ a i = 1) (n - 1)

noncomputable def r : ℝ := (7 + Real.sqrt 17) / 4
noncomputable def s : ℝ := (-1 + Real.sqrt 17) / 2

theorem main : ∀ n : ℕ, 1 ≤ n →
    (-1 < (n : ℝ) * r - (u n : ℝ) ∧ (n : ℝ) * r - (u n : ℝ) < 3) ∧
    (-1 < (n : ℝ) * s - (v n : ℝ) ∧ (n : ℝ) * s - (v n : ℝ) < 2) := by
  sorry

end OMA.S_oeis_a283966
