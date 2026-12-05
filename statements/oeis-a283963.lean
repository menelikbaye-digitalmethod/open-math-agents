import Mathlib

/-!
# A283963: Fixed point of the morphism 0 -> 1, 1 -> 1010.

Source: https://oeis.org/A283963
Credit: @VestigeClub

## The conjecture

OEIS A283963 (offset 1, Clark Kimberling, Mar 25 2017) is the unique fixed point
`1, 0, 1, 0, 1, 1, 0, 1, 0, 1, ...` of the morphism `0 -> 1`, `1 -> 1010`.
Its COMMENT section states:

> Let u(n) = # 0's <= n and v(n) = # 1's <= n. Let r = (3+sqrt(3))/2 and s = sqrt(3),
> so that 1/r + 1/s = 1. Conjecture: -1 < n*r - u(n) < 2 and -1 < n*s - v(n) < 2 for n >= 1.

As confirmed by the entry's cross-references and Mathematica code
(`Flatten[Position[s, 0]] (* A283964 *)` and `Flatten[Position[s, 1]] (* A283965 *)`, whose own
comments state the identical bounds `-1 < n*r - a(n) < 2` and `-1 < n*sqrt(3) - a(n) < 2`),
`u(n)` is the position of the `n`-th `0` (A283964) and `v(n)` is the position of the `n`-th `1`
(A283965), both 1-indexed.

## Definitions

* `sigma` encodes `0 ↦ [1]` and `1 ↦ [1, 0, 1, 0]`.
* `iter k` is the `k`-th iterate of `sigma` on `[1]`. Since `sigma 1` begins with `1`, each
  iterate extends the previous one and has length at least `k + 1`.
* `a i` (for `i >= 1`) is the `i`-th letter (1-indexed) of the fixed point, read from `iter i`.
* `u n` and `v n` (for `n >= 1`) are the 1-indexed positions of the `n`-th `0` and `n`-th `1`
  in `a`, defined via `Nat.nth` at index `n - 1`.
-/

namespace OMA.S_oeis_a283963

/-- The morphism `0 -> 1, 1 -> 1010`. -/
def sigma : ℕ → List ℕ
  | 0 => [1]
  | _ => [1, 0, 1, 0]

/-- The `k`-th iterate of `sigma` applied to `[1]`. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [1]

/-- A283963(i) for `i >= 1`: the `i`-th letter of the fixed point (1-indexed). -/
def a (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- Position of the `n`-th `0` in A283963 (1-indexed, OEIS A283964). -/
noncomputable def u (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ a i = 0) (n - 1)

/-- Position of the `n`-th `1` in A283963 (1-indexed, OEIS A283965). -/
noncomputable def v (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ a i = 1) (n - 1)

noncomputable def r : ℝ := (3 + Real.sqrt 3) / 2
noncomputable def s : ℝ := Real.sqrt 3

theorem main : ∀ n : ℕ, 1 ≤ n →
    (-1 < (n : ℝ) * r - (u n : ℝ) ∧ (n : ℝ) * r - (u n : ℝ) < 2) ∧
    (-1 < (n : ℝ) * s - (v n : ℝ) ∧ (n : ℝ) * s - (v n : ℝ) < 2) := by
  sorry

end OMA.S_oeis_a283963
