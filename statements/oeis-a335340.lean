import Mathlib

/-!
# OEIS A335340: North-East paths by number of cyclic descents

Source: https://oeis.org/A335340
Credit: Sudharsan Rajendiran

A335340 is the triangle `T(n, k)` (`1 ≤ k ≤ n`) counting North-East paths from `(0,0)` to `(n,n)`
(steps `(1,0)` = East and `(0,1)` = North) with exactly `k` cyclic descents. A cyclic descent is a
North step followed by an East step, where the last and first steps also form a cyclic descent if
the path ends with a North step and starts with an East step. The author of the entry conjectures
that the polynomial `Sum_{k=1..n} T(n,k) t^k` is real-rooted for all `n`. We state: for every
`n ≥ 1`, every complex root of this polynomial is real.

Conventions: a path is `s : Fin (2n) → Bool` with exactly `n` entries `true` (`true` = North step,
`false` = East step); position `i` is a cyclic descent if `s i = true` and `s (finRotate _ i) = false`,
where `finRotate` sends `i` to `i + 1` and the last position to the first. The polynomial has
rational coefficients; its complex roots are the `z : ℂ` with `Polynomial.aeval z _ = 0`.
-/

namespace OMA.S_oeis_a335340

open Polynomial

/-- The number of cyclic descents of a step sequence `s` of length `2n`. -/
def cycDes (n : ℕ) (s : Fin (2 * n) → Bool) : ℕ :=
  (Finset.univ.filter fun i => s i = true ∧ s (finRotate (2 * n) i) = false).card

/-- `T(n, k)`: the number of North-East paths from `(0,0)` to `(n,n)` with `k` cyclic descents. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin (2 * n) → Bool =>
    (Finset.univ.filter fun i => s i = true).card = n ∧ cycDes n s = k).card

/-- The row polynomial `Sum_{k=1..n} T(n,k) t^k`. -/
noncomputable def rowPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.Icc 1 n, C (T n k : ℚ) * X ^ k

theorem main : ∀ n ≥ 1, ∀ z : ℂ, aeval z (rowPoly n) = 0 → z.im = 0 := by
  sorry

end OMA.S_oeis_a335340
