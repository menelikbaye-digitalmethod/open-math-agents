import Mathlib

/-!
# OEIS A395110: integer functions on a grid equal to the ceiling of the average of their neighbors

Source: https://oeis.org/A395110
Credit: Sudharsan Rajendiran

A395110(n) (offset 1) is the number of functions on the grid `[0, n+1]^2` which are zero on the
boundary and satisfy `f(i,j) = ceiling((f(i-1,j) + f(i,j-1) + f(i+1,j) + f(i,j+1))/4)` for
`1 ≤ i, j ≤ n`; equivalently, the (discrete) Laplacian
`4 f(i,j) - f(i-1,j) - f(i,j-1) - f(i+1,j) - f(i,j+1)` takes values in `{0, 1, 2, 3}` at every
interior point. The OEIS entry states that if the Laplacian is bounded by 2 (that is, takes values
in `{0, 1, 2}`) and `f` is zero on the boundary, one can construct `2^(floor(n/2))` such functions,
and conjectures that this is the exact number of such functions. We state this conjecture.

Conventions: a function is `f : ℕ × ℕ → ℤ` that vanishes outside the interior `[1, n]^2`
(so it is zero on the boundary of `[0, n+1]^2`, and its values outside the grid are fixed to `0`,
which makes these functions correspond exactly to the grid functions). `count S n` is the number
of such functions whose Laplacian lies in `S` at every interior point, as `Set.ncard` (which
is `0` for an infinite set, so the equality with `2 ^ (n / 2) ≠ 0` also asserts finiteness).
A395110 itself is `count {0, 1, 2, 3}`; the conjecture is about `count {0, 1, 2}`, for `n ≥ 1`.
-/

namespace OMA.S_oeis_a395110

/-- The discrete Laplacian `4 f(i,j) - f(i-1,j) - f(i+1,j) - f(i,j-1) - f(i,j+1)`
(used only at points with `i, j ≥ 1`). -/
def lap (f : ℕ × ℕ → ℤ) (i j : ℕ) : ℤ :=
  4 * f (i, j) - f (i - 1, j) - f (i + 1, j) - f (i, j - 1) - f (i, j + 1)

/-- The number of integer functions supported on `[1, n]^2` whose Laplacian takes values in
`S` at every point of `[1, n]^2`. -/
noncomputable def count (S : Set ℤ) (n : ℕ) : ℕ :=
  Set.ncard {f : ℕ × ℕ → ℤ |
    (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → f (i, j) = 0) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap f i j ∈ S)}

/-- A395110(n): Laplacian in `{0, 1, 2, 3}`, i.e. `f(i,j)` is the ceiling of the neighbor average. -/
noncomputable def a (n : ℕ) : ℕ := count {0, 1, 2, 3} n

theorem main : ∀ n : ℕ, 1 ≤ n → count {0, 1, 2} n = 2 ^ (n / 2) := by
  sorry

end OMA.S_oeis_a395110
