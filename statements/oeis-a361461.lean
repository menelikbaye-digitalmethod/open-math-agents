import Mathlib

/-!
# OEIS A361461: numbers k with x(k+1) = 2 x(k), x(n) = x(n-1) + lcm(x(n-1), n)

Source: https://oeis.org/A361461
Credit: Sudharsan Rajendiran

Let `x(1) = 1` and `x(n) = x(n-1) + lcm(x(n-1), n)` (A135504). A361461 lists the numbers `k` such
that `x(k+1) = 2 x(k)` (2, 5, 7, 8, 11, 13, ...), i.e. the positions of 1's in
A135506(k) = `x(k+1)/x(k) - 1`. It is conjectured (see the Ruiz-Cabello paper) that this sequence
also gives all numbers `k` for which A135506(k) is not a prime. We state this as an equality of
sets of indices `k ≥ 1`.

Conventions: `x 0 = 1` is an unused placeholder; `x k` divides `x (k+1)` (since `x(k+1) =
x(k) + lcm(x(k), k+1)`), so the division in A135506 is exact.
-/

namespace OMA.S_oeis_a361461

/-- A135504: `x(1) = 1`, `x(n) = x(n-1) + lcm(x(n-1), n)`. -/
def x : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => x (n + 1) + Nat.lcm (x (n + 1)) (n + 2)

/-- A135506(k) = x(k+1)/x(k) - 1. -/
def b (k : ℕ) : ℕ := x (k + 1) / x k - 1

theorem main :
    {k : ℕ | 1 ≤ k ∧ x (k + 1) = 2 * x k} = {k : ℕ | 1 ≤ k ∧ ¬ (b k).Prime} := by
  sorry

end OMA.S_oeis_a361461
