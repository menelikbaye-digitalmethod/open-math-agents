import Mathlib

/-!
# OEIS A326823: iterations of k -> k/2 or k + (least square > k) to reach 1 or 11

Source: https://oeis.org/A326823
Credit: Sudharsan Rajendiran

A326823(n) (offset 1) is the number of iterations needed to reach 1 or 11 starting at `n` and using the
map `k -> k/2` if `k` is even, otherwise `k -> k + (smallest square greater than k)`.
It is conjectured that this algorithm always terminates at 1 or 11 (checked by Neil Fernandez for
n <= 2*10^6 and by Jim Nastos for n <= 43*10^6, Oct 2019), i.e. that `a(n)` is well defined for all
`n ≥ 1`. We state: for every `n ≥ 1` some iterate of the map equals 1 or 11.

Conventions: the smallest perfect square strictly greater than `k` is `(Nat.sqrt k + 1)^2`.
`a(n)` itself would be the least such number of iterations.
-/

namespace OMA.S_oeis_a326823

/-- The map: `k / 2` for even `k`, otherwise `k` plus the least perfect square greater than `k`. -/
def f (k : ℕ) : ℕ :=
  if k % 2 = 0 then k / 2 else k + (Nat.sqrt k + 1) ^ 2

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 11 := by
  sorry

end OMA.S_oeis_a326823
