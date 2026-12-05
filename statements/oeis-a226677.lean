import Mathlib

/-!
# OEIS A226677: a(n) > 0 for all n

Source: https://oeis.org/A226677
Credit: @max-otc

Conjecture: for every n ≥ 1 there is a positive odd k such that the 3x-k function T_k has a
primitive cycle of positive integers with exactly n odd elements (so a(n) > 0).
Conventions: T_k(x) = x/2 for even x, (3x-k)/2 for odd x, on ℤ, with k odd. The cycle has minimal
period p and starts at x > 0. It is primitive if the gcd of its elements is 1, i.e. it is not a
common multiple of another cycle. The odd elements are counted over one period.
-/

namespace OMA.S_oeis_a226677

/-- The 3x-k function on integers. -/
def T (k x : ℤ) : ℤ := if Even x then x / 2 else (3 * x - k) / 2

/-- Conjecture: a(n) > 0 for all n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, 0 < k ∧ Odd k ∧ ∃ x : ℤ, 0 < x ∧ ∃ p : ℕ, 0 < p ∧
    (T k)^[p] x = x ∧ (∀ q : ℕ, 0 < q → q < p → (T k)^[q] x ≠ x) ∧
    (Finset.range p).gcd (fun i => (T k)^[i] x) = 1 ∧
    ((Finset.range p).filter (fun i => Odd ((T k)^[i] x))).card = n := by
  sorry

end OMA.S_oeis_a226677
