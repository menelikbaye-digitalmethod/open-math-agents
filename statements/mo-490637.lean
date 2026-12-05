import Mathlib

/-!
# A combinatorial inequality

Source: https://mathoverflow.net/questions/490637
Credit: @zarnab222-dev

The question: for n >= 7 and m = floor(n/3), let K take values k in {1,...,m} with probability
proportional to binom(2k-1, k); is 2 E_m[binom(n-1-2K, K)] >= E_m[binom(n-2K, K)] for all n >= 7?
This states the case 7 <= n <= 150 of that inequality. The expectation E m f is the weighted mean
(sum over k in [1, m] of binom(2k-1, k) f(k)) divided by (sum over k in [1, m] of binom(2k-1, k)),
computed in the rationals. The natural-number subtractions never truncate here, since k <= n/3.
-/

namespace OMA.S_mo_490637

/-- The weight binom(2k-1, k) of the value k. -/
def w (k : ℕ) : ℚ := (Nat.choose (2 * k - 1) k : ℚ)

/-- The expectation of f(K) when K is distributed on {1, ..., m} with weights w. -/
def E (m : ℕ) (f : ℕ → ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc 1 m, w k * (f k : ℚ)) / ∑ k ∈ Finset.Icc 1 m, w k

theorem main : ∀ n ∈ Finset.Icc 7 150,
    2 * E (n / 3) (fun k => Nat.choose (n - 1 - 2 * k) k) ≥ E (n / 3) (fun k => Nat.choose (n - 2 * k) k) := by
  sorry

end OMA.S_mo_490637
