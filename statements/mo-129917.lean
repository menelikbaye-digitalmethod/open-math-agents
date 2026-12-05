import Mathlib

/-!
# A weighted sum of ratios of truncated binomial sums

Source: https://mathoverflow.net/questions/129917.
N is the original inner index y minus one. The outer index x runs from
k through n−1, and the inner index N runs from x through n−1.
-/
namespace OMA.S_mo_129917
open Finset

def mass (N k : ℕ) : ℚ := ∑ j ∈ range (k+1), (N.choose j : ℚ)

def ratio (N k : ℕ) : ℚ :=
  (∑ j ∈ range k, ((N-1).choose j : ℚ))/mass N k

def original (n k : ℕ) : ℚ := ∑ x ∈ Ico k n, ∑ N ∈ Ico x n, ratio N k

/-- A two-term approximation with an explicit uniform bound on the error
of any tail, including when k varies. The harmonic correction yields
the logarithmic term for fixed k. -/
theorem main : ∀ (k n m : ℕ), 0 < k → 3*k ≤ n → n ≤ m →
    |original m k-original n k-
      ((k:ℚ)*(m-n:ℕ)-(k:ℚ)^2*∑ j ∈ Ico n m, (1:ℚ)/j)| ≤
      4*(k:ℚ)^2*((1:ℚ)/n-1/m) := by
  sorry

end OMA.S_mo_129917
