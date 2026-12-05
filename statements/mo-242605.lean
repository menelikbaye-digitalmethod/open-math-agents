import Mathlib

/-! Source: https://mathoverflow.net/questions/242605 -/

open Finset

namespace OMA.S_mo_242605

/-- Unordered selections of distinct positive integers below the prime. -/
def selections (p n k : ℕ) : Finset (Finset ℕ) :=
  ((Ioo 0 p).powersetCard n).filter fun s =>
    (↑s : Set ℕ).Pairwise Nat.Coprime ∧
      ∀ u ∈ s.powersetCard k, (∏ x ∈ u, x) < p

/-- If t is the ceiling of the k-th root of p, this gives a polynomial upper
bound in p and t. At most k − 1 entries can be as large as t. -/
theorem main : ∀ p n k t : ℕ, p.Prime → 0 < k → k < n → p ≤ t ^ k →
    (selections p n k).card ≤
      (t - 1).choose (n - k + 1) * (p - 1).choose (k - 1) := by sorry

end OMA.S_mo_242605
