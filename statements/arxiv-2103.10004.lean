import Mathlib

/-!
# Hadwiger's covering conjecture (smaller homothetic copies)

Source: https://arxiv.org/abs/2103.10004
(Covering the crosspolytope with its smaller homothetic copies)
Credit: @faddat

From the abstract: in 1957, Hadwiger made the famous conjecture that any convex body of
n-dimensional Euclidean space E^n can be covered by 2^n smaller positive homothetic
copies. Up to now, this conjecture is still open for all n >= 3.

A convex body is a compact convex set with nonempty interior. A smaller positive
homothetic copy of K is a set t + c K with t a vector and 0 < c < 1. Covered by 2^n
copies means covered by at most 2^n copies.
-/

namespace OMA.S_arxiv_2103_10004

/-- Hadwiger's covering conjecture: a convex body `K` in `ℝ^n` (`n ≥ 1`) is covered by at
most `2 ^ n` sets `t + c K` with `0 < c < 1`. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ T : Finset (EuclideanSpace ℝ (Fin n) × ℝ), T.card ≤ 2 ^ n ∧
      (∀ p ∈ T, 0 < p.2 ∧ p.2 < 1) ∧
      K ⊆ ⋃ p ∈ T, (fun x => p.1 + p.2 • x) '' K := by
  sorry

end OMA.S_arxiv_2103_10004
