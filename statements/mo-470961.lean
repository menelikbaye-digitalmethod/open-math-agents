import Mathlib
/-! # Random Walks on the natural numbers with self loops
https://mathoverflow.net/questions/470961 -/
namespace OMA.S_mo_470961
/-- Probability of hitting `T` within `n` steps from `x`, by first-step conditioning. -/
noncomputable def hit (p q : ℝ) (T : ℤ) : ℕ → ℤ → ℝ
| 0, x => if x = T then 1 else 0
| n+1, x => if x = T then 1 else (1-p)*hit p q T n x + ((p+q)/2)*hit p q T n (x+1) + ((p-q)/2)*hit p q T n (x-1)
/-- Exact binomial mixture of nonlazy hitting-time CDFs, summing over sets of move times. -/
theorem main : ∀ (p q : ℝ), 0 < p → p ≤ 1 → |q| ≤ p → ∀ (T : ℤ), 0 < T → ∀ n : ℕ,
 hit p q T n 0 = ∑ s ∈ (Finset.range n).powerset, p^s.card * (1-p)^(n-s.card) * hit 1 (q/p) T s.card 0 := by sorry
end OMA.S_mo_470961
