import Mathlib
/-! # Estimating E[X; A] for an inter-quantile range
https://mathoverflow.net/questions/240450 -/
namespace OMA.S_mo_240450
noncomputable def q (p : Fin 3 → ℝ) (u : ℝ) : Fin 3 :=
  if u ≤ p 0 then 0 else if u ≤ p 0 + p 1 then 1 else 2
noncomputable def target (p : Fin 3 → ℝ) : ℝ :=
  ∑ i, if q p (1/4) ≤ i ∧ i ≤ q p (3/4) then (i.val : ℝ) * p i else 0
theorem main : ∀ (n : ℕ), 0 < n → ∀ T : (Fin n → Fin 3) → ℝ,
  ∃ p : Fin 3 → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
    (∑ s : Fin n → Fin 3, if |T s - target p| > 1/8 then ∏ j, p (s j) else 0) > 1/4 := by sorry
end OMA.S_mo_240450
