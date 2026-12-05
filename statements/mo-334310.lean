import Mathlib
/-! # Balog's lower bound for ratios of sums
https://mathoverflow.net/questions/334310
The asymptotic lower bound is stated for cardinality at least four. -/
namespace OMA.S_mo_334310
open scoped Pointwise
noncomputable def ratios (A : Finset ℝ) : Finset ℝ :=
  ((A+A) ×ˢ ((A+A).erase 0)).image (fun p => p.1 / p.2)
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, 4 ≤ A.card → c * (A.card : ℝ)^2 ≤ (ratios A).card := by sorry
end OMA.S_mo_334310
