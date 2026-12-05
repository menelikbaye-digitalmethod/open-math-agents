import Mathlib

/-! Concentration of posterior probability around a tiny fraction of the prior volume.
https://mathoverflow.net/questions/417689
A universal bulk-volume bound for finite Bayesian models. Positive posterior masses `p`
are realized by likelihood `p i / x i` under prior `x`, with evidence one. -/
namespace OMA.S_mo_417689

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x p : Fin n → ℝ),
      (∀ i, 0 < x i) → (∀ i, 0 < p i) → (∑ i, x i) = 1 → (∑ i, p i) = 1 →
      ∃ s : Finset (Fin n), (1 / 2 : ℝ) ≤ ∑ i ∈ s, p i ∧
        (∑ i ∈ s, x i) ≤ C * Real.exp (-(∑ i, p i * Real.log (p i / x i))) := by sorry
end OMA.S_mo_417689
