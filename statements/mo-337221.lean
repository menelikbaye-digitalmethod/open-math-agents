import Mathlib

/-! Original question: https://mathoverflow.net/questions/337221 -/
namespace OMA.S_mo_337221

/-- Ordinary monomial coordinates of the substitution operator. Conjugation by
the diagonal factorial matrix gives the exponential Bell/Sheffer array. -/
noncomputable def entry (f : PowerSeries ℚ) (i j : ℕ) : ℚ := PowerSeries.coeff i (f ^ j)

theorem main : ∀ (f g : PowerSeries ℚ), PowerSeries.HasSubst f → PowerSeries.HasSubst g →
  PowerSeries.subst f g = PowerSeries.X → PowerSeries.subst g f = PowerSeries.X →
  ∀ i j : ℕ, (∑ᶠ k : ℕ, entry f i k * entry g k j) = (if i = j then 1 else 0) ∧
    (∑ᶠ k : ℕ, entry g i k * entry f k j) = (if i = j then 1 else 0) := by
  sorry

end OMA.S_mo_337221
