import Mathlib

/-!
# Variation of steepest descent/Laplace methods for non-exponential integrands
[Source](https://mathoverflow.net/questions/316055)
-/

namespace OMA.S_mo_316055

theorem main :
    ∀ (f g M : ℝ → ℝ) (B c₀ c : ℝ),
      0 < c₀ →
      0 < c →
      Measurable f →
      ContinuousAt f 0 →
      (∀ x, |f x| ≤ B) →
      Measurable g →
      (∀ x, g x ≤ -c₀ * x ^ 2) →
      Filter.Tendsto (fun x => g x / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (-c)) →
      Continuous M →
      (∀ t, 0 ≤ M t) →
      (∀ x y, x ≤ y → y ≤ 0 → M x ≤ M y) →
      MeasureTheory.Integrable (fun u : ℝ => M (-u ^ 2)) →
      Filter.Tendsto
        (fun lam : ℝ => Real.sqrt lam * ∫ x : ℝ, f x * M (lam * g x))
        Filter.atTop
        (nhds ((f 0 / Real.sqrt c) * ∫ u : ℝ, M (-u ^ 2))) := by
  sorry

end OMA.S_mo_316055
