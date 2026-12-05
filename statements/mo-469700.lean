import Mathlib

namespace OMA.S_mo_469700

open MeasureTheory

/-- MathOverflow 469700, Measurability of L^p(L^q) integrable functions
https://mathoverflow.net/questions/469700

Let `F : ℝ^n × (0, ∞) → ℝ` satisfy `∫_{ℝ^n} (∫_0^∞ |F(x, r)|^q dr)^(p/q) dx < ∞`
(with each slice `r ↦ F(x, r)` measurable and in `L^q(0, ∞)`). Suppose also that
for every `h ∈ L^{q'}(ℝ)`, the function `g(x) = ∫_0^∞ F(x, r) h(r) dr` is
Lebesgue measurable on `ℝ^n`. Is `F` necessarily Lebesgue measurable on
`ℝ^n × (0, ∞)`? -/
theorem main :
    ∀ (n : ℕ) (p q : ℝ) (q' : ENNReal),
      1 ≤ n → 1 ≤ p → 1 ≤ q → (ENNReal.ofReal q).HolderConjugate q' →
      ∀ F : (Fin n → ℝ) × ℝ → ℝ,
        (∀ x : Fin n → ℝ, Measurable (fun r => F (x, r))) →
        (∀ x : Fin n → ℝ, IntegrableOn (fun r => |F (x, r)| ^ q) (Set.Ioi (0 : ℝ))) →
        Integrable (fun x : Fin n → ℝ =>
          (∫ r in Set.Ioi (0 : ℝ), |F (x, r)| ^ q) ^ (p / q)) →
        (∀ h : ℝ → ℝ, MemLp h q' volume →
          NullMeasurable (fun x : Fin n → ℝ =>
            ∫ r in Set.Ioi (0 : ℝ), F (x, r) * h r) volume) →
        NullMeasurable F (volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := by
  sorry

end OMA.S_mo_469700
