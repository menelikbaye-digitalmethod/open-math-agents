import Mathlib

/-! Source: https://mathoverflow.net/questions/261287 -/

open MeasureTheory

namespace OMA.S_mo_261287

/-- A sufficient Hamburger moment test for sequences with a specified
finite recurrence. Once the recurrence holds, only the characteristic
roots and the first d moments enter the test. -/
theorem main : ∀ (m : ℕ → ℝ) (d : ℕ) (_ : 0 < d)
    (c roots weights : Fin d → ℝ),
    Function.Injective roots → (∀ i, 0 ≤ weights i) →
    (∀ i, roots i ^ d = ∑ j : Fin d, c j * roots i ^ (j : ℕ)) →
    (∀ k : ℕ, m (k + d) = ∑ j : Fin d, c j * m (k + (j : ℕ))) →
    (∀ j : Fin d, m (j : ℕ) = ∑ i : Fin d, weights i * roots i ^ (j : ℕ)) →
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ ∧
        (∫ x : ℝ, x ^ k ∂μ) = m k := by sorry

end OMA.S_mo_261287
