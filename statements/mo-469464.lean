import Mathlib

/-!
# The endpoint complex interpolation embedding into L∞

Source: https://mathoverflow.net/questions/469464

The space in the question is the Calderón complex interpolation space at one half
between complex `L¹(ℝ)` and `W²,¹(ℝ)`. The norm on the latter is the sum of the
three `L¹` norms of a function and its first two weak derivatives. Boundary data
on the right edge are continuous in that norm. The bound is stated directly for
analytic strip families, with the essential supremum on the real line.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_469464

open MeasureTheory
open scoped ContDiff ENNReal

noncomputable abbrev LOne := Lp ℂ 1 (volume : Measure ℝ)

/-- The distributional derivative on the whole real line. -/
def IsWeakDerivative (f g : LOne) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ (∞ : ℕ∞ω) φ → HasCompactSupport φ →
    (∫ x, f x * deriv φ x) = -(∫ x, g x * φ x)

/-- Strip families give a uniform interpolation bound at the midpoint. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : ℂ → LOne) (g h : ℝ → LOne) (B : ℝ), 0 ≤ B →
        ContinuousOn F {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1} →
        DifferentiableOn ℂ F {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1} →
        Bornology.IsBounded (F '' {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1}) →
        Continuous (fun t : ℝ => F (1 + (t : ℂ) * Complex.I)) →
        Continuous g → Continuous h →
        (∀ t : ℝ,
          let right := F (1 + (t : ℂ) * Complex.I)
          IsWeakDerivative right (g t) ∧ IsWeakDerivative (g t) (h t) ∧
            ‖F ((t : ℂ) * Complex.I)‖ ≤ B ∧ ‖right‖ + ‖g t‖ + ‖h t‖ ≤ B) →
        eLpNorm (fun x => F (1 / 2) x) ⊤ volume ≤ ENNReal.ofReal (C * B) := by
  sorry

end OMA.S_mo_469464
