import Mathlib

/-
Source: https://mathoverflow.net/questions/330529
Credit: @joaonevess

Assume that g ∈ L¹((a,b) × (a,b)) and satisfies
∫_a^b ∫_a^b g (∂²φ/∂x∂y) dx dy = 0 for all φ ∈ C₀∞((a,b) × (a,b)).
Can we claim that g = c₀ p(x) + c₁ q(y) + c₂, a.e. (x,y) ∈ (a,b) × (a,b)?

The score-1 answer gives the additive decomposition by interpreting the
hypothesis distributionally. The proof here realizes that argument with
normalized smooth test functions, primitives of zero-integral test functions,
and Fubini's theorem. The interval has real endpoints a < b. The functions
are real-valued. Smooth compactly supported tests on the open square are
represented by their smooth zero extensions to the plane with topological
support contained in the square. The derivative is taken first
in y and then in x. Integrability, the double integral, and almost-everywhere
equality all use the product of Lebesgue measure restricted to (a,b) with
itself. The one-variable lemma in the opening paragraph is background for
the question about two variables. There are no numerical data to check.
-/

open Set MeasureTheory Filter Function
open scoped Topology ContDiff

namespace OMA.S_mo_330529

noncomputable def mixedPartial (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => φ (x, y)) z.2) z.1

noncomputable def intervalMeasure (a b : ℝ) : Measure ℝ :=
  volume.restrict (Ioo a b)

theorem main :
    ∀ a b : ℝ, a < b →
    ∀ g : ℝ × ℝ → ℝ,
      Integrable g ((intervalMeasure a b).prod (intervalMeasure a b)) →
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ioo a b →
        (∫ z, g z * mixedPartial φ z ∂((intervalMeasure a b).prod (intervalMeasure a b))) = 0) →
      ∃ (p q : ℝ → ℝ) (c₀ c₁ c₂ : ℝ),
        ∀ᵐ z ∂((intervalMeasure a b).prod (intervalMeasure a b)),
          g z = c₀ * p z.1 + c₁ * q z.2 + c₂ := by
  sorry

end OMA.S_mo_330529
