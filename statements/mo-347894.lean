import Mathlib

/-! # How can we solve this kind of saddle point problem?
Source: https://mathoverflow.net/questions/347894 -/

namespace OMA.S_mo_347894
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def energy {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (κ : Kernel E E) (g : Lp ℝ 2 μ) : ℝ :=
  ∫ x, (∫ y, |g x - g y| ^ 2 ∂(κ x)) ∂μ

def admissible {E : Type*} [MeasurableSpace E] (μ : Measure E) : Set (Lp ℝ 2 μ) :=
  {g | (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C) ∧
    (∫ x, g x ∂μ) = 0}

/-- No nonzero competitor exists, so the extended-real objective is constant. -/
theorem main :
    ∀ {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (base : Measure E) (p : E → ℝ≥0∞) (_ : Measurable p)
      [IsProbabilityMeasure (base.withDensity p)]
      (W : Set H) (_ : IsClosed W) (_ : Convex ℝ W) (_ : interior W = ∅)
      (_ : ∀ w ∈ W, ‖w‖ ≤ 1) (κ : W → Kernel E E)
      (_ : ∀ w x, κ w x Set.univ ≤ 1)
      (_ : ∀ w, Measure.map Prod.swap ((base.withDensity p).compProd (κ w)) =
        (base.withDensity p).compProd (κ w)),
    let μ := base.withDensity p
    admissible μ = {0} ∧ ∀ w : W,
      (⨅ g : {g // g ∈ admissible μ \ {0}},
        ((energy μ (κ w) g.1 / ‖g.1‖ ^ 2 : ℝ) : EReal)) = ⊤ := by
  sorry

end OMA.S_mo_347894
