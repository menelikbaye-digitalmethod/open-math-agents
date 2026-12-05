import Mathlib
/-! # Why should we regard PL(M) as a simplicial group?
https://mathoverflow.net/questions/211638

Already on the translation subgroup of PL(ℝ), no topology detects the PL
one-simplices as its continuous paths. We test the total map (t,x) ↦
(t,x+a(t)) on the strip: on each compact subrectangle its second coordinate
must be given piecewise by finitely many affine formulas (the first coordinate
is the identity). For continuous translation parameters this is precisely piecewise linearity of
the parameter function on the unit interval. -/
namespace OMA.S_mo_211638

def PLTranslation (a : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ s : Finset (ℝ × ℝ × ℝ),
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Set.Icc (-R) R,
      ∃ c ∈ s, x + a t = c.1*t + c.2.1*x + c.2.2

abbrev usual : TopologicalSpace ℝ := inferInstance

theorem main : ¬ ∃ T : TopologicalSpace ℝ, ∀ a : ℝ → ℝ, @ContinuousOn ℝ ℝ usual usual a (Set.Icc 0 1) →
    (@ContinuousOn ℝ ℝ usual T a (Set.Icc 0 1) ↔ PLTranslation a) := by sorry
end OMA.S_mo_211638
