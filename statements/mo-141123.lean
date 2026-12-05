import Mathlib

/-!
Joint law versus product of marginals: both directions of absolute continuity descend under separate measurable deterministic observations, and are reflected under measurable recoverability. This gives invariance/equivalence under faithful recodings of both variables.
Source: https://mathoverflow.net/questions/141123
-/
namespace OMA.S_mo_141123
noncomputable section
open MeasureTheory
def independentVersion (P : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (P.map Prod.fst).prod (P.map Prod.snd)
def obs (f g : ℝ → ℝ) (P : Measure (ℝ × ℝ)) := P.map (Prod.map f g)

theorem main : ∀ (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (f g : ℝ → ℝ),
    Measurable f → Measurable g →
    (P ≪ independentVersion P → obs f g P ≪ independentVersion (obs f g P)) ∧
    (independentVersion P ≪ P → independentVersion (obs f g P) ≪ obs f g P) ∧
    (∀ (u v : ℝ → ℝ), Measurable u → Measurable v →
      Function.LeftInverse u f → Function.LeftInverse v g →
      ((P ≪ independentVersion P ↔ obs f g P ≪ independentVersion (obs f g P)) ∧
      (independentVersion P ≪ P ↔ independentVersion (obs f g P) ≪ obs f g P))) := by
  sorry

end
end OMA.S_mo_141123
