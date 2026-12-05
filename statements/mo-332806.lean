import Mathlib

/-!
# Defining weak solutions to infinitely many SDEs on the same probability space
Source: https://mathoverflow.net/questions/332806

Use one coordinate for each cut-off equation's entire filtered probability
space. The measurable path record may include the solution, noises and both
sides of the equation together. Its joint law is unchanged. Each coordinate
also has its original filtration pulled back, so every observable measurable
at a given time stays measurable at that time. No convergence across cutoffs
is asserted.
-/
namespace OMA.S_mo_332806
open MeasureTheory

theorem main : ∀ {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : ∀ n, Filtration ℝ (m n))
    {Path : ℕ → Type*} [∀ n, MeasurableSpace (Path n)]
    (record : ∀ n, Ω n → Path n) (_ : ∀ n, Measurable (record n)),
    ∃ P : Measure (∀ n, Ω n), IsProbabilityMeasure P ∧
      ∀ n, let proj := fun ω : (∀ k, Ω k) => ω n
           MeasurePreserving proj P (μ n) ∧
           P.map (record n ∘ proj) = (μ n).map (record n) ∧
           ∃ G : Filtration ℝ (inferInstance : MeasurableSpace (∀ k, Ω k)),
             ∀ t, G t = (F n t).comap proj := by sorry

end OMA.S_mo_332806
