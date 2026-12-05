import Mathlib

/-! # Fundamental theorem of calculus for iterated stochastic integrals
Source: https://mathoverflow.net/questions/163735

This answers the request for a bound in terms of the integration interval:
if |A| ≤ M, the second moment of the double integral is at most M⁴ h².
In particular its L² size is O(h); Chebyshev then gives convergence in
probability. No extra h³ rate is asserted from boundedness alone.

The stochastic integration interface is abstract: I a b F denotes the Itô
integral of F on [a,b], Adm denotes admissibility, and the isometry is an
explicit hypothesis. Thus the bound holds for every realization of Itô
integration, without requiring a construction of Brownian stochastic
integration in Mathlib. The remaining hypotheses record the integrability
conditions used in the two applications of the isometry. -/
namespace OMA.S_mo_163735
open MeasureTheory

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (I : ℝ → ℝ → (ℝ → Ω → ℝ) → Ω → ℝ)
    (Adm : ℝ → ℝ → (ℝ → Ω → ℝ) → Prop),
    (∀ a b F, a ≤ b → Adm a b F →
      (∫ ω, (I a b F ω)^2 ∂P) = ∫ t in a..b, ∫ ω, (F t ω)^2 ∂P) →
    ∀ (h M : ℝ) (A : ℝ → Ω → ℝ), 0 ≤ h → (∀ ω, A 0 ω = 0) →
    (∀ t ω, |A t ω| ≤ M) →
    (∀ t ∈ Set.Icc (-h) 0, Adm (-h) t A) →
    Adm (-h) 0 (fun t ω => I (-h) t A ω * A t ω) →
    (∀ t ∈ Set.Icc (-h) 0, Integrable (fun ω => (I (-h) t A ω)^2) P) →
    (∀ t ∈ Set.Icc (-h) 0, AEStronglyMeasurable
      (fun ω => (I (-h) t A ω * A t ω)^2) P) →
    (∀ t ∈ Set.Icc (-h) 0,
      IntervalIntegrable (fun s => ∫ ω, (A s ω)^2 ∂P) volume (-h) t) →
    IntervalIntegrable (fun t => ∫ ω, (I (-h) t A ω * A t ω)^2 ∂P) volume (-h) 0 →
    (∫ ω, (I (-h) 0 (fun t ω => I (-h) t A ω * A t ω) ω)^2 ∂P) ≤ M^4 * h^2 := by sorry
end OMA.S_mo_163735
