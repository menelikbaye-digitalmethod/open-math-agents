import Mathlib

/-!
# Likelihood ratios for finite path proposals and simulated paths

Source: https://mathoverflow.net/questions/132316

A proposal may use a different kernel at each step and may depend on the
whole history. The likelihood ratio is the product of the initial ratio and
the one-step ratios. For transition densities relative to a common measure,
a one-step ratio is the target density divided by the proposal density on
the appropriate support. When a noise proposal is pushed through a possibly
many-to-one simulator, the path likelihood ratio pulled back to noise space
is the conditional expectation of the noise ratio given the simulated path.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace OMA.S_mo_132316

noncomputable section

abbrev History (E : Type*) : ℕ → Type _
  | 0 => E
  | n+1 => History E n × E

instance historyMeasurable {E : Type*} [m : MeasurableSpace E] : (n : ℕ) → MeasurableSpace (History E n)
  | 0 => m
  | n+1 => @Prod.instMeasurableSpace (History E n) E (historyMeasurable (E := E) n) m

def pathLaw {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (K : ∀ n, Kernel (History E n) E) : (n : ℕ) → Measure (History E n)
  | 0 => μ
  | n+1 => Measure.compProd (pathLaw μ K n) (K n)

def pathWeight {E : Type*} (w₀ : E → ℝ≥0∞) (w : ∀ n, History E n → E → ℝ≥0∞) :
    (n : ℕ) → History E n → ℝ≥0∞
  | 0 => w₀
  | n+1 => fun xy => pathWeight w₀ w n xy.1 * w n xy.1 xy.2

theorem main :
    (∀ (E : Type*) [MeasurableSpace E] (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (P Q : ∀ n, Kernel (History E n) E) [∀ n, IsMarkovKernel (P n)] [∀ n, IsMarkovKernel (Q n)]
      (w₀ : E → ℝ≥0∞) (w : ∀ n, History E n → E → ℝ≥0∞),
      Measurable w₀ → (∀ n, Measurable fun xy : History E n × E => w n xy.1 xy.2) →
      μ = ν.withDensity w₀ → (∀ n h, P n h = (Q n h).withDensity (w n h)) →
      ∀ n, pathLaw μ P n = (pathLaw ν Q n).withDensity (pathWeight w₀ w n) ∧
        (pathLaw μ P n).rnDeriv (pathLaw ν Q n) =ᵐ[pathLaw ν Q n] pathWeight w₀ w n) ∧
    (∀ (E : Type*) [MeasurableSpace E] (ρ : Measure E) (p q : E → ℝ≥0∞),
      Measurable p → Measurable q → (∀ x, q x = 0 → p x = 0) → (∀ x, q x ≠ ∞) →
      (ρ.withDensity q).withDensity (fun x => p x / q x) = ρ.withDensity p) ∧
    (∀ (A B : Type*) [MeasurableSpace A] [mB : MeasurableSpace B]
      (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (R : A → B) (w : A → ℝ≥0∞), Measurable R → Measurable w → μ = ν.withDensity w →
      μ.map R = (ν.map R).withDensity ((μ.map R).rnDeriv (ν.map R)) ∧
      (fun x => (μ.map R).rnDeriv (ν.map R) (R x)) =ᵐ[ν] ν⁻[w | mB.comap R]) := by
  sorry

end
end OMA.S_mo_132316
