import Mathlib

/-!
# Moment and mean convergence conditions for maximum likelihood estimators

Source: https://mathoverflow.net/questions/249832/regularity-conditions-for-l1-convergence-of-maximum-likelihood-estimators
Credit: @romechenko
-/

namespace OMA.S_mo_249832

open Filter MeasureTheory
open scoped BigOperators Topology

abbrev Parameter (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Estimator (d : ℕ) (S : Type*) := (n : ℕ) → (Fin n → S) → Parameter d

noncomputable def modelLaw {S : Type*} [MeasurableSpace S] {d : ℕ}
    (base : Measure S) (f : Parameter d → S → ℝ) (θ : Parameter d) : Measure S :=
  base.withDensity fun x => ENNReal.ofReal (f θ x)

noncomputable def sampleLaw {S : Type*} [MeasurableSpace S] (P : Measure S)
    (n : ℕ) : Measure (Fin n → S) :=
  Measure.pi fun _ => P

/-- For positive densities maximizing the log likelihood is equivalent to maximizing
the likelihood. The estimator is measurable in the observation vector. -/
def IsMLE {S : Type*} [MeasurableSpace S] {d : ℕ} (Θ : Set (Parameter d))
    (f : Parameter d → S → ℝ) (est : Estimator d S) : Prop :=
  ∀ n : ℕ, 0 < n → Measurable (est n) ∧
    ∀ xs : Fin n → S, est n xs ∈ Θ ∧ ∀ η ∈ Θ,
      (∑ i, Real.log (f η (xs i))) ≤ ∑ i, Real.log (f (est n xs) (xs i))

noncomputable def meanError {S : Type*} [MeasurableSpace S] {d : ℕ} (P : Measure S)
    (θ : Parameter d) (est : Estimator d S) (n : ℕ) : ℝ :=
  ∫ xs, ‖est n xs - θ‖ ∂(sampleLaw P n)

/--
A bounded parameter set gives all positive moments and upgrades consistency
in probability to convergence in mean. On the whole parameter space, uniform
strong concavity transfers moments of the score to the MLE. A centered score
with finite second moment also gives a bound of order n^(-1/2) on mean error.
-/
theorem main :
    ∀ (d : ℕ) {S : Type*} [MeasurableSpace S] (base : Measure S)
      (f : Parameter d → S → ℝ) (θ : Parameter d),
    (∀ η x, 0 < f η x) → (∀ η, Measurable (f η)) →
    (∀ η, IsProbabilityMeasure (modelLaw base f η)) →
    let P := modelLaw base f θ
    (∀ (Θ : Set (Parameter d)) (est : Estimator d S),
      θ ∈ Θ → Bornology.IsBounded Θ → IsMLE Θ f est →
      (∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 < p →
        Integrable (fun xs => ‖est n xs‖ ^ p) (sampleLaw P n)) ∧
      ((∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        sampleLaw P n {xs | ε ≤ ‖est n xs - θ‖}) atTop (𝓝 0)) →
        Tendsto (meanError P θ est) atTop (𝓝 0))) ∧
    (∀ (κ : ℝ) (score : Parameter d → S → Parameter d),
      0 < κ → (∀ x, StrongConcaveOn Set.univ κ (fun η => Real.log (f η x))) →
      (∀ η x, HasGradientAt (fun u => Real.log (f u x)) (score η x) η) →
      Measurable (score θ) →
      (∃ est : Estimator d S, IsMLE Set.univ f est) ∧
      ∀ est : Estimator d S, IsMLE Set.univ f est →
        (∀ p : ℝ, 1 ≤ p → Integrable (fun x => ‖score θ x‖ ^ p) P →
          ∀ n : ℕ, 0 < n →
            Integrable (fun xs => ‖est n xs‖ ^ p) (sampleLaw P n) ∧
            (∫ xs, ‖est n xs - θ‖ ^ p ∂(sampleLaw P n)) ≤
              (∫ x, ‖score θ x‖ ^ p ∂P) / κ ^ p) ∧
        (Integrable (fun x => ‖score θ x‖ ^ (2 : ℕ)) P →
          (∫ x, score θ x ∂P) = 0 →
          (∀ n : ℕ, 0 < n →
            meanError P θ est n ≤ Real.sqrt ((∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / n) / κ) ∧
          Tendsto (meanError P θ est) atTop (𝓝 0))) := by
  sorry

end OMA.S_mo_249832
