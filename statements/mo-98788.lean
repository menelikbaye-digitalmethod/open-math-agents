import Mathlib

/-!
# Stationary expectations under a linear Markov perturbation

Source: Jeremy Voltz, https://mathoverflow.net/questions/98788 (CC BY-SA 3.0).
Formalization: @thomasharvey94.

References: P. Schweitzer, Perturbation theory and finite Markov chains (1968);
B. Heidergott and A. Hordijk, Taylor series expansions for stationary Markov
chains (2003), https://research.vu.nl/files/1907622/taylorseriesexpansions.pdf.
The result uses the usual supremum norm on all bounded measurable observables
on an arbitrary state space. The centered operator is required to have 1 in
its resolvent. The output gives the stationary expectation and every Taylor
coefficient for a bounded affine perturbation.
-/

namespace OMA.S_mo_98788
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Real bounded measurable observables with the actual sup norm. -/
def observableSpace (S : Type*) [MeasurableSpace S] : Submodule ℝ (lp (fun _ : S => ℝ) ∞) where
  carrier := {f | Measurable (fun x => f x)}
  zero_mem' := measurable_const
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun _ _ hf => measurable_const.smul hf

abbrev Observables (S : Type*) [MeasurableSpace S] := ↥(observableSpace S)

variable {S : Type*} [MeasurableSpace S]

def value (f : Observables S) (x : S) : ℝ := f.1 x

theorem main : ∀ {S : Type*} [MeasurableSpace S]
    (P Q R : Observables S →L[ℝ] Observables S) (μ : ℝ → ProbabilityMeasure S)
    (hR : ∀ g x, value (R g) x = ∫ y, value g y ∂(μ 0 : Measure S))
    (hgap : (1:ℝ) ∉ spectrum ℝ (P-R))
    (hstat : ∀ᶠ z in 𝓝 (0:ℝ), ∀ g : Observables S,
      (∫ x, value ((P+z • Q) g) x ∂(μ z : Measure S))=∫ x, value g x ∂(μ z : Measure S)),
    let D := Q * Ring.inverse (1-P+R)
    ∀ g : Observables S, AnalyticAt ℝ (fun z => ∫ x, value g x ∂(μ z : Measure S)) 0 ∧
      ∀ᶠ z in 𝓝 (0:ℝ),
        HasSum (fun n : ℕ => z^n*(∫ x, value ((D^n) g) x ∂(μ 0 : Measure S)))
          (∫ x, value g x ∂(μ z : Measure S)) := by
  sorry

end OMA.S_mo_98788
