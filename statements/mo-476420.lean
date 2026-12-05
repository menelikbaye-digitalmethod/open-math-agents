import Mathlib

/-!
# Equicontinuous convolution families and uniformly continuous set masses

Source: user124759, https://mathoverflow.net/questions/476420 (CC BY-SA 4.0).
The author clarifies that a bounded function denotes a representative.
The theorem tests all bounded Borel representatives and considers positive
finite measures with uniformly bounded total mass, as in the source example.
Equicontinuity has its ordinary pointwise meaning. The test at the origin uses
each Borel set separately and is uniform in the index of the measure.
The necessity of absolute continuity for one measure is classical, e.g.
R. E. Edwards, Translates of L∞ functions and of bounded measures, Theorem 2(a),
and Kusuoka and Marinelli, On smoothing properties of transition semigroups
associated to a class of SDEs with jumps, Proposition 3.22.
Formalization: @thomasharvey94.
-/

namespace OMA.S_mo_476420
open MeasureTheory Set
abbrev E (n:ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def convolution {n:ℕ} (μ:Measure (E n)) (f:E n→ℝ) (x:E n) :=
  ∫ z, f (x-z) ∂μ
noncomputable def translatedMass {n:ℕ} (μ:Measure (E n)) (A:Set (E n)) (x:E n) :=
  μ.real ((fun z=>x-z) ⁻¹' A)
def BoundedBorelTests {n:ℕ} {ι:Type*} (μ:ι→Measure (E n)) : Prop :=
  ∀ f:E n→ℝ, Measurable f → (∃ B:ℝ,∀ x, |f x| ≤ B) →
    Equicontinuous (fun i=>convolution (μ i) f)
def SetTests {n:ℕ} {ι:Type*} (μ:ι→Measure (E n)) : Prop :=
  ∀ A:Set (E n), MeasurableSet A → EquicontinuousAt (fun i=>translatedMass (μ i) A) 0

theorem main : ∀ (n:ℕ) {ι:Type*} (μ:ι→Measure (E n)) [∀ i, IsFiniteMeasure (μ i)]
    {M:ℝ}, 0 ≤ M → (∀ i, (μ i).real univ ≤ M) →
    (BoundedBorelTests μ ↔ SetTests μ) ∧ (SetTests μ → ∀ i, μ i ≪ volume) := by
  sorry

end OMA.S_mo_476420
