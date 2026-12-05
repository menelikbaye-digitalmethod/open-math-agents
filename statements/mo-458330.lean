import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Can we interchange the spatial integral and time derivative when the squared L² norm is absolutely continuous?

Source: https://mathoverflow.net/questions/458330

The circle is `ℝ / (2πℤ)` with arclength measure. Time is the nonnegative
half-line with restricted Lebesgue measure. Functions are extended to all
real times for the calculus API.

The Bochner curves `w` and `u` represent the same spatial function `f` almost
everywhere in time and space, in Lᵖ and Lᵖ' respectively. The one-dimensional
Bochner Sobolev condition uses its integral characterization.
Here `u` and its weak derivative `v` belong to Lᑫ' in time, and `u` agrees almost
everywhere with a constant plus the indefinite Bochner integral of `v`.
The squared L² norm is the integral of the square, with finite L² norm
at every nonnegative time. Absolute continuity uses the ε–δ definition
on the half-line.
-/

namespace OMA.S_mo_458330

open MeasureTheory Set
open scoped ENNReal Interval

abbrev SpaceCircle := AddCircle (2 * Real.pi)
instance spaceCirclePeriodPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable abbrev timeMeasure : Measure ℝ := volume.restrict (Ici 0)

noncomputable abbrev SpatialLp (p : ℝ) := Lp ℝ (ENNReal.ofReal p) (volume : Measure SpaceCircle)

noncomputable def energy (f : ℝ → SpaceCircle → ℝ) (t : ℝ) : ℝ :=
  ∫ x, f t x ^ 2

def AbsolutelyContinuousOnHalfLine (e : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (I : ℕ → ℝ × ℝ),
    (∀ i ∈ Finset.range n, 0 ≤ (I i).1 ∧ 0 ≤ (I i).2) →
    Set.PairwiseDisjoint (Finset.range n) (fun i ↦ uIoc (I i).1 (I i).2) →
    (∑ i ∈ Finset.range n, dist (I i).1 (I i).2) < δ →
    (∑ i ∈ Finset.range n, dist (e (I i).1) (e (I i).2)) < ε

def BochnerWeakDerivative (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u v : ℝ → SpatialLp p) : Prop :=
  ∃ c : SpatialLp p, u =ᵐ[timeMeasure] fun t ↦ c + ∫ s in 0..t, v s

theorem main :
    ∀ (p p' q q' : ℝ) (hp : 2 < p) (hp' : 1 < p'),
      p' < 2 → p⁻¹ + p'⁻¹ = 1 → 1 < q → 1 < q' → 1 < q⁻¹ + q'⁻¹ →
      letI : Fact (1 ≤ ENNReal.ofReal p) :=
        ⟨by simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)⟩
      letI : Fact (1 ≤ ENNReal.ofReal p') :=
        ⟨by simpa using ENNReal.ofReal_le_ofReal hp'.le⟩
      ∀ (f : ℝ → SpaceCircle → ℝ) (w : ℝ → SpatialLp p) (u v : ℝ → SpatialLp p'),
        (∀ᵐ t ∂timeMeasure, f t =ᵐ[volume] w t) →
        (∀ᵐ t ∂timeMeasure, f t =ᵐ[volume] u t) →
        MemLp w (ENNReal.ofReal q) timeMeasure →
        MemLp u (ENNReal.ofReal q') timeMeasure →
        MemLp v (ENNReal.ofReal q') timeMeasure →
        BochnerWeakDerivative p' u v →
        (∀ t ≥ 0, MemLp (f t) 2 volume) →
        AbsolutelyContinuousOnHalfLine (energy f) →
        ∀ᵐ t ∂timeMeasure,
          HasDerivAt (energy f) (2 * ∫ x, f t x * v t x) t := by sorry

end OMA.S_mo_458330
