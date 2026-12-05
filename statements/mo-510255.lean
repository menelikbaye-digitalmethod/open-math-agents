import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Measures on LCA group with very small norm

Source: https://mathoverflow.net/questions/510255

The theorem states the two proposed affirmative answers for arbitrary locally compact
Hausdorff abelian groups. Finite regular complex Borel measures are complex vector measures
whose total variation is finite and regular. The dual consists of continuous circle-valued
characters with the compact-open topology.

The first question asks whether a convolution-idempotent measure has total variation norm
one exactly when its Fourier–Stieltjes transform is the indicator of an open coset.
Idempotence is expressed by testing the convolution identity on compactly supported
continuous functions.

The second question asks whether the Fourier transform of the Fourier–Stieltjes transform
always has an L¹ representative with norm equal to the measure's total variation norm.
In the Fourier inversion convention of the question, if the representative is
`h(x) = hat f(-x)`, this means that the Haar Fourier transform of `h` recovers `f`.
Reflection preserves the Haar L¹ norm. This formulation also covers Fourier inversion
when the second transform is interpreted in a generalized sense.
-/

namespace OMA.S_mo_510255

open MeasureTheory Set
open scoped Topology

universe u

/-- The Pontryagin dual as a subgroup of the continuous maps into the circle. -/
def dualSubgroup (G : Type u) [Add G] [TopologicalSpace G] : Subgroup C(G, Circle) where
  carrier := {χ | ∀ x y, χ (x + y) = χ x * χ y}
  one_mem' := by simp
  mul_mem' := by
    intro χ ψ hχ hψ x y
    change χ (x + y) * ψ (x + y) = (χ x * ψ x) * (χ y * ψ y)
    rw [hχ x y, hψ x y]
    ac_rfl
  inv_mem' := by
    intro χ hχ x y
    change (χ (x + y))⁻¹ = (χ x)⁻¹ * (χ y)⁻¹
    rw [hχ x y, mul_inv]

/-- The type of continuous characters of `G`. -/
abbrev Dual (G : Type u) [Add G] [TopologicalSpace G] := ↥(dualSubgroup G)

section

variable {G : Type u} [Add G] [TopologicalSpace G] [MeasurableSpace G]

/-- Complex integration with the multiplication pairing. -/
noncomputable def complexIntegral (μ : ComplexMeasure G) (f : G → ℂ) : ℂ :=
  μ.integral f (ContinuousLinearMap.mul ℝ ℂ)

/-- The conjugate of the character, written using inversion on the circle. -/
noncomputable def fourierKernel (χ : Dual G) (x : G) : ℂ := ((χ.val x)⁻¹ : Circle)

/-- The Fourier–Stieltjes transform. -/
noncomputable def fourierStieltjes (μ : ComplexMeasure G) (χ : Dual G) : ℂ :=
  complexIntegral μ (fourierKernel χ)

/-- Convolution idempotence, expressed against continuous compactly supported test functions. -/
def ConvolutionIdempotent (μ : ComplexMeasure G) : Prop :=
  ∀ φ : C(G, ℂ), HasCompactSupport φ →
    complexIntegral μ (fun x => complexIntegral μ (fun y => φ (x + y))) =
      complexIntegral μ φ

/-- Total variation norm of a finite complex measure. -/
noncomputable def variationNorm (μ : ComplexMeasure G) : ℝ := (μ.variation univ).toReal

open scoped Classical in
/-- The transform equals the indicator of an open coset of the dual. -/
def IsOpenCosetIndicator (f : Dual G → ℂ) : Prop :=
  ∃ (H : Subgroup (Dual G)) (ψ : Dual G), IsOpen (H : Set (Dual G)) ∧
    ∀ χ, f χ = if ψ⁻¹ * χ ∈ H then 1 else 0

/-- After reflection, the second transform has an integrable representative of the stated norm. -/
def HasSecondTransformOfEqualNorm (m : Measure G) (μ : ComplexMeasure G) : Prop :=
  ∃ h : G → ℂ, Integrable h m ∧
    (∀ χ, (∫ x, fourierKernel χ x * h x ∂m) = fourierStieltjes μ χ) ∧
    (∫ x, ‖h x‖ ∂m) = variationNorm μ

end

/-- Both proposed affirmative answers for bounded regular complex measures on LCA groups. -/
theorem main :
    ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
      (∀ μ : ComplexMeasure G, IsFiniteMeasure μ.variation → μ.variation.Regular →
        ConvolutionIdempotent μ →
        (variationNorm μ = 1 ↔ IsOpenCosetIndicator (fourierStieltjes μ))) ∧
      (∀ m : Measure G, m.IsAddHaarMeasure → m.Regular →
        ∀ μ : ComplexMeasure G, IsFiniteMeasure μ.variation → μ.variation.Regular →
          HasSecondTransformOfEqualNorm m μ) := by
  sorry

end OMA.S_mo_510255
