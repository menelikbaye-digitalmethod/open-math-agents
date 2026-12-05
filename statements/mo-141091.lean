import Mathlib

/-!
# Degree of a function in `H^{1/2}(S¹,S¹)`
Source: https://mathoverflow.net/questions/141091

Use the angular circle of period `2π` and normalized Haar measure. We use the
Fourier realization of the periodic Sobolev spaces, with equivalent weight
`1 + |n|` in place of `√(1+n²)`. Negative-order elements are distributions
represented by their Fourier coefficients, not circle-valued pointwise maps.
With the Hermitian dual pairing the factor `1/(2π i)` in the unnormalized
integral becomes `1/i` in front of the pairing against `f`.
-/
namespace OMA.S_mo_141091

open MeasureTheory
noncomputable section

abbrev Circle := AddCircle (2 * Real.pi)
instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
abbrev haar : Measure Circle := AddCircle.haarAddCircle

def weight (n : ℤ) : ℝ := 1 + |(n : ℝ)|

def Hhalf (f : Circle → ℂ) : Prop :=
  MemLp f 2 haar ∧ Summable (fun n : ℤ => weight n * ‖fourierCoeff f n‖ ^ 2)

def HminusHalf (a : ℤ → ℂ) : Prop :=
  Summable (fun n : ℤ => ‖a n‖ ^ 2 / weight n)

def angularDerivative (f : Circle → ℂ) (n : ℤ) : ℂ :=
  Complex.I * (n : ℂ) * fourierCoeff f n

theorem main : ∀ f : Circle → ℂ, Hhalf f → (∀ᵐ x ∂haar, ‖f x‖ = 1) →
    ((fun x => (f x)⁻¹) =ᵐ[haar] (fun x => (starRingEnd ℂ) (f x))) ∧
    Hhalf (fun x => (f x)⁻¹) ∧
    (∀ᵐ x ∂haar, ‖(f x)⁻¹‖ = 1) ∧
    HminusHalf (angularDerivative f) ∧
    (∀ g : Circle → ℂ, Hhalf g →
      Summable (fun n : ℤ => ‖(starRingEnd ℂ) (fourierCoeff g n) * angularDerivative f n‖)) ∧
    ((∑' n : ℤ, (starRingEnd ℂ) (fourierCoeff f n) * angularDerivative f n) / Complex.I =
      ∑' n : ℤ, (n : ℂ) * (‖fourierCoeff f n‖ : ℂ) ^ 2) := by
  sorry

end
end OMA.S_mo_141091
