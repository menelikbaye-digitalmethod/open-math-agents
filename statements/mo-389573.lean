import Mathlib
/-! # Definition of a continuous Gabor frame
Source: https://mathoverflow.net/questions/389573

The clarification is stated for an arbitrary complex Hilbert space H and parameter
space Z (in particular H = L²(G) and Z = Δ). The orbit v z = π(z)g is
H-valued, not operator-valued. Weak measurability means measurability after
applying every continuous linear functional; equivalently all its inner-product
coefficients are measurable. For a continuous orbit this is automatic. The
frame-bound integrand is an ordinary measurable nonnegative scalar function.
The final identity describes weak interpretation of the associated vector
integral whenever that vector integral is Bochner integrable.
-/
namespace OMA.S_mo_389573
open MeasureTheory
theorem main :
 ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (Z : Type*) [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
 (μ : Measure Z) (v : Z → H),
 ((∀ ℓ : H →L[ℂ] ℂ, Measurable (fun z => ℓ (v z))) ↔
   (∀ f : H, Measurable (fun z => inner ℂ f (v z)))) ∧
 (Continuous v → (∀ ℓ : H →L[ℂ] ℂ, Measurable (fun z => ℓ (v z)))) ∧
 ((∀ f : H, Measurable (fun z => inner ℂ f (v z))) →
   ∀ f : H, Measurable (fun z => ‖inner ℂ f (v z)‖ ^ 2)) ∧
 (∀ f : H, Integrable (fun z => (inner ℂ (v z) f) • v z) μ →
   inner ℂ f (∫ z, (inner ℂ (v z) f) • v z ∂μ) =
   ∫ z, ((‖inner ℂ f (v z)‖ ^ 2 : ℝ) : ℂ) ∂μ) := by sorry
end OMA.S_mo_389573
