import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Growth of a Nemytskii operator for an unbounded variable exponent

Source: Bogdan, https://mathoverflow.net/questions/475241 (CC BY-SA 4.0).
Question 3 asks if the pointwise growth estimate follows from the mapping property alone. Membership uses finiteness of the modular after a positive rescaling. The exceptional null set in the conclusion is independent of the scalar argument.
-/

namespace OMA.S_mo_475241

open MeasureTheory
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def belongs {n : ℕ} (μ : Measure (V n)) (p u : V n → ℝ) : Prop :=
  AEMeasurable u μ ∧ ∃ a : ℝ, 0 < a ∧
    (∫⁻ x, ENNReal.ofReal ((|u x| / a) ^ p x) ∂μ) < ⊤

theorem main : ∀ n : ℕ, 0 < n → ∀ Ω : Set (V n), IsOpen Ω → Bornology.IsBounded Ω →
    IsConnected Ω → ∀ p : V n → ℝ, ∀ f : V n → ℝ → ℝ,
    let μ := volume.restrict Ω
    let q := fun x => p x / (p x - 1)
    AEMeasurable p μ → (∀ᵐ x ∂μ, 1 < p x) →
    (∀ b : ℝ, 0 < μ {x | b < p x}) →
    (∀ᵐ x ∂μ, Continuous (f x)) → (∀ t, AEMeasurable (fun x => f x t) μ) →
    (∀ u, belongs μ p u → belongs μ q (fun x => f x (u x))) →
    ∃ g : V n → ℝ, belongs μ q g ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ g x + c * |t| ^ (p x - 1) := by
  sorry

end OMA.S_mo_475241
