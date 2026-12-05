import Mathlib

/-! # Kazhdan Property T of semisimple Lie groups
https://mathoverflow.net/questions/358123
-/
namespace OMA.S_mo_358123
open scoped ComplexConjugate
open MeasureTheory
abbrev G₂ := ZMod 2
/-- For the discrete Gelfand pair `(ZMod 2, {0})`, finite complex measures form
the commutative additive group algebra. The integrated trivial unitary
representation acts by scalars on the complex line. -/
noncomputable def integrated₂ := AddMonoidAlgebra.lift ℂ ℂ G₂ (1 : Multiplicative G₂ →* ℂ)
/-- Spherical identity for the identity subgroup, and positivity of the
full two-point kernel (the two-point group exhausts the underlying set). -/
def Sph₂ (f : G₂ → ℂ) : Prop :=
  (f 0 = 1 ∧ ∀ x y, f (x+y) = f x * f y) ∧
  ∀ a b : ℂ, 0 ≤ (conj a * a * f 0 + conj a * b * f 1 + conj b * a * f 1 + conj b * b * f 0).re
/-- Continuous normalized positive-definite spherical functions, using the
normalized Haar probability `κ` on the compact subgroup `K` for the product
formula. The theorem below works even for any subgroup probability `κ`.
The Hermitian condition and nonnegativity express kernel positivity. -/
def SphericalPD {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (K : Subgroup G) (κ : Measure K) (f : G → ℂ) : Prop :=
  Continuous f ∧ f 1 = 1 ∧
  (∀ x : G, ∀ k l : K, f ((k : G) * x * (l : G)) = f x) ∧
  (∀ x y : G, (∫ k : K, f (x * (k : G) * y) ∂κ) = f x * f y) ∧
  (∀ x : G, f x⁻¹ = conj (f x)) ∧
  ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * f ((g i)⁻¹ * g j)).re
/-- Evaluation of a spherical function on a probability measure is integration. -/
noncomputable def pairing {G : Type*} [MeasurableSpace G] (f : G → ℂ)
    (μ : Measure G) : ℂ := ∫ x, f x ∂μ
/-- The unrestricted spectrum identification is false. The probability-measure
inequality is nevertheless valid: the stated supremum is exactly one. -/
theorem main :
    (integrated₂.range = ⊤ ∧ ¬ Nonempty ((ℂ →ₐ[ℂ] ℂ) ≃ {f // Sph₂ f})) ∧
    (∀ {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (K : Subgroup G) (κ : Measure K) [IsProbabilityMeasure κ]
        (μ : Measure G) [IsProbabilityMeasure μ]
        (τ : G →* (H ≃ₗᵢ[ℂ] H)) (T : H →L[ℂ] H),
      (∀ v : H, T v = ∫ x, τ x v ∂μ) →
      let s := {r : ℝ | ∃ f : G → ℂ, SphericalPD K κ f ∧ r = ‖pairing f μ‖}
      sSup s = 1 ∧ ‖T‖ ≤ sSup s) := by sorry
end OMA.S_mo_358123
