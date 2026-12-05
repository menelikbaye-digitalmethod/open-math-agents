import Mathlib

/-!
# Discrete measures below an absolutely continuous measure in convex order avoid the boundary

Source: https://mathoverflow.net/questions/482853

Credit: Sudharsan Rajendiran

Setting of the post: `E ⊂ ℝ²` compact and convex, weights `p₁, …, pₙ > 0` with `∑ pᵢ = 1`,
a probability measure `ν` on `E` with a density, and for `X = (x₁, …, xₙ) ∈ Eⁿ` the discrete
measure `μ_X = ∑ pᵢ δ_{xᵢ}`. Let `Ω = {X ∈ Eⁿ : μ_X ⪯ ν}` (convex order). In the course of
the question the asker states the belief `Ω ∩ ∂(Eⁿ) = ∅` and asks how to prove it. We state
this claim. Since `∂(Eⁿ)` consists of the tuples with some coordinate on `∂E`, and every
coordinate already lies in `E`, the claim says that every `xᵢ` lies in the interior of `E`.

Formalization conventions.
* `ℝ²` is `EuclideanSpace ℝ (Fin 2)` with its Lebesgue measure `volume`; having a density
  means `ν ≪ volume`; `ν` is a probability measure with `ν Eᶜ = 0`.
* Convex order `μ_X ⪯ ν`: for every convex `φ : ℝ² → ℝ`,
  `∑ pᵢ φ(xᵢ) ≤ ∫ φ dν` (convex functions are continuous, hence bounded on the compact
  support `E`, so these integrals are finite).
-/

namespace OMA.S_mo_482853

open MeasureTheory

/-- The plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Convex order `μ_X ⪯ ν` for the discrete measure `μ_X = ∑ pᵢ δ_{xᵢ}`. -/
def ConvexOrderLE {n : ℕ} (p : Fin n → ℝ) (X : Fin n → Plane) (ν : Measure Plane) : Prop :=
  ∀ φ : Plane → ℝ, ConvexOn ℝ Set.univ φ → (∑ i, p i * φ (X i)) ≤ ∫ x, φ x ∂ν

theorem main :
    ∀ (E : Set Plane), IsCompact E → Convex ℝ E →
    ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    ∀ (ν : Measure Plane), IsProbabilityMeasure ν → ν Eᶜ = 0 → ν ≪ volume →
    ∀ X : Fin n → Plane, (∀ i, X i ∈ E) → ConvexOrderLE p X ν →
      ∀ i, X i ∈ interior E := by
  sorry

end OMA.S_mo_482853
