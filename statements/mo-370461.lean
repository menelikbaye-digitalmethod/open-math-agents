import Mathlib

/-!
# Surjectivity of strong W^{1,2} limits of orientation-preserving C^1 bijections

Source: https://mathoverflow.net/questions/370461

Let `Ω₁, Ω₂ ⊆ ℝ²` be open, connected, bounded domains with non-empty `C¹` boundaries.
Let `f_n : closure Ω₁ → closure Ω₂` be `C¹` bijections with `det(df_n) > 0` on `Ω₁`,
converging strongly in `W^{1,2}(Ω₁)` to a `C¹` map `f : closure Ω₁ → closure Ω₂`.
Then `f` must be surjective onto `closure Ω₂`.

## Encoding

* `ℝ²` is `EuclideanSpace ℝ (Fin 2)`.
* A bounded open set `Ω` has a `C¹` boundary (`HasC1Boundary Ω`) if every point `x ∈ frontier Ω`
  has an open neighborhood `U` and a `C¹` defining function `ρ : E → ℝ` on `U` with
  `fderiv ℝ ρ x ≠ 0` and `U ∩ Ω = {y ∈ U | ρ y < 0}`.
* Maps `g` being `C¹` on `closure Ω₁` is formalized as `∀ x ∈ closure Ω₁, ContDiffAt ℝ 1 g x`.
* Strong convergence `f_n → f` in `W^{1,2}(Ω₁)` is formalized by `L²(Ω₁)` convergence of both
  `f_n - f` and `fderiv ℝ (f_n) - fderiv ℝ f`.
-/

namespace OMA.S_mo_370461

section

open MeasureTheory Set Filter
open scoped Topology

/-- A subset `Ω` of `ℝ²` has a `C¹` boundary if every boundary point admits a local `C¹`
defining function with non-vanishing derivative. -/
def HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ x ∈ U ∧
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ 1 ρ U ∧ fderiv ℝ ρ x ≠ 0 ∧ U ∩ Ω = {y ∈ U | ρ y < 0}

/-- A `C¹` map `f : closure Ω₁ → closure Ω₂` that is the strong `W^{1,2}(Ω₁)` limit of
orientation-preserving `C¹` bijections `f_n : closure Ω₁ → closure Ω₂` is surjective onto
`closure Ω₂`. -/
theorem main :
    ∀ (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen Ω₁ → IsOpen Ω₂ →
      IsConnected Ω₁ → IsConnected Ω₂ →
      Bornology.IsBounded Ω₁ → Bornology.IsBounded Ω₂ →
      (frontier Ω₁).Nonempty → (frontier Ω₂).Nonempty →
      HasC1Boundary Ω₁ → HasC1Boundary Ω₂ →
      ∀ (f_n : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        (∀ n, ∀ x ∈ closure Ω₁, ContDiffAt ℝ 1 (f_n n) x) →
        (∀ n, BijOn (f_n n) (closure Ω₁) (closure Ω₂)) →
        (∀ n, ∀ x ∈ Ω₁, 0 < (fderiv ℝ (f_n n) x).det) →
        (∀ x ∈ closure Ω₁, ContDiffAt ℝ 1 f x) →
        MapsTo f (closure Ω₁) (closure Ω₂) →
        Tendsto (fun n => ∫ x in Ω₁, ‖f_n n x - f x‖ ^ 2) atTop (𝓝 0) →
        Tendsto (fun n => ∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) atTop (𝓝 0) →
        SurjOn f (closure Ω₁) (closure Ω₂) := by
  sorry

end

end OMA.S_mo_370461
