import Mathlib

/-!
# A circle symmetry that forces an isotropy-invariant holomorphic function to be constant

Source: https://mathoverflow.net/questions/265241
Credit: @harryxo

The third question asks for a symmetry condition forcing an isotropy-invariant holomorphic
function on a bounded homogeneous domain to be constant. The discussion asks specifically
whether the action by circle rotations about the marked point suffices.

Formalization notes:
* The domain is a bounded preconnected open subset `G` of `ℂⁿ`, with a marked point `z ∈ G`.
  Homogeneity means that biholomorphisms of `G` act transitively on `G`.
* A biholomorphism is represented by a map on the ambient space with a two-sided holomorphic
  inverse on `G`. Every preservation, inverse and differentiability condition is on `G`.
* Holomorphic scalar-valued functions are complex analytic at each point of `G`.
* The additional symmetry is that `z + a • (x - z)` preserves `G` for every complex `a` of
  norm one. Such rotations have inverses given by `a⁻¹` and fix `z`.
* The conclusion is constancy on `G`, with constant value `f z`.
-/

namespace OMA.S_mo_265241

open Set

abbrev Space (n : ℕ) := Fin n → ℂ

def IsBiholomorphism {n : ℕ} (G : Set (Space n)) (φ : Space n → Space n) : Prop :=
  MapsTo φ G G ∧ DifferentiableOn ℂ φ G ∧
    ∃ ψ : Space n → Space n, MapsTo ψ G G ∧ DifferentiableOn ℂ ψ G ∧
      (∀ x ∈ G, ψ (φ x) = x) ∧ (∀ x ∈ G, φ (ψ x) = x)

def rotation {n : ℕ} (z : Space n) (a : ℂ) (x : Space n) : Space n :=
  z + a • (x - z)

theorem main : ∀ (n : ℕ) (G : Set (Space n)) (z : Space n),
    IsOpen G → IsPreconnected G → Bornology.IsBounded G → z ∈ G →
    (∀ x ∈ G, ∀ y ∈ G, ∃ φ, IsBiholomorphism G φ ∧ φ x = y) →
    (∀ a : ℂ, ‖a‖ = 1 → MapsTo (rotation z a) G G) →
    ∀ f : Space n → ℂ, AnalyticOnNhd ℂ f G →
      (∀ φ, IsBiholomorphism G φ → φ z = z → ∀ x ∈ G, f (φ x) = f x) →
      ∀ x ∈ G, f x = f z := by
  sorry

end OMA.S_mo_265241
