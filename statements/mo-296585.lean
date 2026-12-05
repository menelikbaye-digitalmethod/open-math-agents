import Mathlib

/-!
# Enveloping a Jordan curve with a trace of another one

For each parameter, translate the first curve so that its point at that parameter meets
the corresponding point of the second curve. If that point is their only intersection
for every parameter, must both curves bound convex bodies with parallel supporting lines
at corresponding points?

Adapted from [erz's MathOverflow question](https://mathoverflow.net/q/296585)
under [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/).
Lean formalization: @ANaka.
-/

namespace OMA.S_mo_296585

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A planar convex body is a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The level line of a nonzero functional through `x` supports `K` when `K`
contains `x` and lies on one side of that line. -/
def SupportsAt (ℓ : Plane →ₗ[ℝ] ℝ) (K : Set Plane) (x : Plane) : Prop :=
  x ∈ K ∧ ((∀ y ∈ K, ℓ y ≤ ℓ x) ∨ (∀ y ∈ K, ℓ x ≤ ℓ y))

theorem main :
    ∀ γ δ : Circle → Plane, Topology.IsEmbedding γ → Topology.IsEmbedding δ →
      (∀ s : Circle, Set.range (fun t => γ t - γ s + δ s) ∩ Set.range δ = {δ s}) →
      ∃ G D : Set Plane, IsConvexBody G ∧ IsConvexBody D ∧
        Set.range γ = frontier G ∧ Set.range δ = frontier D ∧
        ∀ s : Circle, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
          SupportsAt ℓ G (γ s) ∧ SupportsAt ℓ D (δ s) := by
  sorry

end OMA.S_mo_296585
