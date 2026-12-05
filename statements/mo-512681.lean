import Mathlib

/-!
# Smooth approximations of a Jordan curve with a large inscribed square

Source: https://mathoverflow.net/questions/512681

The question uses the Fréchet distance between closed curves. Strict uniform
closeness after a homeomorphism of the parameter circle expresses this
tolerance, since the circle is compact. The curves carry no chosen orientation.

The square condition uses the diagonal characterization from the pinned
FormalConjectures.Wikipedia.InscribedSquare: equal diagonals with the same
midpoint give a rectangle, and equal consecutive sides give a square.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_512681

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ γ : Circle → Plane, Topology.IsEmbedding γ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ η : Circle → Plane, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ η ∧
          (∃ h : Circle ≃ₜ Circle, ∀ t, dist (γ t) (η (h t)) < ε) ∧
          ∃ a b c d : Plane,
            a ∈ Set.range η ∧ b ∈ Set.range η ∧ c ∈ Set.range η ∧ d ∈ Set.range η ∧
            a + c = b + d ∧ dist a c = dist b d ∧ dist a b = dist b c ∧
            2 * ε < dist a b := by
  sorry

end OMA.S_mo_512681
