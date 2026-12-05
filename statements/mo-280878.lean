import Mathlib

/-!
# What classifies involutive automorphisms on finite groups? What classifies involutions on finite based rings?

Source: https://mathoverflow.net/questions/280878
Credit: @bry789123-star

The post defines an involutive automorphism of a finite group `G` as an automorphism `i`
with `i^2 = 1`, and observes: whenever `h = i(h)^{-1}`, the map `j(g) = h^{-1} i(g) h` is
again an involutive automorphism. That observation is stated here. The post's actual
questions (classification of involutive automorphisms, torsor structure, fusion rings)
are not what is stated.
-/

namespace OMA.S_mo_280878

theorem main : ∀ (G : Type) [Group G] [Finite G] (i : G ≃* G),
    (∀ g, i (i g) = g) → ∀ h : G, h = (i h)⁻¹ →
      ∃ j : G ≃* G, (∀ g, j g = h⁻¹ * i g * h) ∧ ∀ g, j (j g) = g := by
  sorry

end OMA.S_mo_280878
