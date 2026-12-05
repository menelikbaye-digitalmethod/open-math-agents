import Mathlib

/-!
# Preserving irreducibility of real unitary representations under complexification

Source: https://mathoverflow.net/questions/203584

Consider a unitary (orthogonal) real representation `ρ : G →* (H ≃ₗᵢ[ℝ] H)` on
a real Hilbert space `H`. Taking the complexification `H_ℂ := ℂ ⊗_ℝ H`
(modeled as `H × H` with `i • (x, y) = (-y, x)`), `ρ` extends naturally to a
complex unitary representation `ρ_ℂ` on `H_ℂ`.

Assuming `ρ` is (topologically) irreducible, `ρ_ℂ` remains (topologically)
irreducible if and only if every bounded `G`-equivariant `ℝ`-linear operator
`T : H →L[ℝ] H` is a real scalar multiple of the identity.
-/

namespace OMA.S_mo_203584

/-- For an irreducible orthogonal representation `ρ` on a real Hilbert space
`H`, the complexified representation on `H × H` (with `i • (x, y) = (-y, x)`)
is irreducible if and only if the commutant of `ρ` in `H →L[ℝ] H` consists
only of real scalar multiples of the identity. -/
theorem main :
    ∀ {G H : Type*} [Group G]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ρ : G →* (H ≃ₗᵢ[ℝ] H)),
      (∀ W : Submodule ℝ H, IsClosed (W : Set H) →
        (∀ g : G, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
      ((∀ W : Submodule ℝ (H × H), IsClosed (W : Set (H × H)) →
        (∀ p ∈ W, (-p.2, p.1) ∈ W) →
        (∀ g : G, ∀ p ∈ W, (ρ g p.1, ρ g p.2) ∈ W) →
        W = ⊥ ∨ W = ⊤) ↔
       (∀ T : H →L[ℝ] H, (∀ g : G, ∀ x : H, T (ρ g x) = ρ g (T x)) →
         ∃ c : ℝ, T = c • ContinuousLinearMap.id ℝ H)) := by
  sorry

end OMA.S_mo_203584
