import Mathlib

/-!
# First adjoint cohomology space of simple Lie algebras

Source: https://mathoverflow.net/questions/332593
Credit: @bry789123-star

The post states: let `L` be a central extension of a simple Lie algebra `g` with `L = [L, L]`;
it is not difficult to see that if all derivations of `g` are inner, then all derivations of
`L` are inner. Here a central extension is a surjective Lie algebra morphism `π : L → g` whose
kernel lies in the center of `L` (standard definition), over a field `K`, and a derivation is
inner if it equals `ad x` for some `x`. The post's actual question (whether the converse holds)
is not what is stated.
-/

namespace OMA.S_mo_332593

theorem main :
    ∀ (K L g : Type) [Field K] [LieRing L] [LieAlgebra K L] [LieRing g] [LieAlgebra K g]
      (π : L →ₗ⁅K⁆ g), Function.Surjective π → π.ker ≤ LieAlgebra.center K L →
      LieAlgebra.IsSimple K g → ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ →
      (∀ D : LieDerivation K g g, ∃ x : g, LieDerivation.ad K g x = D) →
      ∀ D : LieDerivation K L L, ∃ x : L, LieDerivation.ad K L x = D := by
  sorry

end OMA.S_mo_332593
