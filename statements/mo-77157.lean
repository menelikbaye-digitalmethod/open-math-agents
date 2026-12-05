import Mathlib

/-! # Properness of a rigidified stack
https://mathoverflow.net/questions/77157

Necessary representable special case of the proposed implication, with d = 1:
view a scheme as a stack and rigidify by its entire (trivial) inertia. The
rigidification map is then the identity. The diagonals below are over Spec ℤ.
-/
namespace OMA.S_mo_77157
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main : ∀ (B : Scheme.{0}) (p : B ⟶ Spec (.of ℤ)),
    CompactSpace B → IsSeparated (pullback.diagonal p) → Flat (𝟙 B) →
    Surjective (𝟙 B) → Smooth (𝟙 B) → IsFinite (pullback.diagonal p) →
    IsProper p := by sorry

end OMA.S_mo_77157
