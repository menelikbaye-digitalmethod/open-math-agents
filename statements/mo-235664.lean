import Mathlib

/-!
# Lie algebras whose derivation algebra is nilpotent

Source: https://mathoverflow.net/questions/235664

The source asks what nilpotence of the derivation Lie algebra implies for
an infinite-dimensional Lie algebra, and whether it can admit a
nonnilpotent derivation. The answer formalized here is that the underlying
Lie algebra is nilpotent and every derivation is nilpotent as an
endomorphism of the underlying vector space.

Formalization notes:
* The Lie algebra is over a field. Infinite dimension means
  `¬ Module.Finite K L`, so no cardinal convention or dimension bound
  is needed.
* The two Lie nilpotence conditions use termination of the lower central
  series. Individual derivations are tested for nilpotence under linear
  map composition, using their underlying endomorphisms.
-/

namespace OMA.S_mo_235664

theorem main :
    ∀ (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L],
      (¬ Module.Finite K L) → LieRing.IsNilpotent (LieDerivation K L L) →
      LieRing.IsNilpotent L ∧ ∀ D : LieDerivation K L L, IsNilpotent D.toLinearMap := by
  sorry

end OMA.S_mo_235664
