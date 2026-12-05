import Mathlib

/-!
# Proper flat morphisms with geometrically connected fibers

Source: https://mathoverflow.net/questions/376005 (Aoi Koshigaya, 2020-11-09; CC BY-SA).
Credit: @Toolbloxindex

For a proper flat morphism of schemes whose geometric fibers are connected and reduced, the
question is “Does the condition $f_\ast(\mathcal O_X) = \mathcal O_S$ necessarily hold?”

Conventions: The source and target are arbitrary Mathlib schemes in a common universe, and
the morphism satisfies Mathlib's IsProper and Flat predicates. GeometricallyConnected and
GeometricallyReduced test the pullbacks along maps from spectra of fields to the target.
Connectedness includes nonemptiness.
The equality of sheaves means that the canonical map from the structure sheaf of the target
to the pushforward of the structure sheaf of the source is an isomorphism. IsIso tests that map
on the underlying presheaves of commutative rings, which is equivalent to testing it on sheaves.

Not stated here: The field-base observation and the converse via Stein factorization.
-/

namespace OMA.S_mo_376005

open AlgebraicGeometry CategoryTheory

universe u

theorem main : ∀ (X S : Scheme.{u}) (f : X ⟶ S),
    (IsProper f → Flat f → GeometricallyConnected f → GeometricallyReduced f →
      IsIso f.toLRSHom.toHom.c) := by
  sorry

end OMA.S_mo_376005
