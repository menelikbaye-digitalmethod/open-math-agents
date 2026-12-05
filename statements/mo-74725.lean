import Mathlib

/-!
# Fibres of a morphism and residue field

Source: https://mathoverflow.net/questions/74725
Credit: @bry789123-star

For a morphism of schemes `f : X ⟶ S`, a point `s` of `S` and a point `x` of the
scheme-theoretic fibre `X_s = X ×_S Spec κ(s)` (Mathlib's `f.fiber s`), the residue field
of `x` as a point of `X_s` is the same as the residue field of its image in `X`: the
natural map `κ_X(x) ⟶ κ_{X_s}(x)` induced by the inclusion `X_s ⟶ X` is an isomorphism.
-/

universe u

namespace OMA.S_mo_74725

open AlgebraicGeometry CategoryTheory

theorem main : ∀ (X S : Scheme.{u}) (f : X ⟶ S) (s : S) (x : f.fiber s),
    IsIso ((f.fiberι s).residueFieldMap x) := by
  sorry

end OMA.S_mo_74725
