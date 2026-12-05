import Mathlib

/-!
# MathOverflow 302132

Source: https://mathoverflow.net/questions/302132

Let f : X → Y be an etale morphism of Noetherian schemes.
Is f necessarily quasi-affine? Equivalently, if Y is affine, must X be quasi-affine?

The equivalent formulation (Y affine implies X quasi-affine) is formalized below,
using Mathlib's Etale, IsNoetherian, IsAffine, and Scheme.IsQuasiAffine.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_302132

universe u

theorem main :
    ∀ {X Y : Scheme.{u}},
      IsNoetherian X →
      IsNoetherian Y →
      IsAffine Y →
      ∀ f : X ⟶ Y, Etale f → Scheme.IsQuasiAffine X := by
  sorry

end OMA.S_mo_302132
