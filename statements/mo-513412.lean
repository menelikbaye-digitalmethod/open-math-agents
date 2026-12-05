import Mathlib

/-!
# Left and right simple modules over noetherian rings

Source: https://mathoverflow.net/questions/513412
Credit: @petepp2

Let `R` be a ring that is both left and right noetherian. Do the isomorphism classes of simple
left `R`-modules and of simple right `R`-modules have the same cardinality? (Yes for
finite-dimensional algebras, by duality.)

Every simple module is `R / I` for a maximal left ideal `I`. So we count maximal left ideals modulo
isomorphism of the quotient modules, and likewise for `Rᵐᵒᵖ` (right modules). We state the
positive answer.
-/

namespace OMA.S_mo_513412

/-- Maximal left ideals of `R`. -/
def MaxIdeal (R : Type) [Ring R] : Type := {I : Submodule R R // IsCoatom I}

/-- Two maximal left ideals give isomorphic simple modules. -/
def SameSimple (R : Type) [Ring R] (I J : MaxIdeal R) : Prop :=
  Nonempty ((R ⧸ I.1) ≃ₗ[R] (R ⧸ J.1))

/-- MathOverflow 513412: a left and right noetherian ring has as many isomorphism classes of
simple left modules as of simple right modules. -/
theorem main : ∀ (R : Type) [Ring R], IsNoetherianRing R → IsNoetherianRing Rᵐᵒᵖ →
    Cardinal.mk (Quot (SameSimple R)) = Cardinal.mk (Quot (SameSimple Rᵐᵒᵖ)) := by
  sorry

end OMA.S_mo_513412
