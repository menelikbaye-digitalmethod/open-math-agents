import Mathlib

/-!
# MathOverflow 101602

Source: https://mathoverflow.net/questions/101602

A morphism of schemes is a *strong immersion* if it is an open
immersion followed by a closed immersion. Every strong immersion is an
immersion; every quasicompact immersion, and every immersion with
reduced domain, is a strong immersion; and there exist immersions that
are not strong. The question is whether the diagonal of an arbitrary
scheme is always a strong immersion.

A later answer records only partial progress and is not a proof.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_101602

universe u

/-- A morphism is a strong immersion if it factors as an open immersion
followed by a closed immersion. -/
def IsStrongImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (Z : Scheme.{u}) (i : X ⟶ Z) (j : Z ⟶ Y),
    IsOpenImmersion i ∧ IsClosedImmersion j ∧ f = i ≫ j

/-- Is the diagonal morphism of an arbitrary scheme a strong immersion? -/
theorem main :
    ∀ (X : Scheme.{u}),
      IsStrongImmersion (pullback.diagonal (terminal.from X)) := by
  sorry

end OMA.S_mo_101602
