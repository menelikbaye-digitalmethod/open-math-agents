import Mathlib

/-!
# MathOverflow 438921

Source: https://mathoverflow.net/questions/438921

Must a Noetherian local Cohen–Macaulay ring admit a nonzero finitely
generated maximal Cohen–Macaulay module of finite injective dimension?
This is known when the ring is complete, since it then has a dualizing
module; the question is whether it remains true without completeness.

Mathlib does not yet package depth or the Cohen–Macaulay property, so
both are defined here in the usual way. Depth of a module is the supremum
of the lengths of regular sequences on that module. A local ring is
Cohen–Macaulay when this depth equals its Krull dimension.
-/

open CategoryTheory

/-- Depth of an `R`-module: the supremum of the lengths of regular sequences. -/
noncomputable def Module.depth (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : ℕ∞ :=
  sSup { (rs.length : ℕ∞) | (rs : List R) (_ : RingTheory.Sequence.IsRegular M rs) }

/-- A local ring is Cohen–Macaulay when its depth equals its Krull dimension. -/
def IsCohenMacaulayLocal (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ringKrullDim R = (Module.depth R R : WithBot ℕ∞)

/-- A nonzero finitely generated maximal Cohen–Macaulay module of finite
injective dimension, packaged so that the data can appear in an
existential statement. -/
structure FiniteInjDimMCM (R : Type) [CommRing R] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module R carrier
  finite : letI := addCommGroup; letI := module; Module.Finite R carrier
  nontrivial : letI := addCommGroup; Nontrivial carrier
  maximalCohenMacaulay :
    letI := addCommGroup
    letI := module
    Module.depth R carrier = Module.depth R R
  finiteInjectiveDimension :
    letI := addCommGroup
    letI := module
    ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of R carrier) n

namespace OMA.S_mo_438921

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      IsCohenMacaulayLocal R →
        Nonempty (FiniteInjDimMCM R) := by
  sorry

end OMA.S_mo_438921
