import Mathlib

/-!
# Artinian rings where all injective hulls of simple modules have finite length

Source: https://mathoverflow.net/questions/140537

Let `A` be a unitary two-sided Artinian ring such that the injective hulls of all simple left
and right `A`-modules have finite length. The question asks whether `A` must possess a Morita
self-duality, and whether there exists such a ring `A` that is not an Artin algebra (i.e., not
finitely generated as a module over its center).

Here we formalize the negative/existential resolution of the second question: there exists a
two-sided Artinian ring `A` whose simple left and right modules all have finite-length
injective hulls, yet `A` is not finitely generated as a module over its center `Subring.center A`.
-/

namespace OMA.S_mo_140537

/-- Every simple left `R`-module admits a finite-length injective hull, i.e., an essential
monomorphism into a finite-length injective left `R`-module. -/
def AllSimpleInjectiveHullsFiniteLength (R : Type) [Ring R] : Prop :=
  ∀ (S : Type) [AddCommGroup S] [Module R S], IsSimpleModule R S →
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E) (ι : S →ₗ[R] E),
      Function.Injective ι ∧
      (∀ N : Submodule R E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥) ∧
      Module.Injective R E ∧
      IsFiniteLength R E

theorem main :
    ∃ (A : Type) (_ : Ring A),
      IsArtinianRing A ∧
      IsArtinianRing Aᵐᵒᵖ ∧
      AllSimpleInjectiveHullsFiniteLength A ∧
      AllSimpleInjectiveHullsFiniteLength Aᵐᵒᵖ ∧
      ¬ Module.Finite (Subring.center A) A := by
  sorry

end OMA.S_mo_140537
