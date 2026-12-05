import Mathlib

/-!
# Quotient categories and essential extension

Source: https://mathoverflow.net/questions/143998

The quotient projection in the question is an instance of the functor below:
its source and target are abelian categories, the source has injective envelopes,
and preservation of injective envelopes by the projection is given in the question.
-/

namespace OMA.S_mo_143998

open CategoryTheory

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- An essential monomorphism detects monicity of maps out of its codomain. -/
def EssentialMono {X Y : C} (i : X ⟶ Y) : Prop :=
  Mono i ∧ ∀ (Z : C) (f : Y ⟶ Z), Mono (i ≫ f) → Mono f

/-- An injective envelope is an essential monomorphism into an injective object. -/
def InjectiveEnvelope {X Y : C} (j : X ⟶ Y) : Prop :=
  EssentialMono j ∧ Injective Y

/-- A functor preserving injective envelopes preserves essential extensions. -/
theorem main : ∀ [Abelian C] [Abelian D] (F : C ⥤ D),
    (∀ (Y : C), ∃ (E : C) (j : Y ⟶ E), InjectiveEnvelope j) →
    (∀ {X Y : C} (j : X ⟶ Y), InjectiveEnvelope j →
      InjectiveEnvelope (F.map j)) →
    ∀ {X Y : C} (i : X ⟶ Y), EssentialMono i → EssentialMono (F.map i) := by
  sorry

end OMA.S_mo_143998
