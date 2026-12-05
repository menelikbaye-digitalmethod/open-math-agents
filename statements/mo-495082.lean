import Mathlib

/-!
# Weak equivalences for Waldhausen category and exact category

Source: https://mathoverflow.net/questions/495082 (Narges Shavali, 23 May 2025)
Credit: @sobrien032

Question:
Is every exact category $\mathcal{C}$ with weak equivalence a Waldhausen category with
$w\mathcal{C}$ being the subcategory with the same objects as $\mathcal{C}$ and
morphisms being the weak equivalences?

`main` states the affirmative answer, with cofibrations given by the inflations.

Conventions:
* The ambient category is additive, expressed by Mathlib's preadditive structure,
  zero object and binary biproducts. Object and morphism universes are arbitrary.
  `IsQuillenExact` expresses a Quillen exact structure via its inflations and
  deflations. An admissible pair is a kernel–cokernel pair whose first map is an
  inflation and whose second map is a deflation. Each inflation and each deflation
  occurs in an admissible pair. The other exact structure axioms are isomorphism
  closure, identities, composition, pushouts and pullbacks.
* `IsSchlichtingWeakEquivalence` encodes the requirements in the question, with
  composition included in two-out-of-three.
  Pushout along an inflation means that an arbitrary weak equivalence is
  cobase-changed along an inflation, and pullback along a deflation is dual.
  Retracts and isomorphisms of maps are in the arrow category.
* `IsWaldhausen` uses the additive zero object as basepoint. Multiplicativity of
  the weak morphism property encodes the subcategory with all objects and exactly
  these morphisms. Gluing quantifies over every pair of pushout squares and every
  comparison of their spans, with the corresponding leg in each span an inflation and with
  the other leg arbitrary. Either choice of designated leg is included by swapping
  the two legs.
* The references and comparison of lecture notes motivate the question. The entire
  mathematical question is stated, with no extra factorization hypothesis.
-/

namespace OMA.S_mo_495082

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C]

/-- A kernel–cokernel pair in the ambient category. -/
def IsKernelCokernelPair [HasZeroMorphisms C] {A B D : C} (i : A ⟶ B) (q : B ⟶ D) : Prop :=
  ∃ h : i ≫ q = 0,
    Nonempty (IsLimit (KernelFork.ofι i h)) ∧ Nonempty (IsColimit (CokernelCofork.ofπ q h))

/-- The exact structure of an additive category, specified by inflations and deflations. -/
structure IsQuillenExact [HasZeroMorphisms C] (I D : MorphismProperty C) : Prop where
  inflations_multiplicative : I.IsMultiplicative
  deflations_multiplicative : D.IsMultiplicative
  inflations_respect_iso : I.RespectsIso
  deflations_respect_iso : D.RespectsIso
  inflation_has_pair : ∀ {A B : C} {i : A ⟶ B}, I i →
    ∃ (Q : C) (q : B ⟶ Q), D q ∧ IsKernelCokernelPair i q
  deflation_has_pair : ∀ {B Q : C} {q : B ⟶ Q}, D q →
    ∃ (A : C) (i : A ⟶ B), I i ∧ IsKernelCokernelPair i q
  pushout_exists : ∀ {A B X : C} {i : A ⟶ B} (f : A ⟶ X), I i →
    ∃ (P : C) (g : B ⟶ P) (j : X ⟶ P), IsPushout i f g j
  pullback_exists : ∀ {B Q X : C} {q : B ⟶ Q} (f : X ⟶ Q), D q →
    ∃ (P : C) (g : P ⟶ B) (p : P ⟶ X), IsPullback g p q f
  inflations_cobase_change : I.IsStableUnderCobaseChange
  deflations_base_change : D.IsStableUnderBaseChange

/-- Schlichting's weak equivalence axioms for a given pair of admissible morphism classes. -/
structure IsSchlichtingWeakEquivalence (I D W : MorphismProperty C) : Prop where
  identities : W.ContainsIdentities
  respects_iso : W.RespectsIso
  retracts : W.IsStableUnderRetracts
  pushouts : ∀ {X Y : C} {i : X ⟶ Y}, I i → W.IsStableUnderCobaseChangeAlong i
  pullbacks : ∀ {X Y : C} {q : X ⟶ Y}, D q → W.IsStableUnderBaseChangeAlong q
  two_out_of_three : W.HasTwoOutOfThreeProperty

/-- The induced map on pushouts of spans with one designated cofibration leg. -/
def Gluing (I W : MorphismProperty C) : Prop :=
  ∀ {A B X P A' B' X' P' : C} {i : A ⟶ B} {f : A ⟶ X} {g : B ⟶ P} {j : X ⟶ P}
    {i' : A' ⟶ B'} {f' : A' ⟶ X'} {g' : B' ⟶ P'} {j' : X' ⟶ P'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : X ⟶ X'} {p : P ⟶ P'},
    IsPushout i f g j → IsPushout i' f' g' j' → I i → I i' →
    i ≫ b = a ≫ i' → f ≫ c = a ≫ f' → g ≫ p = b ≫ g' → j ≫ p = c ≫ j' →
    W a → W b → W c → W p

/-- Waldhausen's cofibration and weak equivalence axioms. -/
structure IsWaldhausen [HasZeroObject C] [HasZeroMorphisms C] (I W : MorphismProperty C) : Prop where
  cofibrations_multiplicative : I.IsMultiplicative
  cofibrations_contain_iso : MorphismProperty.isomorphisms C ≤ I
  from_zero : ∀ X : C, I (0 : (0 : C) ⟶ X)
  pushout_exists : ∀ {A B X : C} {i : A ⟶ B} (f : A ⟶ X), I i →
    ∃ (P : C) (g : B ⟶ P) (j : X ⟶ P), IsPushout i f g j
  cofibrations_cobase_change : I.IsStableUnderCobaseChange
  weak_equivalences_multiplicative : W.IsMultiplicative
  weak_equivalences_contain_iso : MorphismProperty.isomorphisms C ≤ W
  gluing : Gluing I W

/-- Every Schlichting exact category with weak equivalences is Waldhausen with the same weak
equivalences and with inflations as cofibrations. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (I D W : MorphismProperty C),
    IsQuillenExact I D → IsSchlichtingWeakEquivalence I D W → IsWaldhausen I W := by
  sorry

end OMA.S_mo_495082
