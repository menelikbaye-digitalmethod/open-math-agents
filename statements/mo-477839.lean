import Mathlib

/-!
# A non-normal scheme with infinitely generated Picard group

Source: https://mathoverflow.net/questions/477839 (Krill, 2024-08-30; CC BY-SA).
Credit: @Toolbloxindex

The question asks for a scheme of finite type over an absolutely finitely generated field
of characteristic zero that satisfies Serre's condition $R_1$, fails $S_2$, and has a
Picard group that is not finitely generated. The asking sentence is "Is there a known example?"

Conventions: The base field is generated as a field over its prime field $\mathbb{Q}$,
using `IntermediateField.FG` for the top intermediate field. Finite type means a
quasi-compact, locally finite-type morphism to the spectrum of the base field.
At each point, `ringKrullDim` gives the local dimension and `IsRegularLocalRing`
gives regularity for $R_1$. For $S_2$, the stalk must have a regular sequence in its
maximal ideal for each natural length at most both two and the local dimension.
Picard classes are isomorphism classes of tensor-invertible `Scheme.Modules`.
Their tensor product is the sheafification of the presheaf tensor product.
Finite generation uses a family indexed by `Fin n` for some natural number `n`.
Finite words use those generators and their tensor inverses, and the empty word
represents the structure sheaf.

Not stated here: Finiteness for normal schemes, the cuspidal cubic's Picard group,
and the Picard group computations proposed in the comments.
-/

namespace OMA.S_mo_477839

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

/-- Serre's condition R₁ checks regularity at points whose local rings have dimension at most one. -/
def serreR1 (X : Scheme) : Prop :=
  ∀ x : X, (ringKrullDim (X.presheaf.stalk x) ≤ 1 →
    IsRegularLocalRing (X.presheaf.stalk x))

/-- Serre's condition S₂ checks for regular sequences in the maximal ideals of the local rings. -/
def serreS2 (X : Scheme) : Prop :=
  ∀ (x : X) (n : ℕ),
    (n ≤ 2 ∧ (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) →
      ∃ s : List (X.presheaf.stalk x),
        s.length = n ∧
        (∀ r ∈ s, r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∧
        RingTheory.Sequence.IsRegular (X.presheaf.stalk x) s)

/-- The tensor product of two module sheaves is the sheafification of their presheaf tensor product. -/
noncomputable def tensorSheaves (X : Scheme) (L M : X.Modules) : X.Modules :=
  letI : MonoidalCategoryStruct (PresheafOfModules X.ringCatSheaf.obj) :=
    (inferInstance :
      MonoidalCategoryStruct (PresheafOfModules (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat)))
  let forget := SheafOfModules.forget X.ringCatSheaf
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (forget.obj L ⊗ forget.obj M)

/-- Two module sheaves are tensor inverses when their tensor product is isomorphic to the structure sheaf. -/
def areTensorInverses (X : Scheme) (L M : X.Modules) : Prop :=
  Nonempty (tensorSheaves X L M ≅ SheafOfModules.unit X.ringCatSheaf)

/-- The Picard group is finitely generated if a finite family of invertible module sheaves
and their inverses yield every invertible module sheaf up to isomorphism by finite tensor products. -/
def picardFinitelyGenerated (X : Scheme) : Prop :=
  ∃ (n : ℕ) (generators inverses : Fin n → X.Modules),
    (∀ i, areTensorInverses X (generators i) (inverses i)) ∧
    ∀ L : X.Modules, ((∃ M : X.Modules, areTensorInverses X L M) →
      ∃ word : List (Fin n ⊕ Fin n),
        Nonempty
          (word.foldr (fun i M => tensorSheaves X (Sum.elim generators inverses i) M)
            (SheafOfModules.unit X.ringCatSheaf) ≅ L))

theorem main :
    ∃ (K : Type) (field : Field K),
      letI : Field K := field
      ∃ (_ : CharZero K),
        (⊤ : IntermediateField ℚ K).FG ∧
          ∃ (X : Scheme) (f : X ⟶ Scheme.Spec.obj (Opposite.op (CommRingCat.of K))),
            QuasiCompact f ∧ LocallyOfFiniteType f ∧
              serreR1 X ∧ ¬ serreS2 X ∧ ¬ picardFinitelyGenerated X := by sorry

end OMA.S_mo_477839
