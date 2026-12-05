import Mathlib

/-!
# MathOverflow 320543

Source: https://mathoverflow.net/questions/320543

Let `A` be a connected finite-dimensional basic algebra. After an
edit, the remaining open question is whether there is an
indecomposable `A`-bimodule `W`, basic as a left and as a right
module, whose right projective dimension equals the finitistic
dimension of `A` and whose left projective dimension equals the
finitistic dimension of `Aᵐᵒᵖ`. (Jeremy Rickard already settled the
version without the basic/indecomposable hypotheses, via a tensor
product of modules.) The post also asks whether `W` can even be
chosen to be a basic tilting module on each side; only the basic
indecomposable-bimodule question is formalized. There are no
answers or comments besides that edit.
-/

open CategoryTheory Limits ModuleCat Algebra.TensorProduct

namespace OMA.S_mo_320543

universe u

/-- The little finitistic dimension: the supremum of the finite
projective dimensions of finitely generated left modules. -/
noncomputable def finitisticDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  sSup { d : WithBot ℕ∞ | ∃ (M : ModuleCat.{u} A),
    Module.Finite A M ∧ projectiveDimension M ≠ ⊤ ∧ projectiveDimension M = d }

/-- An object that cannot be written as a nontrivial biproduct. -/
def IsIndecomposable {C : Type*} [Category* C] [Abelian C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ (Y Z : C), Nonempty (X ≅ biprod Y Z) → IsZero Y ∨ IsZero Z

/-- A module is basic when it is a finite direct sum of pairwise
non-isomorphic indecomposable modules. -/
def IsBasicModule {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∃ (n : ℕ) (S : Fin n → ModuleCat.{u} A),
    (∀ i, IsIndecomposable (S i)) ∧
      (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
        Nonempty (M ≅ ∐ S)

/-- The ring is not a nontrivial direct product. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  ∀ (B C : Type u) [Ring B] [Ring C],
    Nonempty (A ≃+* B × C) → Subsingleton B ∨ Subsingleton C

/-- For every connected finite-dimensional basic algebra `A`, is there
an indecomposable `A`-bimodule that is basic on each side and realises
both finitistic dimensions as its left and right projective
dimensions? -/
theorem main :
    ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A],
      IsConnectedRing A →
        IsBasicModule (ModuleCat.of A A) →
          ∃ (W : ModuleCat.{u} (TensorProduct k A (MulOpposite A))),
            IsIndecomposable W ∧
              IsBasicModule
                  ((restrictScalars
                      (includeLeftRingHom : A →+* TensorProduct k A (MulOpposite A))).obj W) ∧
                IsBasicModule
                    ((restrictScalars
                        (includeRight : Aᵐᵒᵖ →ₐ[k] TensorProduct k A (MulOpposite A)).toRingHom).obj W) ∧
                  projectiveDimension
                      ((restrictScalars
                          (includeRight : Aᵐᵒᵖ →ₐ[k] TensorProduct k A (MulOpposite A)).toRingHom).obj W) =
                    finitisticDimension A ∧
                    projectiveDimension
                        ((restrictScalars
                            (includeLeftRingHom : A →+* TensorProduct k A (MulOpposite A))).obj W) =
                      finitisticDimension Aᵐᵒᵖ := by
  sorry

end OMA.S_mo_320543
