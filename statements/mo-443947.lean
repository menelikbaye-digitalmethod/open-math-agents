import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.S_mo_443947

/-- Source: MathOverflow 443947. For small categories `I`, `J` and a functor `f : I ⥤ J`,
let `f^* : Pr(J) ⥤ Pr(I)` be precomposition with `f` on presheaves (`Pr(-) = (-)ᵒᵖ ⥤ Type u`).
Its right adjoint `f_*` is the right Kan extension along `f.op`; Mathlib provides it as
`f.op.ran` together with the adjunction `f.op.ranAdjunction`.

Definition 1 of `f_* F` is the colimit of `G` over the comma category of all `f^* G ⟶ F`,
that is, the left Kan extension of the identity along `f^*` evaluated at `F`.
Definition 2 is the pointwise formula `(f_* F)(j) = lim F(i)` over all `f i ⟵ j` in `Jᵒᵖ`
(that is, morphisms `f i → j` in `J`).

`fstar f` is `f^*`; `ranCocone f F` is the cocone over the diagram `(f^* G → F) ↦ G`
with vertex `f_* F` whose leg at `φ : f^* G ⟶ F` is the adjoint transpose of `φ`.
The theorem says: this cocone is a colimit cocone (Definition 1 gives `f_* F`), and
the counit exhibits `f_* F` at each `j` as the limit of the diagram of Definition 2. -/
abbrev fstar {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J) :
    (Jᵒᵖ ⥤ Type u) ⥤ (Iᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft Iᵒᵖ Jᵒᵖ (Type u)).obj f.op

/-- The cocone with vertex `Ran_f F` over `(G, φ : f^* G ⟶ F) ↦ G`. -/
noncomputable def ranCocone {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J)
    (F : Iᵒᵖ ⥤ Type u) : Cocone (CostructuredArrow.proj (fstar f) F) where
  pt := f.op.ran.obj F
  ι :=
    { app := fun X => ((f.op.ranAdjunction (Type u)).homEquiv X.left F) X.hom
      naturality := by
        intro X Y g
        change g.left ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        have h := (f.op.ranAdjunction (Type u)).homEquiv_naturality_left g.left Y.hom
        rw [CostructuredArrow.w g] at h
        exact h.symm }

theorem main : ∀ {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J)
    (F : Iᵒᵖ ⥤ Type u),
    Nonempty (IsColimit (ranCocone f F)) ∧
      ∀ j : Jᵒᵖ, Nonempty (IsLimit
        ((Functor.RightExtension.mk (f.op.ran.obj F) (f.op.ranCounit.app F)).coneAt j)) := by
  sorry

end OMA.S_mo_443947
