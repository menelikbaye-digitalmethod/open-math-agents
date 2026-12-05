import Mathlib

/-!
Source: https://mathoverflow.net/questions/188179
Credit: @joaonevess

Question (quoted):
Is this function (2-)functorial in $\mathcal A$?  (If yes, what is it's action
on morphisms?; if no, is there an intuitive explanation of why construction of
adjoints shouldn't be functorial?)
That is, given $\mathcal A$ and $\mathcal A'$ and a functor $f : \mathcal A \to
\mathcal A'$ (which, by assumption, induces a functor $F_f : \mathcal D_{\mathcal A'}
\to \mathcal D_{\mathcal A}$ and a natural transformation $T_f : F_{\mathcal A}
\to F_{\mathcal A'}\circ F_f$), do we get a natural transformation between
$F_f \circ G_{\mathcal A}$ and $G_{\mathcal A'}$?

The sole answer gives the mate, using the two adjunctions' unit and counit.
The displayed direction of $F_f$ in the question is reversed relative to both
indicated composites. We use the direction that types those composites and the
answer, namely $U=F_f : D \to E$, with $D=\mathcal D_{\mathcal A}$ and
$E=\mathcal D_{\mathcal A'}$. Thus $T : F \to U\mathbin{\cdot} F'$ gives
$S : G' \to G\mathbin{\cdot} U$, with $\cdot$ in Lean's composition order.
IsMate is the unit equation characterizing this adjoint transpose. The formula
gives its action on a morphism, and the other clauses check the identity,
composite and 2-cell laws on arbitrary composable input data. Hence the
construction applies pointwise to the assumed 2-functorial family. The third
adjunction is the one at the third index for the composition law.
-/

namespace OMA.S_mo_188179

open CategoryTheory Category Functor

universe u v u₁ u₂ u₃ v₁ v₂ v₃

def IsMate {C : Type u} {D : Type u₁} {E : Type u₂}
    [Category.{v} C] [Category.{v₁} D] [Category.{v₂} E]
    {G : C ⥤ D} {F : D ⥤ C} {G' : C ⥤ E} {F' : E ⥤ C}
    (a : G ⊣ F) (b : G' ⊣ F') {U : D ⥤ E}
    (T : F ⟶ U ⋙ F') (S : G' ⟶ G ⋙ U) : Prop :=
  ∀ X : C, b.unit.app X ≫ F'.map (S.app X) =
    a.unit.app X ≫ T.app (G.obj X)

theorem main : ∀ {C : Type u} {D : Type u₁} {E : Type u₂} {H : Type u₃}
    [Category.{v} C] [Category.{v₁} D] [Category.{v₂} E] [Category.{v₃} H]
    {G : C ⥤ D} {F : D ⥤ C} {G' : C ⥤ E} {F' : E ⥤ C}
    {G'' : C ⥤ H} {F'' : H ⥤ C}
    (a : G ⊣ F) (b : G' ⊣ F') (c : G'' ⊣ F''),
    (∀ (U : D ⥤ E) (T : F ⟶ U ⋙ F'), ∃! S : G' ⟶ G ⋙ U,
      IsMate a b T S ∧ ∀ X : C, S.app X =
        G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X))) ∧
    IsMate a a (U := 𝟭 D) (𝟙 F) (𝟙 G) ∧
    (∀ {U : D ⥤ E} {V : E ⥤ H}
      {T : F ⟶ U ⋙ F'} {T' : F' ⟶ V ⋙ F''}
      {S : G' ⟶ G ⋙ U} {S' : G'' ⟶ G' ⋙ V},
      IsMate a b T S → IsMate b c T' S' →
      IsMate a c (U := U ⋙ V) (T ≫ whiskerLeft U T') (S' ≫ whiskerRight S V)) ∧
    (∀ {U V : D ⥤ E} (θ : U ⟶ V) {T : F ⟶ U ⋙ F'} {S : G' ⟶ G ⋙ U},
      IsMate a b T S → IsMate a b (T ≫ whiskerRight θ F') (S ≫ whiskerLeft G θ)) := by
  sorry

end OMA.S_mo_188179
