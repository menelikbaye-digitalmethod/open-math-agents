import Mathlib

/-!
# A morphism of monads that does not preserve thunkability?

Source: https://mathoverflow.net/questions/361098
Credit: @koolkao (answer in the thread, citing Führmann–Thielecke, Theorem 48 / Lemma 52)

## The problem (as the source states it)

Recall that for a monad $(T,\eta,\mu)$ on a category $C$, the Kleisli category $C_T$ has as objects
the objects of $C$ and as morphisms $C_T(x,y) = C(x,T y)$. A morphism $f\in C_T(x,y) = C(x,T y)$ is
said to be thunkable if $T\eta \circ f = T f \circ \eta$ (in $C$), or equivalently
$T \eta \circ f = \eta T \circ f$. [...] If $T_1\to T_2$ is a morphism of monads on $C$, there is an
induced functor $C_{T_1} \to C_{T_2}$. My question is: is there a morphism of monads such that this
induced functor does not preserve thunkability? The above remark shows that if so, $C$ cannot be
$\mathrm{Set}$.

## Formalization notes

* Monads are Mathlib's `CategoryTheory.Monad C` and morphisms of monads are `T₁ ⟶ T₂`
  (`CategoryTheory.MonadHom`: a natural transformation `σ` compatible with units and
  multiplications).
* `Thunkable T f` is the asker's first definition `T η ∘ f = T f ∘ η`, written in diagrammatic
  order: `f ≫ T.map (T.η.app Y) = T.η.app X ≫ T.map f` for `f : X ⟶ T.obj Y`.
* The induced functor `C_{T₁} ⥤ C_{T₂}` is the identity on objects and sends a Kleisli arrow
  `f : X ⟶ T₁ Y` to `f ≫ σ.app Y : X ⟶ T₂ Y`.
* The answer is no, so `main` is the negation of the asker's existential: there is no category,
  pair of monads, monad morphism and thunkable Kleisli arrow whose image is not thunkable.
  The category ranges over all universe levels `u`, `v` (as fixed universe parameters of `main`).
-/

universe v u

namespace OMA.S_mo_361098

open CategoryTheory

/-- The asker's thunkability: `T η ∘ f = T f ∘ η` for a Kleisli arrow `f : X ⟶ T Y`. -/
def Thunkable {C : Type u} [Category.{v} C] (T : Monad C) {X Y : C} (f : X ⟶ T.obj Y) : Prop :=
  f ≫ T.map (T.η.app Y) = T.η.app X ≫ T.map f

/-- No morphism of monads induces a Kleisli functor that fails to preserve thunkability. -/
theorem main : ¬ ∃ (C : Type u) (_ : Category.{v} C) (T₁ T₂ : Monad C) (σ : T₁ ⟶ T₂) (X Y : C)
    (f : X ⟶ T₁.obj Y), Thunkable T₁ f ∧ ¬ Thunkable T₂ (f ≫ σ.app Y) := by
  sorry

end OMA.S_mo_361098
