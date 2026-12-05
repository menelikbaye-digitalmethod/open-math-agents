import Mathlib

/-! # Pushforward of an internal category along a functor
https://mathoverflow.net/questions/336539 -/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_336539

universe v w u t

/-- Inclusion of a consecutive block of vertices. -/
def block (a b k : ℕ) (h : k + a ≤ b) : SimplexCategory.mk a ⟶ SimplexCategory.mk b :=
  SimplexCategory.Hom.mk
    { toFun := fun i => ⟨k + i.val, by have hi := i.isLt; change i.val < a + 1 at hi; change k + i.val < b + 1; omega⟩
      monotone' := fun _ _ hij => Nat.add_le_add_left hij _ }

/-- Internal categories in the nerve model: all consecutive-edge Segal squares
are pullbacks. The simplicial structure contains identity and composition laws. -/
def Segal {C : Type u} [Category.{v} C] (X : SimplicialObject C) : Prop :=
  ∀ n : ℕ, IsPullback
    (X.map (block (n+1) (n+2) 0 (by omega)).op)
    (X.map (block 1 (n+2) (n+1) (by omega)).op)
    (X.map (block 0 (n+1) (n+1) (by omega)).op)
    (X.map (block 0 1 0 (by omega)).op)

/-- Pullback preservation is a sufficient meaning of “nice”: postcomposition
canonically sends the nerve of an internal category to another such nerve. -/
theorem main : ∀ {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
    (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    (X : SimplicialObject C), Segal X → Segal (X ⋙ F) := by sorry

end OMA.S_mo_336539
