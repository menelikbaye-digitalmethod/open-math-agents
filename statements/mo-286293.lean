import Mathlib

/-!
# A commutative square yields 6 homotopy cofiber sequences?

Source: https://mathoverflow.net/questions/286293 (Lao-tzu, 17 November 2017)
Credit: @sobrien032

> Does the right vertical also form a homotopy cofiber sequence so that in the end we get 6 homotopy cofiber sequences (which means in the second diagram, we can take the same object as the homotopy cofiber of both $f''$ and $u_2$)?

`main` states the affirmative answer: every square in a pointed model category admits
a coherent choice of homotopy cofibers giving the displayed diagram, with the same `C''`
and its displayed maps serving both the bottom row and the right column.

Conventions:
* `ModelCategory` is Mathlib's model category and `HasZeroObject` specifies pointedness.
  `Square` records the four objects and the four maps with Mathlib's `CommSq`.
* Homotopy cofibers are derived pushouts along the map to zero. A cofibration with
  cofibrant source is a cofibrant object of the arrow category with its direct Reedy
  structure. Its ordinary pushout along the map to zero represents the derived cofiber,
  with the canonical map out of the target. For this computation the span has a Reedy
  structure with the arrow to zero inverse and the cofibration direct.
  `CofiberSequenceModel` records the pushout square and the cofibrancy conditions.
* The maps between cofibers are induced from the original coherent square. To compute
  them simultaneously, `SquareReplacement` uses a direct Reedy cofibrant square with a
  commuting objectwise weak equivalence to the input square. The four latching maps
  are the initial map into `X'`, the maps `f'` and `u₀`, and the comparison from
  `Y' ⨿_{X'} X` to `Y`. This is a choice of models for arbitrary input squares.
* `CofiberCompletion` records every row, column and adjacent commutative square of the
  displayed diagram, using `X'`, `Y'`, `X`, `Y` of the replacement. The four adjacent
  commutative squares include the input square. Commutativity and the pushout universal
  properties specify the induced maps, including the common comparison into `C''`.
  The question asks for a coherent choice, up to the usual choice of homotopy-cofiber
  representatives. It has no additional nonmathematical parts to omit.
* The total homotopy cofiber description is due to Dylan Wilson's comments on the question.
-/

namespace OMA.S_mo_286293

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.HasZeroObject HomotopicalAlgebra
open scoped ZeroObject

universe u v

/-- The original square with rows `(X', Y')` and `(X, Y)`. -/
structure Square (M : Type u) [Category.{v} M] where
  X' : M
  Y' : M
  X : M
  Y : M
  f' : X' ⟶ Y'
  u₀ : X' ⟶ X
  u₁ : Y' ⟶ Y
  f : X ⟶ Y
  comm : CommSq f' u₀ u₁ f

variable {M : Type u} [Category.{v} M] [ModelCategory M]

/-- The latching map at the terminal vertex of the square. -/
noncomputable def Square.latchingMap (S : Square M) : pushout S.f' S.u₀ ⟶ S.Y :=
  pushout.desc S.u₁ S.f S.comm.w

/-- A coherent Reedy cofibrant model of the input square. -/
structure SquareReplacement (S : Square M) where
  model : Square M
  toX' : model.X' ⟶ S.X'
  toY' : model.Y' ⟶ S.Y'
  toX : model.X ⟶ S.X
  toY : model.Y ⟶ S.Y
  weakX' : WeakEquivalence toX'
  weakY' : WeakEquivalence toY'
  weakX : WeakEquivalence toX
  weakY : WeakEquivalence toY
  topComm : model.f' ≫ toY' = toX' ≫ S.f'
  leftComm : model.u₀ ≫ toX = toX' ≫ S.u₀
  rightComm : model.u₁ ≫ toY = toY' ≫ S.u₁
  bottomComm : model.f ≫ toY = toX ≫ S.f
  cofX' : IsCofibrant model.X'
  cofTop : Cofibration model.f'
  cofLeft : Cofibration model.u₀
  cofLatching : Cofibration model.latchingMap

variable [HasZeroObject M]

/-- A concrete derived cofiber sequence, computed on a cofibrant arrow. -/
def CofiberSequenceModel {A B C : M} (i : A ⟶ B) (j : B ⟶ C) : Prop :=
  IsCofibrant A ∧ Cofibration i ∧
    IsPushout i (zeroIsTerminal.from A) j (zeroIsInitial.to C)

/-- The remaining vertices and maps of the three-by-three diagram. -/
structure CofiberCompletion (S : Square M) where
  C' : M
  C : M
  X'' : M
  Y'' : M
  C'' : M
  g' : S.Y' ⟶ C'
  g : S.Y ⟶ C
  u₂ : C' ⟶ C
  v₀ : S.X ⟶ X''
  v₁ : S.Y ⟶ Y''
  f'' : X'' ⟶ Y''
  g'' : Y'' ⟶ C''
  v₂ : C ⟶ C''
  upperRight : CommSq g' S.u₁ u₂ g
  lowerLeft : CommSq S.f v₀ v₁ f''
  lowerRight : CommSq g v₁ v₂ g''
  topRow : CofiberSequenceModel S.f' g'
  middleRow : CofiberSequenceModel S.f g
  bottomRow : CofiberSequenceModel f'' g''
  leftColumn : CofiberSequenceModel S.u₀ v₀
  middleColumn : CofiberSequenceModel S.u₁ v₁
  rightColumn : CofiberSequenceModel u₂ v₂

/-- The six homotopy cofiber sequences can use a single bottom-right object. -/
theorem main : ∀ (M : Type u) [Category.{v} M] [ModelCategory M] [HasZeroObject M]
    (S : Square M), ∃ R : SquareReplacement S, Nonempty (CofiberCompletion R.model) := by
  sorry

end OMA.S_mo_286293
