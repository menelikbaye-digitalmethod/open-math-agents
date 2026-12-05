import Mathlib

/-!
# MathOverflow 258131

Source: https://mathoverflow.net/questions/258131

Let `T` be a triangulated category, and let `A` be the category of
triangulated endofunctors of `T` (functors `T ⥤ T` that commute with
the shift and send distinguished triangles to distinguished triangles,
with morphisms the natural transformations). Is `A` itself a
triangulated category?

The poster suspects the answer is no in general, from the lack of
functoriality of mapping cones, but yes if `T` has a Bondal–Kapranov
enhancement. No answers or comments settle the question.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OMA.S_mo_258131

universe v u

/-- A triangulated endofunctor, bundled with the data that it commutes
with the shift. -/
structure TriangulatedEndofunctor (T : Type u) [Category.{v} T]
    [HasShift T ℤ] [Preadditive T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [HasZeroObject T] [Pretriangulated T] where
  toFunctor : T ⥤ T
  commShift : toFunctor.CommShift ℤ
  isTriangulated : toFunctor.IsTriangulated

instance (T : Type u) [Category.{v} T] [HasShift T ℤ] [Preadditive T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [HasZeroObject T] [Pretriangulated T]
    (F : TriangulatedEndofunctor T) : F.toFunctor.CommShift ℤ :=
  F.commShift

instance (T : Type u) [Category.{v} T] [HasShift T ℤ] [Preadditive T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [HasZeroObject T] [Pretriangulated T]
    (F : TriangulatedEndofunctor T) : F.toFunctor.IsTriangulated :=
  F.isTriangulated

instance (T : Type u) [Category.{v} T] [HasShift T ℤ] [Preadditive T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [HasZeroObject T] [Pretriangulated T] :
    Category (TriangulatedEndofunctor T) where
  Hom F G := F.toFunctor ⟶ G.toFunctor
  id F := 𝟙 F.toFunctor
  comp f g := f ≫ g

/-- Is the category of triangulated endofunctors of a triangulated
category itself triangulated? -/
theorem main :
    ∀ (T : Type u) [Category.{v} T] [HasShift T ℤ] [Preadditive T]
      [∀ n : ℤ, (shiftFunctor T n).Additive]
      [HasZeroObject T] [Pretriangulated T] [IsTriangulated T],
      ∃ (_ : HasShift (TriangulatedEndofunctor T) ℤ)
        (_ : Preadditive (TriangulatedEndofunctor T))
        (_ : HasZeroObject (TriangulatedEndofunctor T))
        (_ : ∀ n : ℤ, (shiftFunctor (C := TriangulatedEndofunctor T) n).Additive)
        (_ : Pretriangulated (TriangulatedEndofunctor T)),
        IsTriangulated (TriangulatedEndofunctor T) := by
  sorry

end OMA.S_mo_258131
