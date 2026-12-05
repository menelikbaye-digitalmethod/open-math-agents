import Mathlib

/-!
# Comparing derived functors across a blunt truncation

MathOverflow question 107208 asks how to relate the derived functor of a complex
starting in degree zero to the derived functor after its first terms are removed.
The answer compares the original complex, the tail from degree q onward, and
the quotient consisting of the degrees below q in one distinguished triangle.
A tail on its own index set is viewed in the derived category by extension by zero.
https://mathoverflow.net/questions/107208
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape DerivedCategory

namespace OMA.S_mo_107208

theorem main :
    ∀ {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (RF : DerivedCategory A ⥤ DerivedCategory B) [RF.CommShift ℤ] [RF.IsTriangulated]
    (α : F.mapHomotopyCategory (up ℤ) ⋙ Qh ⟶ Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (up ℤ))]
    (X : CochainComplex A ℤ) [X.IsStrictlyGE 0] (q : ℕ),
    let tail := embeddingUpIntGE (q : ℤ)
    let head := embeddingUpIntLE ((q : ℤ) - 1)
    ∃ (ι : X.stupidTrunc tail ⟶ X) (π : X ⟶ X.stupidTrunc head),
      (∀ (k : ℕ) (j : ℤ) (h : tail.f k = j), ι.f j = (X.stupidTruncXIso tail h).hom) ∧
      (∀ (k : ℕ) (j : ℤ) (h : head.f k = j), π.f j = (X.stupidTruncXIso head h).inv) ∧
      ∃ δ : RF.obj (Q.obj (X.stupidTrunc head)) ⟶ (RF.obj (Q.obj (X.stupidTrunc tail)))⟦(1 : ℤ)⟧,
        Triangle.mk (RF.map (Q.map ι)) (RF.map (Q.map π)) δ ∈ distTriang (DerivedCategory B) := by
  sorry

end OMA.S_mo_107208
