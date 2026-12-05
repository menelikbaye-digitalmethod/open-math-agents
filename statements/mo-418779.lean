import Mathlib

/-!
# A convolution C*-algebra does not determine its groupoid

Source: https://mathoverflow.net/questions/418779
Credit: @futurum-dev

Can one recover a locally compact Hausdorff groupoid from its complex
convolution C*-algebra, even up to Morita equivalence? `main` answers no:
there exist inequivalent finite discrete groupoids whose convolution
C*-algebras are unitarily conjugate. This already gives Lie groupoid examples
in dimension zero. The question also invites conjectures about higher groupoids.

For a finite discrete groupoid, left convolution by f in the arrow basis has
matrix entry f(i j⁻¹) when the sources agree, and zero otherwise. These
operators represent the entire convolution algebra faithfully. Being finite
dimensional, it is already complete in the operator norm. Its full and
reduced C*-algebras agree. For discrete groupoids, Morita equivalence is
equivalence of categories.
-/

namespace OMA.S_mo_418779

open CategoryTheory Matrix Set

abbrev ArrowIndex (C : Type) [Groupoid.{0} C] := Σ x : C, Σ y : C, (x ⟶ y)

/-- A finite discrete groupoid with its two arrows enumerated. -/
structure TwoArrowGroupoid where
  Obj : Type
  [groupoid : Groupoid.{0} Obj]
  arrows : Fin 2 ≃ ArrowIndex Obj

instance (C : TwoArrowGroupoid) : Groupoid C.Obj := C.groupoid

/-- The left regular convolution operator on the arrow Hilbert space ℂ². -/
noncomputable def regular (C : TwoArrowGroupoid) (f : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  exact fun i j ↦ if h : (C.arrows j).1 = (C.arrows i).1 then
    f (C.arrows.symm ⟨(C.arrows j).2.1, (C.arrows i).2.1,
      Groupoid.inv (C.arrows j).2.2 ≫ eqToHom h ≫ (C.arrows i).2.2⟩)
    else 0

theorem main : ∃ A B : TwoArrowGroupoid, ¬ Nonempty (A.Obj ≌ B.Obj) ∧
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (fun M ↦ U * M * star U) '' Set.range (regular A) = Set.range (regular B) := by
  sorry

end OMA.S_mo_418779
