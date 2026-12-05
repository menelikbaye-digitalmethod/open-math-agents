import Mathlib

/-!
# Kan fibrations from product pullbacks along décalage

Source: https://mathoverflow.net/questions/374323

The question asks whether a map of simplicial sets `f : X ⟶ B` is a fibration when its
pullback along the décalage projection of `B` is a product over the décalage, in the case
where the base `B` and product fiber `F` are fibrant. The theorem `main` gives an
affirmative answer to this conditional question.

Formalization notes:
* `shift` adds a new least element to each simplex ordinal and extends every order map
  by sending that element to the new least element.
* `decalageProjection` is induced by inclusion of the original ordinal, so it forgets
  the first coordinate. In degree `n` it is the zeroth face map.
* The equation involving the isomorphism expresses that it is an isomorphism over the
  décalage. Fibrancy of the base and fiber means that they are Kan complexes.
-/

namespace OMA.S_mo_374323

open CategoryTheory CategoryTheory.Limits Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

private def shiftMap {a b : SimplexCategory} (f : a ⟶ b) :
    ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := Fin.cons 0 (fun i => (f.toOrderHom i).succ)
      monotone' := by
        intro i j hij
        refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i hij
        · exact Fin.zero_le _
        · refine Fin.cases (fun h => ?_) (fun j h => ?_) j hij
          · exact (Nat.not_succ_le_zero i.val (Fin.le_def.mp h)).elim
          · simpa only [Fin.cons_succ, Fin.succ_le_succ_iff] using
              f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h) }

def shift : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map f := shiftMap f
  map_id a := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  map_comp f g := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

def decalage (B : SSet.{u}) : SSet.{u} := shift.op ⋙ B

private def includeOrdinal (a : SimplexCategory) : a ⟶ shift.obj a :=
  SimplexCategory.Hom.mk (Fin.succOrderEmb (a.len + 1)).toOrderHom

def decalageProjection (B : SSet.{u}) : decalage B ⟶ B where
  app a := B.map (includeOrdinal a.unop).op
  naturality a b f := by
    change B.map (shift.map f.unop).op ≫ B.map (includeOrdinal b.unop).op =
      B.map (includeOrdinal a.unop).op ≫ B.map f
    rw [← B.map_comp, ← B.map_comp] <;> rfl

theorem main : ∀ {X B F : SSet.{u}} (f : X ⟶ B),
    SSet.KanComplex B → SSet.KanComplex F →
    (∃ e : decalage B ⨯ F ≅ pullback (decalageProjection B) f,
      e.hom ≫ pullback.fst (decalageProjection B) f = prod.fst) →
    Fibration f := by
  sorry

end OMA.S_mo_374323
