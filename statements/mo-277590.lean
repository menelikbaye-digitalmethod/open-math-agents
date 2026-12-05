import Mathlib
/-! Under which conditions is the functor i ↦ N(I/i) flat?
https://mathoverflow.net/questions/277590 -/
namespace OMA.S_mo_277590
open CategoryTheory
universe u
def sliceMap {I : Type u} [SmallCategory I] {i j : I} (f : i ⟶ j) := nerveMap (Over.map f)
def slices (I : Type u) [SmallCategory I] : I ⥤ SSet.{u} where
  obj i := nerve (Over i)
  map f := sliceMap f
  map_id i := by
    have e : Over.map (𝟙 i) = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun X => ?_) ?_
      · cases X; change Comma.mk _ _ (_ ≫ 𝟙 _) = _; simp
      · intros; apply Over.OverMorphism.ext; simp
    unfold sliceMap; rw [e]; rfl
  map_comp f g := by
    have e : Over.map (f ≫ g) = Over.map f ⋙ Over.map g := by
      refine CategoryTheory.Functor.ext (fun X => ?_) ?_
      · cases X; change Comma.mk _ _ (_ ≫ (_ ≫ _)) = Comma.mk _ _ ((_ ≫ _) ≫ _); simp
      · intros; apply Over.OverMorphism.ext; simp
    unfold sliceMap; rw [e]; rfl
theorem main : ∀ (I : Type u) [SmallCategory I],
  (∀ X : SSet.{u}, IsCofiltered (StructuredArrow X (slices I))) ↔
    Nonempty I ∧ Subsingleton I ∧ ∀ i j : I, Subsingleton (i ⟶ j) := by sorry
end OMA.S_mo_277590
