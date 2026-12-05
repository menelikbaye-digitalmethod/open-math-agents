import OMAStatements.S_mo_277590
import Mathlib
open CategoryTheory OMA.S_mo_277590
universe u
private def invt {I : Type u} [SmallCategory I] {X : SSet.{u}} (a : StructuredArrow X (slices I)) := a.hom ≫ nerveMap (Over.forget a.right)
private theorem inv_eq {I : Type u} [SmallCategory I] {X : SSet.{u}} [IsCofiltered (StructuredArrow X (slices I))] (a b : StructuredArrow X (slices I)) : invt a = invt b := by
  obtain ⟨w,f,g,_⟩ := IsCofilteredOrEmpty.cone_objs a b
  have aux {t : StructuredArrow X (slices I)} (k : w ⟶ t) : invt t = invt w := by
    unfold invt
    rw [← StructuredArrow.w k] <;> 
    rfl
  exact (aux f).trans (aux g).symm
private theorem rigid {I : Type u} [SmallCategory I] (h : ∀ X, IsCofiltered (StructuredArrow X (slices I))) (i j : I) : Over.forget i = (Functor.const (Over i)).obj j := by
  let a : StructuredArrow (nerve (Over i)) (slices I) := StructuredArrow.mk (Y := i) (𝟙 _)
  let b : StructuredArrow (nerve (Over i)) (slices I) := StructuredArrow.mk (Y := j) (nerveMap ((Functor.const (Over i)).obj (Over.mk (𝟙 j))))
  have e := inv_eq a b
  have ee : nerveFunctor.map (X := Cat.of (Over i)) (Y := Cat.of I) (Cat.Hom.ofFunctor (Over.forget i)) = nerveFunctor.map (X := Cat.of (Over i)) (Y := Cat.of I) (Cat.Hom.ofFunctor ((Functor.const (Over i)).obj j)) := by
    change nerveMap (Over.forget i) = nerveMap _
    change 𝟙 _ ≫ nerveMap (Over.forget i) = nerveMap ((Functor.const (Over i)).obj (Over.mk (𝟙 j))) ≫ nerveMap (Over.forget j) at e
    rw [Category.id_comp] at e
    exact e
  exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective ee)
theorem OMA.solution : type_of% @OMA.S_mo_277590.main := by
  intro I c
  constructor
  · intro h
    obtain ⟨z⟩ := (h (nerve I)).nonempty
    have ss : Subsingleton I := ⟨fun i j => congrArg (fun F : Over i ⥤ I => F.obj (Over.mk (𝟙 i))) (rigid h i j)⟩
    refine ⟨⟨z.right⟩, ss, fun i j => ?_⟩
    cases ss.elim i j
    have eqid (f : i ⟶ i) : f = 𝟙 i := by
      let k : Over.mk f ⟶ Over.mk (𝟙 i) := Over.homMk f (by simp)
      have e := Functor.congr_hom (rigid h i i) k
      change f = eqToHom (show i = i from rfl) ≫ 𝟙 i ≫ eqToHom (show i = i from rfl) at e
      simpa using e
    exact ⟨fun f g => (eqid f).trans (eqid g).symm⟩
  · rintro ⟨⟨i⟩,ss,hs⟩ X
    letI := ss
    letI (j k : I) := hs j k
    have os (j : I) : Subsingleton (Over j) := by
      constructor
      rintro ⟨a,b,f⟩ ⟨c,d,g⟩
      cases ss.elim a c
      cases Subsingleton.elim b d
      rw [Subsingleton.elim f g]
    letI (j : I) := os j
    have ns (j : I) (n : SimplexCategoryᵒᵖ) : Subsingleton (((slices I).obj j).obj n) := by
      constructor
      intro F G
      refine CategoryTheory.Functor.ext (fun _ => os j |>.elim _ _) ?_
      intros; apply Over.OverMorphism.ext; apply Subsingleton.elim
    letI (j : I) (n : SimplexCategoryᵒᵖ) := ns j n
    have uniq (j : I) (f g : X ⟶ (slices I).obj j) : f = g := by ext n x; apply Subsingleton.elim
    let o : StructuredArrow X (slices I) := StructuredArrow.mk (Y := i) (SSet.const (ComposableArrows.mk₀ (Over.mk (𝟙 i))))
    have hom (a b : StructuredArrow X (slices I)) : Nonempty (a ⟶ b) := by
      have e := ss.elim a.right b.right
      exact ⟨StructuredArrow.homMk (eqToHom e) (uniq _ _ _)⟩
    exact { nonempty := ⟨o⟩, cone_objs := fun a b => ⟨a,𝟙 _,(hom a b).some,trivial⟩, cone_maps := fun {_ _} f g => ⟨_,𝟙 _, by rw [StructuredArrow.hom_ext f g (Subsingleton.elim _ _)]⟩ }
