import OMAStatements.S_mo_177933

open CategoryTheory Opposite

namespace OMA.S_mo_177933

universe u

/-- Restrict a sieve along an affine probe, keeping arrows between affines. -/
private abbrev affineTest {Y : Psh.{u}} (S : Sieve Y) {A : Affine.{u}}
    (a : affineYoneda.obj A ⟶ Y) : Sieve A :=
  (S.pullback a).functorPullback affineYoneda

/-- Restriction to affine probes recovers the original sheaf condition. -/
private theorem ofRepresentableSheaf (X : Psh.{u})
    (hX : Presieve.IsSheaf presheafZariski (yoneda.obj X)) :
    Presieve.IsSheaf affineZariski X := by
  have : affineYoneda.{u}.IsCoverDense presheafZariski := by
    constructor
    intro Y A a
    change affineTest (Sieve.coverByImage affineYoneda Y) a ∈ affineZariski A
    suffices affineTest (Sieve.coverByImage affineYoneda Y) a = ⊤ by
      rw [this]
      exact affineZariski.top_mem A
    refine top_unique ?_
    intro B b _
    exact ⟨⟨A, affineYoneda.map b, a, rfl⟩⟩
  have : affineYoneda.{u}.IsDenseSubsite affineZariski presheafZariski :=
    { functorPushforward_mem_iff := by
        intro A S
        constructor
        · intro h
          have hh := h A (𝟙 _)
          simpa only [Sieve.pullback_id, Sieve.functorPullback_functorPushforward_eq] using hh
        · intro h B b
          obtain ⟨b', rfl⟩ := affineYoneda.map_surjective b
          rw [Sieve.functorPullback_pullback, Sieve.functorPullback_functorPushforward_eq]
          exact affineZariski.pullback_stable b' h }
  have h := affineYoneda.op_comp_isSheaf_of_isSheaf affineZariski presheafZariski
    (yoneda.obj X) ((isSheaf_iff_isSheaf_of_type _ _).mpr hX)
  have hh := (isSheaf_iff_isSheaf_of_type _ _).mp h
  exact (Presieve.isSheaf_comp_uliftFunctor_iff affineZariski).mp
    (Presieve.isSheaf_iso affineZariski (yonedaOpCompYonedaObj X) hh)

private theorem familyCongr {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ Type*}
    {Y Z : C} {S : Sieve Y} (x : Presieve.FamilyOfElements P S.arrows)
    {f g : Z ⟶ Y} (e : f = g) (hf : S f) (hg : S g) : x f hf = x g hg := by
  subst g
  rfl

/-- A matching family glues on each affine probe. Uniqueness makes those gluings natural. -/
private theorem toRepresentableSheaf (X : Psh.{u}) (hX : Presieve.IsSheaf affineZariski X) :
    Presieve.IsSheaf presheafZariski (yoneda.obj X) := by
  intro Y S hS x hx
  have hTest (A : Affine.{u}) (a : affineYoneda.obj A ⟶ Y) :
      Presieve.IsSheafFor X (affineTest S a).arrows :=
    hX _ (hS A a)
  let localFamily {A : Affine.{u}} (a : affineYoneda.obj A ⟶ Y) :
      Presieve.FamilyOfElements X (affineTest S a).arrows :=
    fun _ b hb ↦ yonedaEquiv (x (affineYoneda.map b ≫ a) hb)
  have localCompat {A : Affine.{u}} (a : affineYoneda.obj A ⟶ Y) :
      (localFamily a).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro B C b c hb
    change yonedaEquiv (x (affineYoneda.map (c ≫ b) ≫ a) _) =
      X.map c.op (yonedaEquiv (x (affineYoneda.map b ≫ a) hb))
    rw [yonedaEquiv_naturality]
    have h := hx.to_sieveCompatible (affineYoneda.map b ≫ a) (affineYoneda.map c) hb
    change x (affineYoneda.map c ≫ affineYoneda.map b ≫ a) _ =
      affineYoneda.map c ≫ x (affineYoneda.map b ≫ a) hb at h
    have e : affineYoneda.map (c ≫ b) ≫ a = affineYoneda.map c ≫ affineYoneda.map b ≫ a := by
      rw [Functor.map_comp, Category.assoc]
    exact congrArg yonedaEquiv ((familyCongr x e _ _).trans h)
  let glue (A : Affine.{u}) (a : affineYoneda.obj A ⟶ Y) : X.obj (op A) :=
    (hTest A a).amalgamate (localFamily a) (localCompat a)
  have hglue {A B : Affine.{u}} (a : affineYoneda.obj A ⟶ Y) (b : B ⟶ A)
      (hb : S (affineYoneda.map b ≫ a)) :
      X.map b.op (glue A a) = yonedaEquiv (x (affineYoneda.map b ≫ a) hb) :=
    (hTest A a).valid_glue (localCompat a) b hb
  have restrictGlue {A B : Affine.{u}} (a : affineYoneda.obj A ⟶ Y) (b : B ⟶ A) :
      X.map b.op (glue A a) = glue B (affineYoneda.map b ≫ a) := by
    apply (hTest B (affineYoneda.map b ≫ a)).isSeparatedFor.ext
    intro C c hc
    change S (affineYoneda.map c ≫ affineYoneda.map b ≫ a) at hc
    have hcb : S (affineYoneda.map (c ≫ b) ≫ a) := by
      simpa only [Functor.map_comp, Category.assoc] using hc
    rw [hglue _ c hc, ← types_comp_apply, ← Functor.map_comp, ← op_comp, hglue _ _ hcb]
    apply congrArg yonedaEquiv
    apply familyCongr x
    rw [Functor.map_comp, Category.assoc]
  let result : Y ⟶ X :=
    { app := fun A ↦ ↾fun v ↦ glue A.unop (yonedaEquiv.symm v)
      naturality := by
        intro A B b
        ext v
        change glue B.unop (yonedaEquiv.symm (Y.map b v)) =
          X.map b (glue A.unop (yonedaEquiv.symm v))
        rw [yonedaEquiv_symm_map]
        exact (restrictGlue _ b.unop).symm }
  have resultOnProbe (A : Affine.{u}) (a : affineYoneda.obj A ⟶ Y) :
      yonedaEquiv (a ≫ result) = glue A a := by
    rw [yonedaEquiv_comp]
    change glue A (yonedaEquiv.symm (yonedaEquiv a)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨result, ?_, ?_⟩
  · intro Z f hf
    change f ≫ result = x f hf
    apply hom_ext_yoneda
    intro A a
    apply yonedaEquiv.injective
    rw [← Category.assoc, resultOnProbe]
    apply (hTest A (a ≫ f)).isSeparatedFor.ext
    intro B b hb
    rw [hglue _ b hb, yonedaEquiv_naturality]
    have h := hx.to_sieveCompatible f (affineYoneda.map b ≫ a) hf
    change x ((affineYoneda.map b ≫ a) ≫ f) _ =
      (affineYoneda.map b ≫ a) ≫ x f hf at h
    have e : affineYoneda.map b ≫ a ≫ f = (affineYoneda.map b ≫ a) ≫ f :=
      (Category.assoc _ _ _).symm
    apply congrArg yonedaEquiv
    exact (familyCongr x e _ _).trans (h.trans (Category.assoc _ _ _))
  · intro t ht
    apply hom_ext_yoneda
    intro A a
    apply yonedaEquiv.injective
    rw [resultOnProbe]
    apply (hTest A a).isSeparatedFor.ext
    intro B b hb
    rw [yonedaEquiv_naturality, hglue _ b hb]
    have h := ht (affineYoneda.map b ≫ a) hb
    change (affineYoneda.map b ≫ a) ≫ t = x (affineYoneda.map b ≫ a) hb at h
    exact congrArg yonedaEquiv ((Category.assoc _ _ _).symm.trans h)

end OMA.S_mo_177933

theorem OMA.solution : type_of% @OMA.S_mo_177933.main := by
  intro X
  exact ⟨fun ⟨hCover, hSheaf⟩ ↦ ⟨OMA.S_mo_177933.ofRepresentableSheaf X hSheaf, hCover⟩,
    fun ⟨hSheaf, hCover⟩ ↦ ⟨hCover, OMA.S_mo_177933.toRepresentableSheaf X hSheaf⟩⟩
