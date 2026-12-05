import OMAStatements.S_mo_442242

open CategoryTheory Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_442242.main := by
  intro k _ K _ _ _ X Y p q f h
  let g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : Algebra.IsIntegral k K := IsAlgClosure.isAlgebraic.isIntegral
  have hY : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (pullback.fst q g) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have e1 : pullback.map p g q g f (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, h]) (by rw [Category.comp_id, Category.id_comp]) ≫
        pullback.snd q g = pullback.snd p g := by
    unfold pullback.map
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have e2 : pullback.map p g q g f (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, h]) (by rw [Category.comp_id, Category.id_comp]) ≫
        pullback.fst q g = pullback.fst p g ≫ f := by
    unfold pullback.map
    exact pullback.lift_fst _ _ _
  have hs : IsPullback (pullback.map p g q g f (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, h]) (by rw [Category.comp_id, Category.id_comp]) ≫
        pullback.snd q g) (pullback.fst p g) g (f ≫ q) := by
    rw [e1, h]
    exact (IsPullback.of_hasPullback p g).flip
  have hsq : IsPullback (pullback.map p g q g f (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, h]) (by rw [Category.comp_id, Category.id_comp]))
      (pullback.fst p g) (pullback.fst q g) f :=
    IsPullback.of_right hs e2 (IsPullback.of_hasPullback q g).flip
  exact MorphismProperty.iff_of_isPullback hsq hY
