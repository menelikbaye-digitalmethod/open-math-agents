import OMAStatements.S_mo_497244

namespace OMA.P_mo_497244

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {J : Type u₁} [Category.{v₁} J] {I : Type u₂} [Category.{v₂} I]
    {C : Type u₃} [Category.{v₃} C] (p : J ⥤ I) [p.IsPreFibered] (F : J ⥤ C)
    [∀ i : I, HasLimit (Fiber.fiberInclusion (p := p) (S := i) ⋙ F)]

/-- Any morphism over `f` factors through the chosen Cartesian lift by a vertical morphism,
so the projections of the fiberwise limit over the source are compatible with it. -/
lemma K {i i' : I} (f : i ⟶ i') {a : J} (ha : p.obj a = i) {b : J} (hb : p.obj b = i')
    (φ : a ⟶ b) (hφ : p.IsHomLift f φ) :
    limit.π (Fiber.fiberInclusion (p := p) (S := i) ⋙ F) (Fiber.mk ha) ≫ F.map φ =
      limit.π (Fiber.fiberInclusion (p := p) (S := i) ⋙ F)
        (Fiber.mk (IsPreFibered.pullbackObj_proj hb f)) ≫
        F.map (IsPreFibered.pullbackMap hb f) := by
  have := hφ
  have h := limit.w (Fiber.fiberInclusion (p := p) (S := i) ⋙ F)
    (Fiber.homMk p i (IsCartesian.map p f (IsPreFibered.pullbackMap hb f) φ))
  have e : IsCartesian.map p f (IsPreFibered.pullbackMap hb f) φ ≫
      IsPreFibered.pullbackMap hb f = φ := IsCartesian.fac p f _ φ
  have key : F.map φ = F.map (IsCartesian.map p f (IsPreFibered.pullbackMap hb f) φ) ≫
      F.map (IsPreFibered.pullbackMap hb f) := by rw [← F.map_comp, e]
  exact (whisker_eq _ key).trans ((Category.assoc _ _ _).symm.trans (eq_whisker h _))

/-- Naturality of the cone used to define the functor of fiberwise limits on morphisms. -/
lemma coneNat {i i' : I} (f : i ⟶ i') {b b' : J} (hb : p.obj b = i') (hb' : p.obj b' = i')
    (β : b ⟶ b') (hβ : p.IsHomLift (𝟙 i') β) :
    (limit.π (Fiber.fiberInclusion (p := p) (S := i) ⋙ F)
        (Fiber.mk (IsPreFibered.pullbackObj_proj hb f)) ≫
        F.map (IsPreFibered.pullbackMap hb f)) ≫ F.map β =
    limit.π (Fiber.fiberInclusion (p := p) (S := i) ⋙ F)
        (Fiber.mk (IsPreFibered.pullbackObj_proj hb' f)) ≫
        F.map (IsPreFibered.pullbackMap hb' f) := by
  have h := K p F f (IsPreFibered.pullbackObj_proj hb f) hb'
    (IsPreFibered.pullbackMap hb f ≫ β) inferInstance
  exact (Category.assoc _ _ _).trans ((whisker_eq _ (F.map_comp _ _).symm).trans h)

/-- The functor of fiberwise limits exists. -/
lemma exG : ∃ (G : I ⥤ C)
    (t : ∀ i : I, (Functor.const (p.Fiber i)).obj (G.obj i) ⟶
      Functor.Fiber.fiberInclusion ⋙ F),
    (∀ i : I, Nonempty (IsLimit (Cone.mk (G.obj i) (t i)))) ∧
    (∀ (i i' : I) (f : i ⟶ i') (a : p.Fiber i) (b : p.Fiber i')
      (φ : Fiber.fiberInclusion.obj a ⟶ Fiber.fiberInclusion.obj b),
      p.IsHomLift f φ → (t i).app a ≫ F.map φ = G.map f ≫ (t i').app b) := by
  refine ⟨{ obj := fun i => limit (Fiber.fiberInclusion (p := p) (S := i) ⋙ F)
            map := fun {i i'} f => limit.lift (Fiber.fiberInclusion (p := p) (S := i') ⋙ F)
              (Cone.mk (limit (Fiber.fiberInclusion (p := p) (S := i) ⋙ F))
                { app := fun b =>
                    limit.π (Fiber.fiberInclusion (p := p) (S := i) ⋙ F)
                      (Fiber.mk (IsPreFibered.pullbackObj_proj b.2 f)) ≫
                      F.map (IsPreFibered.pullbackMap b.2 f)
                  naturality := fun b b' β =>
                    (Category.id_comp _).trans (coneNat p F f b.2 b'.2 β.1 β.2).symm })
            map_id := ?_
            map_comp := ?_ },
    fun i => (limit.cone _).π, fun i => ⟨limit.isLimit _⟩, ?_⟩
  · intro i
    apply limit.hom_ext
    intro b
    refine (limit.lift_π _ _).trans ?_
    have h := K p F (𝟙 i) b.2 b.2 (𝟙 b.1) (IsHomLift.id b.2)
    have e : F.map (𝟙 b.1) = 𝟙 _ := F.map_id _
    exact (h.symm.trans ((whisker_eq _ e).trans (Category.comp_id _))).trans
      (Category.id_comp _).symm
  · intro i i' i'' f g
    apply limit.hom_ext
    intro c
    rw [limit.lift_π, Category.assoc, limit.lift_π]
    dsimp only
    rw [limit.lift_π_assoc]
    dsimp only
    have h := K p F (f ≫ g)
      (IsPreFibered.pullbackObj_proj (IsPreFibered.pullbackObj_proj c.2 g) f) c.2
      (IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj c.2 g) f ≫
        IsPreFibered.pullbackMap c.2 g) inferInstance
    exact h.symm.trans ((whisker_eq _ (F.map_comp _ _)).trans (Category.assoc _ _ _).symm)
  · intro i i' f a b φ hφ
    have h := K p F f a.2 b.2 φ hφ
    dsimp only
    erw [limit.lift_π]
    exact h

end OMA.P_mo_497244

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor in
theorem OMA.solution : type_of% @OMA.S_mo_497244.main := by
  intro J _ I _ C _ p _ F _ _
  obtain ⟨G, t, hl, hc⟩ := OMA.P_mo_497244.exG p F
  refine ⟨G, t, hl, hc, ?_⟩
  have hl' : ∀ i : I, IsLimit (Cone.mk (G.obj i) (t i)) := fun i => (hl i).some
  -- the comparison maps `limit F ⟶ G.obj i`
  have hγ : ∀ i : I, ∃ γ : limit F ⟶ G.obj i,
      ∀ a : p.Fiber i, γ ≫ (t i).app a = limit.π F (Fiber.fiberInclusion.obj a) := fun i =>
    ⟨(hl' i).lift ((limit.cone F).whisker Fiber.fiberInclusion),
      fun a => (hl' i).fac ((limit.cone F).whisker Fiber.fiberInclusion) a⟩
  choose γ hγ using hγ
  have hnat : ∀ (i i' : I) (f : i ⟶ i'), γ i ≫ G.map f = γ i' := by
    intro i i' f
    apply (hl' i').hom_ext
    intro b
    have h := hc i i' f (Fiber.mk (IsPreFibered.pullbackObj_proj b.2 f)) b
      (IsPreFibered.pullbackMap b.2 f)
      (inferInstance : p.IsHomLift f (IsPreFibered.pullbackMap b.2 f))
    have h1 := hγ i (Fiber.mk (IsPreFibered.pullbackObj_proj b.2 f))
    have h2 := hγ i' b
    have h3 : limit.π F (IsPreFibered.pullbackObj b.2 f) ≫
        F.map (IsPreFibered.pullbackMap b.2 f) = limit.π F (Fiber.fiberInclusion.obj b) :=
      limit.w F _
    exact (Category.assoc _ _ _).trans ((whisker_eq (γ i) h.symm).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans (h3.trans h2.symm))))
  let cG : Cone G := ⟨limit F, ⟨γ, fun i i' f =>
    (Category.id_comp _).trans (hnat i i' f).symm⟩⟩
  have hw : ∀ (s : Cone G) (j j' : J) (φ : j ⟶ j'),
      (s.π.app (p.obj j) ≫ (t (p.obj j)).app (Fiber.mk rfl)) ≫ F.map φ =
        s.π.app (p.obj j') ≫ (t (p.obj j')).app (Fiber.mk rfl) := by
    intro s j j' φ
    have h := hc (p.obj j) (p.obj j') (p.map φ) (Fiber.mk rfl) (Fiber.mk rfl) φ
      (inferInstance : p.IsHomLift (p.map φ) φ)
    exact (Category.assoc _ _ _).trans ((whisker_eq (s.π.app (p.obj j)) h).trans
      ((Category.assoc _ _ _).symm.trans (eq_whisker (s.w (p.map φ)) _)))
  have hcG : IsLimit cG :=
    { lift := fun s => limit.lift F (Cone.mk s.pt
        { app := fun j => s.π.app (p.obj j) ≫ (t (p.obj j)).app (Fiber.mk rfl)
          naturality := fun j j' φ => (Category.id_comp _).trans (hw s j j' φ).symm })
      fac := fun s i => by
        apply (hl' i).hom_ext
        intro a
        obtain ⟨a, rfl⟩ := a
        refine (Category.assoc _ _ _).trans ?_
        refine (whisker_eq _ (hγ (p.obj a) (Fiber.mk rfl))).trans ?_
        exact limit.lift_π _ _
      uniq := fun s m hm => by
        apply limit.hom_ext
        intro j
        have h1 := hγ (p.obj j) (Fiber.mk rfl)
        have h2 : m ≫ γ (p.obj j) = s.π.app (p.obj j) := hm (p.obj j)
        rw [limit.lift_π]
        exact (whisker_eq m h1).symm.trans ((Category.assoc _ _ _).symm.trans
          (eq_whisker h2 _)) }
  have hG : HasLimit G := ⟨⟨⟨cG, hcG⟩⟩⟩
  refine ⟨hG, hcG.conePointUniqueUpToIso (limit.isLimit G), fun j => ?_⟩
  have h : (hcG.conePointUniqueUpToIso (limit.isLimit G)).hom ≫ limit.π G (p.obj j) =
      γ (p.obj j) :=
    IsLimit.conePointUniqueUpToIso_hom_comp hcG (limit.isLimit G) (p.obj j)
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker h _).trans
    (hγ (p.obj j) (Fiber.mk rfl)))
