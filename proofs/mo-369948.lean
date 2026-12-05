import OMAStatements.S_mo_369948

open CategoryTheory

private lemma leftKanExtension_coyoneda_of_retract
    {A B : Type} [SmallCategory A] [Category.{0} B]
    (i : A ⥤ B) [i.Full] (b : B) (a : A) (hR : Retract b (i.obj a)) :
    (coyoneda.obj (Opposite.op b)).IsLeftKanExtension
      (𝟙 (i ⋙ coyoneda.obj (Opposite.op b))) := by
  have huniq : ∀ y : Functor.LeftExtension i (i ⋙ coyoneda.obj (Opposite.op b)),
      Unique (Functor.LeftExtension.mk (coyoneda.obj (Opposite.op b))
        (𝟙 (i ⋙ coyoneda.obj (Opposite.op b))) ⟶ y) := by
    intro y
    let G : B ⥤ Type := y.right
    let β : i ⋙ coyoneda.obj (Opposite.op b) ⟶ i ⋙ G := y.hom
    let ξ : G.obj b := G.map hR.r (β.app a hR.i)
    let φ : coyoneda.obj (Opposite.op b) ⟶ G := coyonedaEquiv.symm ξ
    have hfac : 𝟙 (i ⋙ coyoneda.obj (Opposite.op b)) ≫ Functor.whiskerLeft i φ = β := by
      ext a' f
      dsimp [φ, ξ]
      have hnat := ConcreteCategory.congr_hom (β.naturality (i.preimage (hR.r ≫ f))) hR.i
      dsimp at hnat
      rw [i.map_preimage] at hnat
      have hre : hR.i ≫ hR.r ≫ f = f := by
        rw [← Category.assoc, hR.retract, Category.id_comp]
      rw [hre] at hnat
      rw [← Functor.map_comp_apply, ← hnat]
    refine ⟨⟨StructuredArrow.homMk φ hfac⟩, fun ψ => ?_⟩
    ext1
    apply coyonedaEquiv.injective
    let ψr : coyoneda.obj (Opposite.op b) ⟶ G := ψ.right
    have hw : ψr.app (i.obj a) hR.i = β.app a hR.i := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app ψ.w a) hR.i
      dsimp [Functor.LeftExtension.mk] at h
      exact h
    have hmap : G.map hR.i (ψr.app b (𝟙 b)) = ψr.app (i.obj a) hR.i := by
      have h := ConcreteCategory.congr_hom (ψr.naturality hR.i) (𝟙 b)
      dsimp [ψr] at h
      rw [Category.id_comp] at h
      exact h.symm
    have hξ : ψr.app b (𝟙 b) = ξ := by
      calc ψr.app b (𝟙 b)
          = G.map (𝟙 b) (ψr.app b (𝟙 b)) := by simp
        _ = G.map (hR.i ≫ hR.r) (ψr.app b (𝟙 b)) := by rw [hR.retract]
        _ = G.map hR.r (G.map hR.i (ψr.app b (𝟙 b))) := by
            rw [Functor.map_comp_apply]
        _ = G.map hR.r (β.app a hR.i) := by rw [hmap, hw]
    exact hξ.trans (coyonedaEquiv.apply_symm_apply ξ).symm
  exact ⟨⟨@Limits.IsInitial.ofUnique _ _ _ huniq⟩⟩

private lemma retract_of_leftKanExtension_coyoneda
    {A B : Type} [SmallCategory A] [Category.{0} B]
    (i : A ⥤ B) (b : B)
    (α : i ⋙ coyoneda.obj (Opposite.op b) ⟶ i ⋙ coyoneda.obj (Opposite.op b))
    [(coyoneda.obj (Opposite.op b)).IsLeftKanExtension α] :
    ∃ a : A, Nonempty (Retract b (i.obj a)) := by
  let G : B ⥤ Type :=
    { obj x := { h : b ⟶ x // ∃ a : A, ∃ f : b ⟶ i.obj a, ∃ g : i.obj a ⟶ x, f ≫ g = h }
      map k := TypeCat.ofHom fun p =>
        ⟨p.1 ≫ k, let ⟨a, f, g, hfg⟩ := p.2; ⟨a, f, g ≫ k, by rw [← Category.assoc, hfg]⟩⟩
      map_id _ := by ext p; simp
      map_comp _ _ := by ext p; simp }
  let ι : G ⟶ coyoneda.obj (Opposite.op b) :=
    { app _ := TypeCat.ofHom fun p => p.1
      naturality _ _ _ := rfl }
  let β : i ⋙ coyoneda.obj (Opposite.op b) ⟶ i ⋙ G :=
    { app a := TypeCat.ofHom fun h => ⟨α.app a h, a, α.app a h, 𝟙 (i.obj a), Category.comp_id _⟩
      naturality a₁ a₂ k := by
        ext h
        apply Subtype.ext
        dsimp [G]
        exact ConcreteCategory.congr_hom (α.naturality k) h }
  let σ : coyoneda.obj (Opposite.op b) ⟶ G :=
    (coyoneda.obj (Opposite.op b)).descOfIsLeftKanExtension α G β
  have hsec : σ ≫ ι = 𝟙 (coyoneda.obj (Opposite.op b)) := by
    apply (coyoneda.obj (Opposite.op b)).hom_ext_of_isLeftKanExtension α
    calc α ≫ Functor.whiskerLeft i (σ ≫ ι)
        = (α ≫ Functor.whiskerLeft i σ) ≫ Functor.whiskerLeft i ι := by
            rw [Functor.whiskerLeft_comp, Category.assoc]
      _ = β ≫ Functor.whiskerLeft i ι := by
            rw [(coyoneda.obj (Opposite.op b)).descOfIsLeftKanExtension_fac]
      _ = α := by ext a h; rfl
      _ = α ≫ Functor.whiskerLeft i (𝟙 (coyoneda.obj (Opposite.op b))) := by
            rw [Functor.whiskerLeft_id', Category.comp_id]
  have h1 : (σ.app b (𝟙 b)).1 = 𝟙 b := by
    simpa [ι] using ConcreteCategory.congr_hom (NatTrans.congr_app hsec b) (𝟙 b)
  obtain ⟨a, f, g, hfg⟩ := (σ.app b (𝟙 b)).2
  exact ⟨a, ⟨⟨f, g, hfg.trans h1⟩⟩⟩

private lemma rightKanExtension_coyoneda_of_isDense
    {A B : Type} [SmallCategory A] [Category.{0} B]
    (i : A ⥤ B) [i.op.IsDense] (b : B) :
    (coyoneda.obj (Opposite.op b)).IsRightKanExtension
      (𝟙 (i ⋙ coyoneda.obj (Opposite.op b))) := by
  have huniq : ∀ y : Functor.RightExtension i (i ⋙ coyoneda.obj (Opposite.op b)),
      Unique (y ⟶ Functor.RightExtension.mk (coyoneda.obj (Opposite.op b))
        (𝟙 (i ⋙ coyoneda.obj (Opposite.op b)))) := by
    intro y
    let G : B ⥤ Type := y.left
    let β : i ⋙ G ⟶ i ⋙ coyoneda.obj (Opposite.op b) := y.hom
    let c (x : B) (s : G.obj x) :
        Limits.Cocone (CostructuredArrow.proj i.op (Opposite.op x) ⋙ i.op) :=
      { pt := Opposite.op b
        ι :=
          { app g := (β.app g.left.unop (G.map g.hom.unop s)).op
            naturality g₁ g₂ φ := by
              apply Quiver.Hom.unop_inj
              dsimp [CostructuredArrow.proj]
              rw [Category.id_comp]
              change β.app g₂.left.unop (G.map g₂.hom.unop s) ≫ i.map φ.left.unop =
                β.app g₁.left.unop (G.map g₁.hom.unop s)
              have hnat := ConcreteCategory.congr_hom
                (β.naturality φ.left.unop) (G.map g₂.hom.unop s)
              dsimp at hnat
              rw [← hnat]
              have hw : g₂.hom.unop ≫ i.map φ.left.unop = g₁.hom.unop := by
                have := congr_arg Quiver.Hom.unop (CostructuredArrow.w φ)
                simpa using this
              rw [← hw]
              simp } }
    let γapp (x : B) (s : G.obj x) : b ⟶ x :=
      ((i.op.denseAt (Opposite.op x)).desc (c x s)).unop
    have hγ : ∀ {x : B} (s : G.obj x) {a : A} (u : x ⟶ i.obj a),
        γapp x s ≫ u = β.app a (G.map u s) := by
      intro x s a u
      have hfac1 : (𝟙 (Opposite.op (i.obj a)) ≫ u.op) ≫
          (i.op.denseAt (Opposite.op x)).desc (c x s) = (β.app a (G.map u s)).op :=
        (i.op.denseAt (Opposite.op x)).fac (c x s) (CostructuredArrow.mk u.op)
      rw [Category.id_comp] at hfac1
      apply Quiver.Hom.op_inj
      rw [op_comp]
      exact hfac1
    let γ : G ⟶ coyoneda.obj (Opposite.op b) :=
      { app x := TypeCat.ofHom (γapp x)
        naturality x₁ x₂ f := by
          ext s
          apply Quiver.Hom.op_inj
          apply (i.op.denseAt (Opposite.op x₂)).hom_ext'
          intro a φ
          apply Quiver.Hom.unop_inj
          dsimp [Functor.LeftExtension.mk]
          simp only [Category.comp_id]
          change γapp x₂ (G.map f s) ≫ φ.unop = (γapp x₁ s ≫ f) ≫ φ.unop
          rw [Category.assoc, hγ, hγ]
          simp }
    have hfac : Functor.whiskerLeft i γ ≫ 𝟙 (i ⋙ coyoneda.obj (Opposite.op b)) = β := by
      ext a s
      have h1 := hγ s (𝟙 (i.obj a))
      simpa [γ] using h1
    refine ⟨⟨CostructuredArrow.homMk γ hfac⟩, fun ψ => ?_⟩
    ext1
    ext x s
    apply Quiver.Hom.op_inj
    apply (i.op.denseAt (Opposite.op x)).hom_ext'
    intro a φ
    apply Quiver.Hom.unop_inj
    dsimp [Functor.LeftExtension.mk]
    simp only [Category.comp_id]
    have hψnat : (ψ.left.app x s : b ⟶ x) ≫ φ.unop =
        ψ.left.app (i.obj a.unop) (G.map φ.unop s) := by
      have h := ConcreteCategory.congr_hom (ψ.left.naturality φ.unop) s
      dsimp [Functor.RightExtension.mk, coyoneda] at h
      exact h.symm
    have hψfac : ψ.left.app (i.obj a.unop) (G.map φ.unop s) =
        β.app a.unop (G.map φ.unop s) := by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app ψ.w a.unop) (G.map φ.unop s)
      dsimp [Functor.RightExtension.mk] at h
      exact h
    change (ψ.left.app x s : b ⟶ x) ≫ φ.unop = γ.app x s ≫ φ.unop
    rw [hψnat, hψfac]
    exact (hγ s φ.unop).symm
  exact ⟨⟨@Limits.IsTerminal.ofUnique _ _ _ huniq⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_369948.main := by
  constructor
  · intro A B _ _ i _ _ b L' α _
    constructor
    · rintro ⟨e⟩
      let α' : i ⋙ coyoneda.obj (Opposite.op b) ⟶ i ⋙ coyoneda.obj (Opposite.op b) :=
        α ≫ Functor.whiskerLeft i e.hom
      have : (coyoneda.obj (Opposite.op b)).IsLeftKanExtension α' :=
        Functor.isLeftKanExtension_of_iso e α α' rfl
      exact retract_of_leftKanExtension_coyoneda i b α'
    · rintro ⟨a, ⟨hR⟩⟩
      have := leftKanExtension_coyoneda_of_retract i b a hR
      exact ⟨Functor.leftKanExtensionUnique L' α (coyoneda.obj (Opposite.op b)) (𝟙 _)⟩
  · intro A B _ _ i _ _ _ b R' α _
    have := rightKanExtension_coyoneda_of_isDense i b
    exact ⟨Functor.rightKanExtensionUnique R' α (coyoneda.obj (Opposite.op b)) (𝟙 _)⟩
