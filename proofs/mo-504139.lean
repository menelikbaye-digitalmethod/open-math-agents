import OMAStatements.S_mo_504139

open CategoryTheory OMA.S_mo_504139
open scoped unitInterval

private abbrev Line : TopCat.{0} := TopCat.of ℝ
private abbrev Point : TopCat.{0} := TopCat.of PUnit

private abbrev step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private abbrev drop : Line ⟶ Point := TopCat.const PUnit.unit

private abbrev twoDiag {A B : TopCat.{0}} (g : A ⟶ B) : Fin 2 ⥤ TopCat.{0} where
  obj
    | ⟨0, _⟩ => A
    | ⟨1, _⟩ => B
  map {i j} f :=
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 𝟙 A
    | ⟨0, _⟩, ⟨1, _⟩ => g
    | ⟨1, _⟩, ⟨0, _⟩ => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (leOfHom f))
    | ⟨1, _⟩, ⟨1, _⟩ => 𝟙 B
  map_id i := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  map_comp {i j k} f h := by
    match i, j, k with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact (Category.id_comp _).symm
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact (Category.id_comp _).symm
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (leOfHom h))
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact (Category.comp_id _).symm
    | ⟨1, _⟩, ⟨0, _⟩, _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (leOfHom f))
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (leOfHom h))
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact (Category.id_comp _).symm

private def twoHomTo {A B : TopCat.{0}} {g : A ⟶ B} {X : Fin 2 ⥤ TopCat.{0}}
    (u₀ : A ⟶ X.obj 0) (u₁ : B ⟶ X.obj 1) (h : g ≫ u₁ = u₀ ≫ X.map step) :
    twoDiag g ⟶ X where
  app
    | ⟨0, _⟩ => u₀
    | ⟨1, _⟩ => u₁
  naturality {i j} f := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have hf : f = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
      subst hf
      change 𝟙 A ≫ u₀ = u₀ ≫ X.map (𝟙 0)
      simp
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hf : f = step := Subsingleton.elim _ _
      subst hf
      exact h
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (leOfHom f))
    | ⟨1, _⟩, ⟨1, _⟩ =>
      have hf : f = 𝟙 (1 : Fin 2) := Subsingleton.elim _ _
      subst hf
      change 𝟙 B ≫ u₁ = u₁ ≫ X.map (𝟙 1)
      simp

private abbrev collapse : Fin 2 ⥤ TopCat.{0} := twoDiag drop

private abbrev identityDiagram : Fin 2 ⥤ TopCat.{0} := twoDiag (𝟙 Line)

private theorem naturalAt {F G : Fin 2 ⥤ TopCat.{0}} (α : F ⟶ G) (x : F.obj 0) :
    α.app 1 (F.map step x) = G.map step (α.app 0 x) :=
  congrArg (fun (f : F.obj 0 ⟶ G.obj 1) => f x) (α.naturality step)

private def arrowHomotopy {F G : Fin 2 ⥤ TopCat.{0}} {α β : F ⟶ G}
    (h₀ : (α.app 0).hom.Homotopy (β.app 0).hom)
    (h₁ : (α.app 1).hom.Homotopy (β.app 1).hom)
    (h : ∀ (t : I) (x : F.obj 0), G.map step (h₀ (t, x)) = h₁ (t, F.map step x)) :
    DiagramHomotopy α β where
  app
    | ⟨0, _⟩ => h₀
    | ⟨1, _⟩ => h₁
  naturality {i j} f t x := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have hf : f = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
      subst hf
      simp
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hf : f = step := Subsingleton.elim _ _
      subst hf
      exact h t x
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (leOfHom f))
    | ⟨1, _⟩, ⟨1, _⟩ =>
      have hf : f = 𝟙 (1 : Fin 2) := Subsingleton.elim _ _
      subst hf
      simp

private theorem collapse_lifts : LiftsUpToHomotopy collapse := by
  intro X Y θ φ hθ
  rcases hθ (0 : Fin 2) with ⟨s, -, ⟨K⟩⟩
  let y₀ : Y.obj 0 := φ.app 0 (0 : ℝ)
  let x₀ : X.obj 0 := s y₀
  let ξ : collapse ⟶ X :=
    twoHomTo (TopCat.const x₀) (TopCat.const (X.map step x₀)) (by
      apply TopCat.hom_ext
      exact ContinuousMap.ext (fun _ => rfl))
  let η : collapse ⟶ Y :=
    twoHomTo (TopCat.const y₀) (φ.app 1) (by
      apply TopCat.hom_ext
      exact ContinuousMap.ext (fun _ => naturalAt φ (0 : ℝ)))
  let K₀ : ((ξ ≫ θ).app 0).hom.Homotopy (η.app 0).hom :=
    { toFun := fun tx => K (tx.1, y₀)
      continuous_toFun := K.continuous.comp (continuous_fst.prodMk continuous_const)
      map_zero_left := fun _ => K.apply_zero y₀
      map_one_left := fun _ => K.apply_one y₀ }
  let K₁ : ((ξ ≫ θ).app 1).hom.Homotopy (η.app 1).hom :=
    { toFun := fun tx => Y.map step (K (tx.1, y₀))
      continuous_toFun := (Y.map step).hom.continuous.comp
        (K.continuous.comp (continuous_fst.prodMk continuous_const))
      map_zero_left := by
        intro x
        change Y.map step (K (0, y₀)) = θ.app 1 (X.map step x₀)
        rw [K.apply_zero]
        exact (naturalAt θ x₀).symm
      map_one_left := by
        intro x
        cases x
        change Y.map step (K (1, y₀)) = φ.app 1 PUnit.unit
        rw [K.apply_one]
        exact (naturalAt φ (0 : ℝ)).symm }
  let L₀ : (η.app 0).hom.Homotopy (φ.app 0).hom :=
    { toFun := fun (tx : I × ℝ) => φ.app 0 ((tx.1 : ℝ) * tx.2)
      continuous_toFun := (φ.app 0).hom.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
      map_zero_left := by
        intro (x : ℝ)
        change φ.app 0 ((0 : ℝ) * x) = φ.app 0 (0 : ℝ)
        rw [zero_mul]
      map_one_left := by
        intro (x : ℝ)
        change φ.app 0 ((1 : ℝ) * x) = φ.app 0 x
        rw [one_mul] }
  let L₁ : (η.app 1).hom.Homotopy (φ.app 1).hom :=
    ContinuousMap.Homotopy.refl _
  refine ⟨ξ, ⟨arrowHomotopy (α := ξ ≫ θ) (β := φ) (K₀.trans L₀) (K₁.trans L₁) ?_⟩⟩
  intro t x
  simp only [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · rfl
  · change Y.map step (φ.app 0 _) = φ.app 1 PUnit.unit
    exact (naturalAt φ _).symm

private abbrev projection : identityDiagram ⟶ collapse :=
  twoHomTo (𝟙 Line) drop (by
    apply TopCat.hom_ext
    exact ContinuousMap.ext (fun _ => rfl))

private def lineContraction :
    (TopCat.const (0 : ℝ) : Line ⟶ Line).hom.Homotopy (TopCat.Hom.hom (𝟙 Line)) where
  toFun := fun tx => (tx.1 : ℝ) * tx.2
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  map_zero_left := by
    intro x
    change (0 : ℝ) * x = 0
    exact zero_mul x
  map_one_left := by
    intro x
    change (1 : ℝ) * x = x
    exact one_mul x

private theorem projection_equivalence (i : Fin 2) : IsHomotopyEquivalence (projection.app i) := by
  match i with
  | ⟨0, _⟩ =>
    change IsHomotopyEquivalence (𝟙 Line)
    refine ⟨𝟙 Line, ?_⟩
    simp only [Category.id_comp]
    exact ⟨ContinuousMap.Homotopic.refl _, ContinuousMap.Homotopic.refl _⟩
  | ⟨1, _⟩ =>
    change IsHomotopyEquivalence drop
    refine ⟨TopCat.const (0 : ℝ), ⟨lineContraction⟩, ⟨?_⟩⟩
    exact
      { toFun := fun _ => PUnit.unit
        continuous_toFun := continuous_const
        map_zero_left := fun _ => Subsingleton.elim _ _
        map_one_left := fun _ => Subsingleton.elim _ _ }

private theorem projection_fibration (i : Fin 2) : IsFibration (projection.app i) := by
  match i with
  | ⟨0, _⟩ =>
    change IsFibration (𝟙 Line)
    intro Z l H h
    exact ⟨H, fun z => (h z).symm, fun _ _ => rfl⟩
  | ⟨1, _⟩ =>
    change IsFibration drop
    intro Z l H _
    exact ⟨⟨fun tz => l tz.2, l.hom.continuous.comp continuous_snd⟩,
      fun _ => rfl, fun _ _ => Subsingleton.elim _ _⟩

private theorem collapse_not_cofibrant : ¬ ProjectivelyCofibrant collapse := by
  intro hc
  obtain ⟨ξ, hξ⟩ := hc identityDiagram collapse projection (𝟙 collapse)
    projection_equivalence projection_fibration
  have h₀ (x : ℝ) : ξ.app 0 x = x :=
    congrArg (fun (α : collapse ⟶ collapse) => α.app 0 x) hξ
  have h₁ (x : ℝ) : ξ.app 1 PUnit.unit = ξ.app 0 x := naturalAt ξ x
  have h01 : (0 : ℝ) = (1 : ℝ) := (h₀ 0).symm.trans ((h₁ 0).symm.trans ((h₁ 1).trans (h₀ 1)))
  exact zero_ne_one h01

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504139.main) := by
  intro h
  exact collapse_not_cofibrant (h (Fin 2) collapse collapse_lifts)
