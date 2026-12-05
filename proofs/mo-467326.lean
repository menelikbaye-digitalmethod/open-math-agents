import OMAStatements.S_mo_467326

open CategoryTheory CategoryTheory.Limits

universe v u w

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]

private theorem denominators {I : Type w} [Fintype I] {X : I → C} {Y : C}
    (f : ∀ i, W.Q.obj (X i) ⟶ W.Q.obj Y) :
    ∃ (Z : C) (s : Y ⟶ Z), W s ∧ ∀ i, ∃ p : X i ⟶ Z, f i ≫ W.Q.map s = W.Q.map p := by
  classical
  suffices ∀ A : Finset I, ∃ (Z : C) (s : Y ⟶ Z), W s ∧
      ∀ i ∈ A, ∃ p : X i ⟶ Z, f i ≫ W.Q.map s = W.Q.map p by
    obtain ⟨Z,s,hs,h⟩ := this Finset.univ
    exact ⟨Z,s,hs,fun i => h i (Finset.mem_univ _)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨Y,𝟙 Y,W.id_mem _,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨Z,s,hs,h⟩ := ih
    obtain ⟨φ,hφ⟩ := Localization.exists_leftFraction W.Q W (f i ≫ W.Q.map s)
    refine ⟨_,s ≫ φ.s,W.comp_mem _ _ hs φ.hs,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · refine ⟨φ.f, ?_⟩
      rw [W.Q.map_comp, ← Category.assoc, hφ, φ.map_comp_map_s]
    · obtain ⟨p,hp⟩ := h j hj
      exact ⟨p ≫ φ.s, by rw [W.Q.map_comp, W.Q.map_comp, ← Category.assoc, hp]⟩

private theorem equalize {I : Type w} [Fintype I] {X : I → C} {Y : C}
    (f g : ∀ i, X i ⟶ Y) (he : ∀ i, W.Q.map (f i) = W.Q.map (g i)) :
    ∃ (Z : C) (s : Y ⟶ Z), W s ∧ ∀ i, f i ≫ s = g i ≫ s := by
  classical
  suffices ∀ A : Finset I, ∃ (Z : C) (s : Y ⟶ Z), W s ∧ ∀ i ∈ A, f i ≫ s = g i ≫ s by
    obtain ⟨Z,s,hs,h⟩ := this Finset.univ
    exact ⟨Z,s,hs,fun i => h i (Finset.mem_univ _)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨Y,𝟙 Y,W.id_mem _,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨Z,s,hs,h⟩ := ih
    obtain ⟨Z',t,ht,he'⟩ := (W.map_eq_iff_postcomp W.Q (f i ≫ s) (g i ≫ s)).mp
      (by simp only [W.Q.map_comp,he])
    refine ⟨Z',s ≫ t,W.comp_mem _ _ hs ht,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa only [Category.assoc] using he'
    · rw [←Category.assoc, h j hj, Category.assoc]

private theorem jointly_epi {J : Type} [SmallCategory J] [FinCategory J] {F : J ⥤ C}
    {c : Cocone F} (hc : IsColimit c) {Y : C} (u v : W.Q.obj c.pt ⟶ W.Q.obj Y)
    (h : ∀ j, W.Q.map (c.ι.app j) ≫ u = W.Q.map (c.ι.app j) ≫ v) : u = v := by
  obtain ⟨φ, hu, hv⟩ := Localization.exists_leftFraction₂ W.Q W u v
  have he (j : J) : W.Q.map (c.ι.app j ≫ φ.f) = W.Q.map (c.ι.app j ≫ φ.f') := by
    have hh := congrArg (fun z => z ≫ W.Q.map φ.s) (h j)
    simpa only [hu, hv, Category.assoc, φ.fst.map_comp_map_s, φ.snd.map_comp_map_s,
      W.Q.map_comp] using hh
  obtain ⟨Z,t,ht,he'⟩ := equalize W _ _ he
  have eq : φ.f ≫ t = φ.f' ≫ t := hc.hom_ext fun j => by simpa only [Category.assoc] using he' j
  have eq' := (W.map_eq_iff_postcomp W.Q φ.f φ.f').mpr ⟨Z,t,ht,eq⟩
  letI : IsIso (W.Q.map φ.s) := Localization.inverts W.Q W _ φ.hs
  rw [← cancel_mono (W.Q.map φ.s),hu,hv]
  exact (φ.fst.map_comp_map_s W.Q _).trans (eq'.trans (φ.snd.map_comp_map_s W.Q _).symm)

theorem OMA.solution : type_of% @OMA.S_mo_467326.main := by
  intro C cat W hw
  classical
  constructor
  intro J cj fj
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨IsColimit.ofExistsUnique (fun d => ?_)⟩
  let Y : C := d.pt.as.obj
  let leg (j : J) : W.Q.obj (F.obj j) ⟶ W.Q.obj Y := d.ι.app j
  obtain ⟨Z,s,hs,h⟩ := denominators W leg
  choose p hp using h
  let I := Σ i : J, Σ j : J, i ⟶ j
  let lhs (a : I) := F.map a.2.2 ≫ p a.2.1
  let rhs (a : I) := p a.1
  have he (a : I) : W.Q.map (lhs a) = W.Q.map (rhs a) := by
    dsimp [lhs,rhs]
    rw [W.Q.map_comp, ← hp, ← hp, ← Category.assoc]
    exact congrArg (fun z => z ≫ W.Q.map s) (d.w a.2.2)
  obtain ⟨Z',t,ht,he'⟩ := equalize W lhs rhs he
  let d' : Cocone F :=
    { pt := Z'
      ι := { app := fun j => p j ≫ t
             naturality := fun {i j} f => by simpa [lhs,rhs] using he' ⟨i,j,f⟩ } }
  letI : IsIso (W.Q.map (s ≫ t)) := Localization.inverts W.Q W _ (W.comp_mem _ _ hs ht)
  let m := W.Q.map (hc.desc d') ≫ inv (W.Q.map (s ≫ t))
  have hm (j : J) : W.Q.map (c.ι.app j) ≫ m = leg j := by
    rw [← cancel_mono (W.Q.map (s ≫ t))]
    simp only [m, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← W.Q.map_comp, hc.fac]
    change W.Q.map (p j ≫ t) = leg j ≫ W.Q.map (s ≫ t)
    rw [W.Q.map_comp,W.Q.map_comp,←Category.assoc,hp]
  exact ⟨m,hm,fun z hz => jointly_epi W hc z m (fun j => (hz j).trans (hm j).symm)⟩
