import OMAStatements.S_mo_128069

open CategoryTheory

universe u

namespace OMA.P_mo_128069

theorem zmono {D : Type u} [SmallCategory D] (K : GrothendieckTopology D)
    {X Y : Sheaf K (Type u)} (g : X ⟶ Y) [Mono g] :
    Mono ((Sheaf.composeAndSheafify K AddCommGrpCat.free.{u}).map g) := by
  have h1 : Mono ((sheafToPresheaf K (Type u)).map g) := Functor.map_mono _ g
  have h2 : Mono (((Functor.whiskeringRight Dᵒᵖ (Type u) AddCommGrpCat.{u}).obj
      AddCommGrpCat.free).map ((sheafToPresheaf K (Type u)).map g)) := by
    apply NatTrans.mono_of_mono_app
  exact Functor.map_mono (presheafToSheaf K AddCommGrpCat.{u}) _

theorem key {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [u.IsContinuous J K]
    (L : Sheaf J (Type u) ⥤ Sheaf K (Type u))
    (adj : L ⊣ u.sheafPushforwardContinuous (Type u) J K)
    [Limits.PreservesFiniteLimits L]
    (F : Sheaf K AddCommGrpCat.{u}) [Injective F] {V W : C} (j : V ⟶ W) [Mono j] :
    Function.Surjective
      ((((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F).obj.map j.op).hom) := by
  obtain ⟨Z, adjZ, hZ⟩ : ∃ (Z : Sheaf K (Type u) ⥤ Sheaf K AddCommGrpCat.{u})
      (_ : Z ⊣ sheafCompose K (forget AddCommGrpCat.{u})),
      ∀ {X Y : Sheaf K (Type u)} (g : X ⟶ Y), Mono g → Mono (Z.map g) :=
    ⟨_, Sheaf.adjunction K AddCommGrpCat.adj, fun g hg => zmono K g⟩
  have adjS := sheafificationAdjunction J (Type u)
  let E : ∀ c : C, (Z.obj (L.obj ((presheafToSheaf J (Type u)).obj (yoneda.obj c))) ⟶ F) →
      (F.obj.obj (Opposite.op (u.obj c))) := fun c ψ =>
    yonedaEquiv (adjS.homEquiv _ _ (adj.homEquiv _ _ (adjZ.homEquiv _ _ ψ)))
  have hE : ∀ c : C, Function.Surjective (E c) := fun c =>
    yonedaEquiv.surjective.comp ((adjS.homEquiv _ _).surjective.comp
      ((adj.homEquiv _ _).surjective.comp (adjZ.homEquiv _ _).surjective))
  have hmono : Mono (Z.map (L.map ((presheafToSheaf J (Type u)).map (yoneda.map j)))) := by
    have h1 : Mono (yoneda.map j) := inferInstance
    have h2 : Mono ((presheafToSheaf J (Type u)).map (yoneda.map j)) :=
      Functor.map_mono (presheafToSheaf J (Type u)) _
    have h3 : Mono (L.map ((presheafToSheaf J (Type u)).map (yoneda.map j))) :=
      Functor.map_mono L _
    exact hZ _ h3
  have hnat : ∀ ψ : Z.obj (L.obj ((presheafToSheaf J (Type u)).obj (yoneda.obj W))) ⟶ F,
      E V (Z.map (L.map ((presheafToSheaf J (Type u)).map (yoneda.map j))) ≫ ψ) =
        (F.obj.map (u.map j).op).hom (E W ψ) := by
    intro ψ
    simp only [E, Adjunction.homEquiv_naturality_left]
    exact (yonedaEquiv_naturality
      (adjS.homEquiv _ _ (adj.homEquiv _ _ (adjZ.homEquiv _ _ ψ))) j).symm
  intro x
  obtain ⟨φ, hφ⟩ := hE V x
  refine ⟨E W (Injective.factorThru φ
    (Z.map (L.map ((presheafToSheaf J (Type u)).map (yoneda.map j))))), ?_⟩
  have := hnat (Injective.factorThru φ
    (Z.map (L.map ((presheafToSheaf J (Type u)).map (yoneda.map j)))))
  rw [Injective.comp_factorThru, hφ] at this
  exact this.symm

end OMA.P_mo_128069

theorem OMA.solution : type_of% @OMA.S_mo_128069.main := by
  intro C _ D _ J K u _ hu F hF V W j hj
  obtain ⟨L, ⟨adj⟩, hL⟩ := hu
  exact OMA.P_mo_128069.key J K u L adj F j
