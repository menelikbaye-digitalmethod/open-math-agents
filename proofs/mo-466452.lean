import OMAStatements.S_mo_466452

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_466452.main := by
  constructor
  · let Pt : Cat.{0, 0} := Cat.of (Discrete PUnit.{1})
    let I : Cat.{0, 0} := Cat.of WalkingIso.{0}
    let F : Pt ⟶ I := Cat.Hom.ofFunctor ((Functor.const (Discrete PUnit)).obj WalkingIso.zero)
    let G : Pt ⟶ I := Cat.Hom.ofFunctor ((Functor.const (Discrete PUnit)).obj WalkingIso.one)
    let comm : (𝟙 Pt ≫ F).toFunctor ≅ (𝟙 Pt ≫ G).toFunctor :=
      NatIso.ofComponents (fun _ => { hom := (), inv := () })
    refine ⟨Pt, Pt, I, F, G, Pt, 𝟙 Pt, 𝟙 Pt, comm, fun cone _ hfac => ?_⟩
    rcases hfac with ⟨lift, _, _, _⟩
    let x : cone.pt := lift.toFunctor.obj ⟨()⟩
    have hcond : (cone.fst ≫ F).toFunctor.obj x = (cone.snd ≫ G).toFunctor.obj x :=
      congrArg (fun k : cone.pt ⟶ I => k.toFunctor.obj x) cone.condition
    change WalkingIso.zero = WalkingIso.one at hcond
    exact Bool.noConfusion (congrArg (fun z : WalkingIso.{0} => z.as.down) hcond)
  · let Pt : Cat.{0, 0} := Cat.of (Discrete PUnit.{1})
    let W : Cat.{0, 0} := Cat.of (SingleObj (Multiplicative ℤ))
    let q : Pt ⟶ W :=
      Cat.Hom.ofFunctor ((Functor.const (Discrete PUnit)).obj (SingleObj.star (Multiplicative ℤ)))
    let comm : (𝟙 Pt ≫ q).toFunctor ≅ (𝟙 Pt ≫ q).toFunctor :=
      NatIso.ofComponents
        (fun _ =>
          { hom := Multiplicative.ofAdd (1 : ℤ)
            inv := Multiplicative.ofAdd (-1 : ℤ)
            hom_inv_id := by
              change Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd (1 : ℤ) = 1
              rw [← ofAdd_add]
              simp
            inv_hom_id := by
              change Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ) = 1
              rw [← ofAdd_add]
              simp })
        (fun {x y} u => by
          rcases x with ⟨⟨⟩⟩
          rcases y with ⟨⟨⟩⟩
          change Multiplicative.ofAdd (1 : ℤ) * 1 = 1 * Multiplicative.ofAdd (1 : ℤ)
          simp)
    refine ⟨Pt, Pt, 𝟙 Pt, 𝟙 Pt, W, q, comm, fun cocone _ hfac => ?_⟩
    rcases hfac with ⟨desc, iso, hcoh⟩
    have h0 := hcoh ⟨()⟩
    have hlhs : iso.inv.app ((𝟙 Pt : Pt ⟶ Pt).toFunctor.obj ⟨()⟩) ≫
        eqToHom (congrArg (fun k : Pt ⟶ W => k.toFunctor.obj ⟨()⟩)
          (show 𝟙 Pt ≫ cocone.π ≫ desc = 𝟙 Pt ≫ cocone.π ≫ desc by rfl)) ≫
        iso.hom.app ((𝟙 Pt : Pt ⟶ Pt).toFunctor.obj ⟨()⟩) =
        𝟙 (SingleObj.star (Multiplicative ℤ)) := by
      change iso.inv.app ⟨()⟩ ≫ 𝟙 _ ≫ iso.hom.app ⟨()⟩ = 𝟙 _
      rw [Category.id_comp]
      exact iso.inv_hom_id_app ⟨()⟩
    have h1 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) := hlhs.symm.trans h0
    have h01 : (0 : ℤ) = 1 := Multiplicative.ofAdd.injective (by simpa using h1)
    omega
