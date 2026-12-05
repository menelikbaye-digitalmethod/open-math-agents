import OMAStatements.S_mo_306063

namespace Mo306063Proof

open CategoryTheory Representation Rep groupCohomology OMA.S_mo_306063

section CoindShapiro

variable {k G : Type} [CommRing k] [Group G] (S : Subgroup G)

/-- Inclusion of `barComplex k S` into `Res_S^G (barComplex k G)` in degree `n`. -/
private noncomputable def barInclF (n : ℕ) :
    (barComplex k S).X n ⟶ ((resFunctor S.subtype).mapHomologicalComplex _ |>.obj (barComplex k G)).X n :=
  Rep.freeLift k S _ fun h : Fin n → S =>
    Finsupp.single (S.subtype ∘ h) (MonoidAlgebra.single (1 : G) (1 : k))

private lemma barInclF_single_mul (n : ℕ) (h : Fin n → S) (s : S) (r : k) :
    (barInclF (k := k) S n).hom (Finsupp.single h (MonoidAlgebra.single s r)) =
      Finsupp.single (S.subtype ∘ h) (MonoidAlgebra.single (s : G) r) := by
  let σ := (((resFunctor S.subtype).mapHomologicalComplex (ComplexShape.down ℕ) |>.obj
    (barComplex k G)).X n).ρ
  have h1 := Representation.freeLift_single_single (σ := σ) h s r
    (fun h : Fin n → S =>
      (Finsupp.single (S.subtype ∘ h) (MonoidAlgebra.single (1 : G) (1 : k)) :
        ((resFunctor S.subtype).mapHomologicalComplex (ComplexShape.down ℕ) |>.obj
          (barComplex k G)).X n))
  refine h1.trans ?_
  change r • ((Rep.free k G (Fin n → G)).ρ (s : G)
      (Finsupp.single (S.subtype ∘ h) (MonoidAlgebra.single (1 : G) (1 : k)))) =
    Finsupp.single (S.subtype ∘ h) (MonoidAlgebra.single (s : G) r)
  simp [Representation.free, Finsupp.smul_single]

private lemma barInclF_single (n : ℕ) (h : Fin n → S) :
    (barInclF (k := k) S n).hom (Finsupp.single h (MonoidAlgebra.single (1 : S) (1 : k))) =
      Finsupp.single (S.subtype ∘ h) (MonoidAlgebra.single (1 : G) (1 : k)) := by
  simpa using barInclF_single_mul (k := k) S n h 1 1

/-- The canonical inclusion chain map `barComplex k S ⟶ Res_S^G (barComplex k G)`. -/
private noncomputable def barIncl :
    (barResolution k S).complex ⟶
      ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).complex where
  f n := barInclF (k := k) S n
  comm' i j hij := by
    change j + 1 = i at hij
    subst hij
    simp only [Functor.mapProjectiveResolution, Functor.mapHomologicalComplex_obj_d]
    have hdG : (barResolution k G).complex.d (j + 1) j = barComplex.d k G j := barComplex.d_def k G
    have hdS : (barResolution k S).complex.d (j + 1) j = barComplex.d k S j := barComplex.d_def k S
    rw [hdG, hdS]
    refine Rep.free_ext k S _ _ _ fun h => ?_
    change ((barComplex.d k G j).hom ((barInclF (k := k) S (j + 1)).hom
        (Finsupp.single h (MonoidAlgebra.single (1 : S) (1 : k))))) =
      ((barInclF (k := k) S j).hom ((barComplex.d k S j).hom
        (Finsupp.single h (MonoidAlgebra.single (1 : S) (1 : k)))))
    rw [barComplex.d_single (k := k), barInclF_single, map_add, map_sum,
      barComplex.d_single (k := k), barInclF_single_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [barInclF_single_mul]
    have hcon : l.contractNth (fun x1 x2 => x1 * x2) (S.subtype ∘ h) =
        S.subtype ∘ l.contractNth (fun x1 x2 => x1 * x2) h := by
      funext x
      simp only [Function.comp_apply, Fin.contractNth]
      split_ifs <;> simp
    rw [hcon]
    simp

private lemma barResolution_π_zero_single (H : Type) [Group H] (h : Fin 0 → H) :
    ((barResolution k H).π.f 0).hom
      (Finsupp.single h (MonoidAlgebra.single (1 : H) (1 : k))) = (1 : k) := by
  set x : Fin 1 → H := (Action.diagonalSuccIsoTensorTrivial H 0).inv.hom ((1 : H), h)
  have hdiag : ((diagonalSuccIsoFree k H 0).inv.hom
      (Finsupp.single h (MonoidAlgebra.single (1 : H) (1 : k)))) =
      MonoidAlgebra.single x (1 : k) := by
    have step1 : (Hom.hom (Rep.leftRegularTensorTrivialIsoFree k H (Fin 0 → H)).inv)
        (Finsupp.single h (MonoidAlgebra.single (1 : H) (1 : k))) =
        MonoidAlgebra.single (1 : H) (1 : k) ⊗ₜ[k] MonoidAlgebra.single h (1 : k) :=
      Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single h (1 : H) (1 : k)
    simp only [diagonalSuccIsoFree, diagonalSuccIsoTensorTrivial, Iso.trans_inv, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    rw [step1]
    have key₂ :
        (Representation.LinearizeMonoidal.μ (k := k) (G := H)
          (Action.leftRegular H) (Action.trivial H (Fin 0 → H)))
          (MonoidAlgebra.single (1 : H) (1 : k) ⊗ₜ[k] MonoidAlgebra.single h (1 : k)) =
          MonoidAlgebra.single ((1 : H), h) ((1 : k) * (1 : k)) :=
      Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
        (X := Action.leftRegular H) (Y := Action.trivial H (Fin 0 → H)) (1 : H) h (1 : k) (1 : k)
    have key₁ :
        (Representation.linearizeMap (k := k) (Action.diagonalSuccIsoTensorTrivial H 0).inv)
          (MonoidAlgebra.single ((1 : H), h) ((1 : k) * (1 : k))) =
          MonoidAlgebra.single x ((1 : k) * (1 : k)) :=
      Representation.linearizeMap_single (k := k)
        (Action.diagonalSuccIsoTensorTrivial H 0).inv ((1 : H), h) ((1 : k) * (1 : k))
    change (Representation.linearizeMap (k := k) (Action.diagonalSuccIsoTensorTrivial H 0).inv)
      ((Representation.LinearizeMonoidal.μ (k := k) (G := H)
        (Action.leftRegular H) (Action.trivial H (Fin 0 → H)))
        (MonoidAlgebra.single (1 : H) (1 : k) ⊗ₜ[k] MonoidAlgebra.single h (1 : k))) =
      MonoidAlgebra.single x (1 : k)
    exact ((congrArg (Representation.linearizeMap (k := k)
        (Action.diagonalSuccIsoTensorTrivial H 0).inv) key₂).trans key₁).trans (by simp)
  change ((standardComplex.εToSingle₀ k H).f 0).hom
      ((diagonalSuccIsoFree k H 0).inv.hom
        (Finsupp.single h (MonoidAlgebra.single (1 : H) (1 : k)))) = (1 : k)
  have hε : ((standardComplex.εToSingle₀ k H).f 0) = standardComplex.ε k H :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := standardComplex k H) (X := Rep.trivial k H k)
      (f := standardComplex.ε k H) (standardComplex.d_comp_ε k H)
  rw [hdiag, hε]
  change (Finsupp.linearCombination k (fun _ : Fin 1 → H => (1 : k)))
    ((MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single x (1 : k))) = (1 : k)
  simp

private lemma barIncl_π_zero :
    (barIncl (k := k) S).f 0 ≫
        ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).π.f 0 =
      (barResolution k S).π.f 0 ≫ 𝟙 (Rep.trivial k S k) := by
  refine (Rep.free_ext k S _ _ _ fun h => ?_).trans (Category.comp_id _).symm
  have h1 :
      (((barIncl (k := k) S).f 0 ≫
          ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).π.f 0).hom
        (Finsupp.single h (MonoidAlgebra.single (1 : S) (1 : k)))) =
      ((barResolution k G).π.f 0).hom
        (Finsupp.single (S.subtype ∘ h) (MonoidAlgebra.single (1 : G) (1 : k))) := by
    simp only [Functor.mapProjectiveResolution, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, HomologicalComplex.singleMapHomologicalComplex,
      NatIso.ofComponents_hom_app, ↓reduceDIte]
    change ((barResolution k G).π.f 0).hom
      ((barInclF (k := k) S 0).hom (Finsupp.single h (MonoidAlgebra.single (1 : S) (1 : k)))) = _
    rw [barInclF_single]
  exact h1.trans ((barResolution_π_zero_single (k := k) G (S.subtype ∘ h)).trans
    (barResolution_π_zero_single (k := k) S h).symm)

private lemma barIncl_π :
    barIncl (k := k) S ≫
        ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).π =
      (barResolution k S).π := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  cases n with
  | zero =>
    exact (barIncl_π_zero (k := k) S).trans (Category.comp_id _)
  | succ n =>
    exact Limits.IsZero.eq_of_tgt (HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (by simp)) _ _

/-- Precomposition with `barIncl` on `Hom(-, A)`. -/
private noncomputable def linearYonedaBarIncl (A : Rep k S) :
    (((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).complex).linearYonedaObj k A ⟶
      (barResolution k S).complex.linearYonedaObj k A :=
  (HomologicalComplex.unopFunctor _ _).map
    (((((linearYoneda k (Rep k S)).obj A).rightOp.mapHomologicalComplex _).map
      (barIncl (k := k) S)).op)

private lemma cochainsMap_evalOne_eq_comp (A : Rep k S) :
    groupCohomology.cochainsMap S.subtype (evalOne S A) =
      (inhomogeneousCochainsIso (coind S.subtype A)).hom ≫
        (linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).inv ≫
          linearYonedaBarIncl S A ≫
            (inhomogeneousCochainsIso A).inv := by
  ext n c h
  change (c (S.subtype ∘ h)).1 1 =
    (((Rep.freeLift k G (coind S.subtype A) c).hom
      ((barInclF (k := k) S n).hom
        (Finsupp.single h (MonoidAlgebra.single (1 : S) (1 : k))))).1 1)
  rw [barInclF_single]
  simp [Rep.freeLift]

/-- `barIncl` is a chain homotopy equivalence between the two projective resolutions of `k`. -/
private noncomputable def barInclHomotopyEquiv :
    HomotopyEquiv (barResolution k S).complex
      ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).complex :=
  let P : ProjectiveResolution (Rep.trivial k S k) := barResolution k S
  let Q : ProjectiveResolution (Rep.trivial k S k) :=
    (resFunctor S.subtype).mapProjectiveResolution (barResolution k G)
  let e0 := ProjectiveResolution.homotopyEquiv P Q
  let h : Homotopy e0.hom (barIncl (k := k) S) :=
    ProjectiveResolution.liftHomotopy (𝟙 (Rep.trivial k S k)) e0.hom (barIncl (k := k) S)
      ((ProjectiveResolution.homotopyEquiv_hom_π P Q).trans (by simp))
      ((barIncl_π (k := k) S).trans (by rw [CategoryTheory.Functor.map_id, Category.comp_id]))
  e0.copy h

private lemma barInclHomotopyEquiv_hom :
    (barInclHomotopyEquiv (k := k) S).hom = barIncl (k := k) S := rfl

/-- Applying `Hom(-, A)` turns a homotopy equivalence of chain complexes into a homotopy
equivalence of cochain complexes. -/
private noncomputable def homotopyEquivUnop {C D : ChainComplex (ModuleCat k)ᵒᵖ ℕ}
    (e : HomotopyEquiv C D) :
    HomotopyEquiv D.unop C.unop where
  hom := (HomologicalComplex.unopFunctor _ _).map e.hom.op
  inv := (HomologicalComplex.unopFunctor _ _).map e.inv.op
  homotopyHomInvId :=
    (Homotopy.ofEq (by ext n; rfl)).trans
      ((e.homotopyInvHomId.unop).trans (Homotopy.ofEq (by ext n; rfl)))
  homotopyInvHomId :=
    (Homotopy.ofEq (by ext n; rfl)).trans
      ((e.homotopyHomInvId.unop).trans (Homotopy.ofEq (by ext n; rfl)))

private noncomputable def cochainsMap_evalOne_homotopyEquiv (A : Rep k S) :
    { e : HomotopyEquiv
        (inhomogeneousCochains (coind S.subtype A))
        (inhomogeneousCochains A) //
      e.hom = cochainsMap S.subtype (evalOne S A) } := by
  let F := ((linearYoneda k (Rep k S)).obj A).rightOp
  let e1 : HomotopyEquiv
      ((F.mapHomologicalComplex _).obj (barResolution k S).complex)
      ((F.mapHomologicalComplex _).obj
        ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).complex) :=
    F.mapHomotopyEquiv (barInclHomotopyEquiv (k := k) S)
  let e2 := homotopyEquivUnop e1
  let e3 : HomotopyEquiv
      (inhomogeneousCochains (coind S.subtype A))
      (inhomogeneousCochains A) :=
    (HomotopyEquiv.ofIso (inhomogeneousCochainsIso (coind S.subtype A))).trans
      ((HomotopyEquiv.ofIso
        (linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).symm).trans
        (e2.trans (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A).symm)))
  refine ⟨e3, ?_⟩
  rw [cochainsMap_evalOne_eq_comp]
  rfl

private lemma map_evalOne_eq_coindIso (A : Rep k S) (i : ℕ) :
    groupCohomology.map S.subtype (evalOne S A) i = (groupCohomology.coindIso A i).hom := by
  let P : ProjectiveResolution (Rep.trivial k S k) := barResolution k S
  let Q : ProjectiveResolution (Rep.trivial k S k) :=
    (resFunctor S.subtype).mapProjectiveResolution (barResolution k G)
  let F := ((linearYoneda k (Rep k S)).obj A).rightOp
  have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (𝟙 (Rep.trivial k S k)) P Q (barIncl (k := k) S) (barIncl_π_zero (k := k) S) F i
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hnat_unop :
      (Q.isoLeftDerivedObj F i).hom.unop =
        (HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex _).map (barIncl (k := k) S)) i).unop ≫
          (P.isoLeftDerivedObj F i).hom.unop :=
    congrArg Quiver.Hom.unop hnat
  have hbar_hom :
      (Q.isoExt i A).inv ≫ (P.isoExt i A).hom =
        HomologicalComplex.homologyMap (linearYonedaBarIncl S A) i := by
    let KQ := (F.mapHomologicalComplex _).obj Q.complex
    let KP := (F.mapHomologicalComplex _).obj P.complex
    have hcancel : (P.isoLeftDerivedObj F i).hom.unop ≫ (P.isoLeftDerivedObj F i).inv.unop =
        𝟙 _ := by
      rw [← unop_comp, Iso.inv_hom_id, unop_id]
    have hmid :
        (Q.isoLeftDerivedObj F i).hom.unop ≫ (P.isoLeftDerivedObj F i).inv.unop =
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map (barIncl (k := k) S)) i).unop :=
      (congrArg (· ≫ (P.isoLeftDerivedObj F i).inv.unop) hnat_unop).trans
        ((Category.assoc _ _ _).trans ((congrArg _ hcancel).trans (Category.comp_id _)))
    have hn :
        (KQ.homologyUnop i).hom ≫
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map (barIncl (k := k) S)) i).unop =
          HomologicalComplex.homologyMap (linearYonedaBarIncl S A) i ≫
            (KP.homologyUnop i).hom :=
      congrArg Quiver.Hom.unop
        (HomologicalComplex.homologyOp_hom_naturality (linearYonedaBarIncl S A) i)
    have hstep1 :
        (Q.isoExt i A).inv ≫ (P.isoExt i A).hom =
          ((KQ.homologyUnop i).hom ≫ (Q.isoLeftDerivedObj F i).hom.unop) ≫
            ((P.isoLeftDerivedObj F i).inv.unop ≫ (KP.homologyUnop i).inv) := rfl
    have hstep2 :
        ((KQ.homologyUnop i).hom ≫ (Q.isoLeftDerivedObj F i).hom.unop) ≫
            ((P.isoLeftDerivedObj F i).inv.unop ≫ (KP.homologyUnop i).inv) =
          (KQ.homologyUnop i).hom ≫
            ((Q.isoLeftDerivedObj F i).hom.unop ≫ (P.isoLeftDerivedObj F i).inv.unop) ≫
              (KP.homologyUnop i).inv :=
      (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    have hstep3 :
        (KQ.homologyUnop i).hom ≫
            ((Q.isoLeftDerivedObj F i).hom.unop ≫ (P.isoLeftDerivedObj F i).inv.unop) ≫
              (KP.homologyUnop i).inv =
          (KQ.homologyUnop i).hom ≫
            (HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex _).map (barIncl (k := k) S)) i).unop ≫
              (KP.homologyUnop i).inv :=
      congrArg ((KQ.homologyUnop i).hom ≫ ·) (congrArg (· ≫ (KP.homologyUnop i).inv) hmid)
    have hstep4 :
        (KQ.homologyUnop i).hom ≫
            (HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex _).map (barIncl (k := k) S)) i).unop ≫
              (KP.homologyUnop i).inv =
          HomologicalComplex.homologyMap (linearYonedaBarIncl S A) i := by
      have ha :
          (KQ.homologyUnop i).hom ≫
              (HomologicalComplex.homologyMap
                ((F.mapHomologicalComplex _).map (barIncl (k := k) S)) i).unop ≫
                (KP.homologyUnop i).inv =
            (HomologicalComplex.homologyMap (linearYonedaBarIncl S A) i ≫
              (KP.homologyUnop i).hom) ≫ (KP.homologyUnop i).inv :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (KP.homologyUnop i).inv) hn)
      have hb :
          (HomologicalComplex.homologyMap (linearYonedaBarIncl S A) i ≫
              (KP.homologyUnop i).hom) ≫ (KP.homologyUnop i).inv =
            HomologicalComplex.homologyMap (linearYonedaBarIncl S A) i :=
        (Category.assoc _ _ _).trans
          ((congrArg _ (Iso.hom_inv_id (KP.homologyUnop i))).trans (Category.comp_id _))
      exact ha.trans hb
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  have hinv_eq :
      (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A)).hom i).inv =
        HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).inv i := by
    rw [← cancel_epi (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A)).hom i).hom,
      Iso.hom_inv_id]
    symm
    change HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).hom i ≫
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).inv i = 𝟙 _
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
  let f1 : inhomogeneousCochains (coind S.subtype A) ⟶
      (barResolution k G).complex.linearYonedaObj k (coind S.subtype A) :=
    (inhomogeneousCochainsIso (coind S.subtype A)).hom
  let f2 := (linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).inv
  let f3 := linearYonedaBarIncl S A
  let f4 : (barResolution k S).complex.linearYonedaObj k A ⟶ inhomogeneousCochains A :=
    (inhomogeneousCochainsIso A).inv
  have hcoind_eq :
      (groupCohomology.coindIso A i).hom =
        HomologicalComplex.homologyMap f1 i ≫
          HomologicalComplex.homologyMap f2 i ≫
            ((Q.isoExt i A).inv ≫ (P.isoExt i A).hom) ≫
              (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A)).hom i).inv := by
    change HomologicalComplex.homologyMap (f1 ≫ f2) i ≫
      ((Q.isoExt i A).inv ≫ (P.isoExt i A).hom ≫
        (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A)).hom i).inv) = _
    rw [HomologicalComplex.homologyMap_comp f1 f2 i, Category.assoc]
    exact congrArg (HomologicalComplex.homologyMap f1 i ≫ ·)
      (congrArg (HomologicalComplex.homologyMap f2 i ≫ ·) (Category.assoc _ _ _).symm)
  have hcomp_all :
      HomologicalComplex.homologyMap (f1 ≫ f2 ≫ f3 ≫ f4) i =
        HomologicalComplex.homologyMap f1 i ≫
          HomologicalComplex.homologyMap f2 i ≫
            HomologicalComplex.homologyMap f3 i ≫
              HomologicalComplex.homologyMap f4 i := by
    calc
      HomologicalComplex.homologyMap (f1 ≫ f2 ≫ f3 ≫ f4) i
          = HomologicalComplex.homologyMap f1 i ≫
              HomologicalComplex.homologyMap (f2 ≫ f3 ≫ f4) i :=
            HomologicalComplex.homologyMap_comp f1 (f2 ≫ f3 ≫ f4) i
      _ = HomologicalComplex.homologyMap f1 i ≫
            HomologicalComplex.homologyMap f2 i ≫
              HomologicalComplex.homologyMap (f3 ≫ f4) i := by
            congr 1
            exact HomologicalComplex.homologyMap_comp f2 (f3 ≫ f4) i
      _ = HomologicalComplex.homologyMap f1 i ≫
            HomologicalComplex.homologyMap f2 i ≫
              HomologicalComplex.homologyMap f3 i ≫
                HomologicalComplex.homologyMap f4 i := by
            congr 2
            exact HomologicalComplex.homologyMap_comp f3 f4 i
  rw [hcoind_eq, hbar_hom, hinv_eq, groupCohomology.map, cochainsMap_evalOne_eq_comp]
  exact hcomp_all

end CoindShapiro

section IndIsoCoind

variable {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep k S)

/-- The canonical `G`-representation morphism `Ind_S^G A ⟶ Coind_S^G A` adjoint to
`projSubgroup S A`. -/
private noncomputable def indToCoind : Rep.ind S.subtype A ⟶ Rep.coind S.subtype A :=
  Rep.resCoindToHom S.subtype (Rep.ind S.subtype A) A (projSubgroup S A)

private lemma projSubgroup_mk (g : G) (a : A) :
    (projSubgroup S A).hom (IndV.mk S.subtype A.ρ g a) =
      open scoped Classical in
      if hg : g ∈ S then A.ρ ⟨g, hg⟩⁻¹ a else 0 := by
  classical
  by_cases hg : g ∈ S <;> simp [projSubgroup, hg]

private lemma indToCoind_mk_apply (g x : G) (a : A) :
    ((indToCoind S A).hom (IndV.mk S.subtype A.ρ g a)).1 x =
      open scoped Classical in
      if hgx : g * x⁻¹ ∈ S then A.ρ ⟨g * x⁻¹, hgx⟩⁻¹ a else 0 := by
  classical
  rw [indToCoind, Rep.resCoindToHom_hom_apply_coe]
  simp only [Representation.ind_mk]
  exact projSubgroup_mk S A (g * x⁻¹) a

private lemma indToCoind_comp_evalOne :
    (Rep.resFunctor S.subtype).map (indToCoind S A) ≫ evalOne S A = projSubgroup S A := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v => ?_
  change ((indToCoind S A).hom v).1 1 = (projSubgroup S A).hom v
  rw [indToCoind, Rep.resCoindToHom_hom_apply_coe, map_one, Module.End.one_apply]

/-- When `G` is finite, `indToCoind S A : Ind_S^G A ⟶ Coind_S^G A` is an isomorphism in `Rep k G`. -/
private noncomputable def indIsoCoind [Finite G] :
    Rep.ind S.subtype A ≅ Rep.coind S.subtype A := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Setoid G := QuotientGroup.rightRel S
  letI : Fintype (Quotient (QuotientGroup.rightRel S)) := Fintype.ofFinite _
  let invLin : (Rep.coind S.subtype A).V →ₗ[k] (Rep.ind S.subtype A).V :=
    ∑ q : Quotient (QuotientGroup.rightRel S),
      IndV.mk S.subtype A.ρ q.out ∘ₗ
        LinearMap.proj q.out ∘ₗ (A.ρ.coindV S.subtype).subtype
  have hleft : ∀ v : (Rep.ind S.subtype A).V, invLin ((indToCoind S A).hom v) = v := by
    suffices h : invLin ∘ₗ (indToCoind S A).hom.toLinearMap = LinearMap.id by
      intro v
      exact LinearMap.ext_iff.1 h v
    apply IndV.hom_ext
    intro g
    ext a
    have hsum :
        ((invLin ∘ₗ (indToCoind S A).hom.toLinearMap) ∘ₗ IndV.mk S.subtype A.ρ g) a =
          ∑ q : Quotient (QuotientGroup.rightRel S),
            IndV.mk S.subtype A.ρ q.out
              (((indToCoind S A).hom (IndV.mk S.subtype A.ρ g a)).1 q.out) := by
      simp only [LinearMap.comp_apply, invLin, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.proj_apply, Submodule.coe_subtype,
        Representation.IntertwiningMap.toLinearMap_apply]
    rw [hsum, LinearMap.id_comp]
    set q₀ := Quotient.mk (QuotientGroup.rightRel S) g
    have hzero : ∀ q : Quotient (QuotientGroup.rightRel S), q ≠ q₀ →
        IndV.mk S.subtype A.ρ q.out
          (((indToCoind S A).hom (IndV.mk S.subtype A.ρ g a)).1 q.out) = 0 := by
      intro q hne
      rw [indToCoind_mk_apply]
      have hnot : g * q.out⁻¹ ∉ S := by
        intro hmem
        apply hne
        rw [← Quotient.out_eq q]
        exact Quotient.sound (QuotientGroup.rightRel_apply.2 hmem)
      rw [dif_neg hnot, map_zero]
    rw [Finset.sum_eq_single_of_mem q₀ (Finset.mem_univ q₀) (fun q _ hne => hzero q hne)]
    have hrel : (QuotientGroup.rightRel S).r q₀.out g := Quotient.exact (Quotient.out_eq q₀)
    have hmem : g * q₀.out⁻¹ ∈ S := QuotientGroup.rightRel_apply.1 hrel
    rw [indToCoind_mk_apply, dif_pos hmem]
    let s : S := ⟨g * q₀.out⁻¹, hmem⟩
    have hsg : (s : G) * q₀.out = g := by simp [s]
    have hcoinv :
        IndV.mk S.subtype A.ρ ((s : G) * q₀.out) (A.ρ s (A.ρ s⁻¹ a)) =
          IndV.mk S.subtype A.ρ q₀.out (A.ρ s⁻¹ a) := by
      have hc := Coinvariants.mk_self_apply (Representation.tprod
        ((Representation.leftRegular k G).comp S.subtype) A.ρ) s
        (MonoidAlgebra.single q₀.out (1 : k) ⊗ₜ[k] A.ρ s⁻¹ a)
      simp [IndV.mk] at hc ⊢
    rw [← hcoinv, hsg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have hright : ∀ f : (Rep.coind S.subtype A).V, (indToCoind S A).hom (invLin f) = f := by
    intro f
    apply Subtype.ext
    ext x
    have hsum : ((indToCoind S A).hom (invLin f)).1 x =
        ∑ q : Quotient (QuotientGroup.rightRel S),
          ((indToCoind S A).hom (IndV.mk S.subtype A.ρ q.out (f.1 q.out))).1 x := by
      simp only [invLin, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Submodule.coe_subtype, map_sum, AddSubmonoidClass.coe_finsetSum]
    rw [hsum]
    set q₀ := Quotient.mk (QuotientGroup.rightRel S) x
    have hzero : ∀ q : Quotient (QuotientGroup.rightRel S), q ≠ q₀ →
        ((indToCoind S A).hom (IndV.mk S.subtype A.ρ q.out (f.1 q.out))).1 x = 0 := by
      intro q hne
      rw [indToCoind_mk_apply]
      have hnot : q.out * x⁻¹ ∉ S := by
        intro hmem
        apply hne
        rw [← Quotient.out_eq q]
        exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by
          have := S.inv_mem hmem
          simpa [mul_assoc] using this))
      rw [dif_neg hnot]
    rw [Finset.sum_eq_single_of_mem q₀ (Finset.mem_univ q₀) (fun q _ hne => hzero q hne)]
    have hrel : (QuotientGroup.rightRel S).r q₀.out x := Quotient.exact (Quotient.out_eq q₀)
    have hmem : q₀.out * x⁻¹ ∈ S := by
      have := S.inv_mem (QuotientGroup.rightRel_apply.1 hrel)
      simpa [mul_assoc] using this
    rw [indToCoind_mk_apply, dif_pos hmem]
    let s : S := ⟨q₀.out * x⁻¹, hmem⟩
    have hsq : (s : G) * x = q₀.out := by simp [s]
    have hf := f.2 s x
    rw [Subgroup.coe_subtype, hsq] at hf
    rw [hf, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  let invHom : Rep.coind S.subtype A ⟶ Rep.ind S.subtype A :=
    Rep.ofHom
      { toLinearMap := invLin
        isIntertwining' := fun g => by
          ext f
          change invLin ((Rep.coind S.subtype A).ρ g f) = (Rep.ind S.subtype A).ρ g (invLin f)
          calc
            invLin ((Rep.coind S.subtype A).ρ g f)
                = invLin ((Rep.coind S.subtype A).ρ g ((indToCoind S A).hom (invLin f))) := by
                  rw [hright f]
            _ = invLin ((indToCoind S A).hom ((Rep.ind S.subtype A).ρ g (invLin f))) := by
                  rw [← Rep.hom_comm_apply (indToCoind S A) g (invLin f)]
            _ = (Rep.ind S.subtype A).ρ g (invLin f) := hleft _ }
  exact
    { hom := indToCoind S A
      inv := invHom
      hom_inv_id := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext hleft
      inv_hom_id := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext hright }

private lemma indIsoCoind_hom [Finite G] :
    (indIsoCoind S A).hom = indToCoind S A := by
  dsimp [indIsoCoind]

private lemma cochainsMap_projSubgroup_factor [Finite G] :
    groupCohomology.cochainsMap S.subtype (projSubgroup S A) =
      groupCohomology.cochainsMap (MonoidHom.id G) (indIsoCoind S A).hom ≫
        groupCohomology.cochainsMap S.subtype (evalOne S A) := by
  rw [← groupCohomology.cochainsMap_comp]
  apply groupCohomology.cochainsMap_congr
  · ext s; rfl
  · rw [indIsoCoind_hom, indToCoind_comp_evalOne]

private noncomputable def cochainsMap_indIsoCoind_iso [Finite G] :
    inhomogeneousCochains (Rep.ind S.subtype A) ≅
      inhomogeneousCochains (Rep.coind S.subtype A) where
  hom := groupCohomology.cochainsMap (MonoidHom.id G) (indIsoCoind S A).hom
  inv := groupCohomology.cochainsMap (MonoidHom.id G) (indIsoCoind S A).inv
  hom_inv_id := by
    rw [← groupCohomology.cochainsMap_id_comp, Iso.hom_inv_id]
    rfl
  inv_hom_id := by
    rw [← groupCohomology.cochainsMap_id_comp, Iso.inv_hom_id]
    rfl

private noncomputable def cochainsMap_projSubgroup_homotopyEquiv [Finite G] :
    { e : HomotopyEquiv
        (inhomogeneousCochains (Rep.ind S.subtype A))
        (inhomogeneousCochains A) //
      e.hom = groupCohomology.cochainsMap S.subtype (projSubgroup S A) } := by
  let eCoind := cochainsMap_evalOne_homotopyEquiv S A
  refine ⟨(HomotopyEquiv.ofIso (cochainsMap_indIsoCoind_iso S A)).trans eCoind.1, ?_⟩
  rw [cochainsMap_projSubgroup_factor]
  change (cochainsMap_indIsoCoind_iso S A).hom ≫ eCoind.1.hom = _
  rw [eCoind.2]
  rfl

private lemma isIso_map_projSubgroup [Finite G] (i : ℕ) :
    IsIso (groupCohomology.map S.subtype (projSubgroup S A) i) := by
  rw [groupCohomology.map, cochainsMap_projSubgroup_factor, HomologicalComplex.homologyMap_comp]
  have h1 : IsIso (HomologicalComplex.homologyMap (cochainsMap_indIsoCoind_iso S A).hom i) := by
    change IsIso ((HomologicalComplex.homologyFunctor _ _ i).map
      (cochainsMap_indIsoCoind_iso S A).hom)
    infer_instance
  have h2 : IsIso (HomologicalComplex.homologyMap
      (groupCohomology.cochainsMap S.subtype (evalOne S A)) i) := by
    change IsIso (groupCohomology.map S.subtype (evalOne S A) i)
    rw [map_evalOne_eq_coindIso]
    infer_instance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

end IndIsoCoind

end Mo306063Proof

theorem OMA.solution : type_of% @OMA.S_mo_306063.main := by
  intro k G _ _ S A
  open CategoryTheory Representation Rep groupCohomology OMA.S_mo_306063 Mo306063Proof in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f
    rfl
  · intro i c h
    rfl
  · exact ⟨cochainsMap_evalOne_homotopyEquiv S A⟩
  · intro i
    have h := map_evalOne_eq_coindIso S A i
    refine ⟨h, ?_⟩
    rw [h]
    infer_instance
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g a
      exact projSubgroup_mk S A g a
    · intro i c h
      rfl
    · exact ⟨cochainsMap_projSubgroup_homotopyEquiv S A⟩
    · intro i
      exact isIso_map_projSubgroup S A i
