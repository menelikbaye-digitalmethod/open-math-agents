import OMAStatements.S_mo_374445
import Mathlib

open OMA.S_mo_374445 CategoryTheory Limits

universe u v w z

private abbrev D_cat : Type 1 := FGModuleCat.{0} ℚ
private abbrev C_cat : Type 1 := Discrete (Fin 2) ⥤ D_cat

private noncomputable def F_sum : C_cat ⥤ D_cat where
  obj X := X.obj ⟨0⟩ ⊞ X.obj ⟨1⟩
  map f := biprod.map (f.app ⟨0⟩) (f.app ⟨1⟩)
  map_id X := by apply biprod.hom_ext <;> simp
  map_comp f g := by apply biprod.hom_ext <;> simp

private lemma F_sum_faithful : F_sum.Faithful := by
  refine ⟨fun {X Y f g} h => ?_⟩
  apply NatTrans.ext
  funext ⟨i⟩
  fin_cases i
  · have h0 := congrArg (fun k => biprod.inl ≫ k ≫ biprod.fst) h
    simpa [F_sum] using h0
  · have h1 := congrArg (fun k => biprod.inr ≫ k ≫ biprod.snd) h
    simpa [F_sum] using h1

private lemma F_sum_not_full : ¬ F_sum.Full := by
  intro hfull
  let Q : D_cat := FGModuleCat.of ℚ ℚ
  let X : C_cat := (Functor.const (Discrete (Fin 2))).obj Q
  let swap : Q ⊞ Q ⟶ Q ⊞ Q := biprod.desc biprod.inr biprod.inl
  obtain ⟨f, hf⟩ := hfull.map_surjective (show F_sum.obj X ⟶ F_sum.obj X from swap)
  have hcomp := congrArg (fun k : Q ⊞ Q ⟶ Q ⊞ Q => biprod.inl ≫ k ≫ biprod.snd) hf
  have hlhs : biprod.inl ≫ F_sum.map f ≫ biprod.snd = (0 : Q ⟶ Q) := by
    simp [F_sum]
  have hrhs : biprod.inl ≫ swap ≫ biprod.snd = 𝟙 Q := by
    dsimp only [swap]
    rw [← Category.assoc, biprod.inl_desc, biprod.inr_snd]
  have h10 : (𝟙 Q : Q ⟶ Q) = 0 := hrhs.symm.trans (hcomp.symm.trans hlhs)
  have hval := congrArg (fun k : Q ⟶ Q => k.hom (1 : ℚ)) h10
  simp [Q] at hval

private noncomputable def F_sum_left_adj : F_sum ⊣ Functor.const (Discrete (Fin 2)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Z =>
        { toFun := fun h =>
            { app := fun ⟨i⟩ => match i with
                | ⟨0, _⟩ => biprod.inl ≫ h
                | ⟨1, _⟩ => biprod.inr ≫ h
              naturality := fun ⟨i⟩ ⟨j⟩ hij => by
                have : i = j := Discrete.eq_of_hom hij
                subst this
                have : hij = 𝟙 _ := Subsingleton.elim _ _
                subst this
                simp }
          invFun := fun α => biprod.desc (α.app ⟨0⟩) (α.app ⟨1⟩)
          left_inv := fun h => by
            apply biprod.hom_ext' <;> simp
          right_inv := fun α => by
            apply NatTrans.ext
            funext ⟨i⟩
            fin_cases i <;> simp }
      homEquiv_naturality_left_symm := fun f α => by
        apply biprod.hom_ext'
        · change biprod.inl ≫ biprod.desc ((f ≫ α).app ⟨0⟩) ((f ≫ α).app ⟨1⟩) =
            biprod.inl ≫ F_sum.map f ≫ biprod.desc (α.app ⟨0⟩) (α.app ⟨1⟩)
          simp [F_sum]
        · change biprod.inr ≫ biprod.desc ((f ≫ α).app ⟨0⟩) ((f ≫ α).app ⟨1⟩) =
            biprod.inr ≫ F_sum.map f ≫ biprod.desc (α.app ⟨0⟩) (α.app ⟨1⟩)
          simp [F_sum]
      homEquiv_naturality_right := fun h g => by
        apply NatTrans.ext
        funext ⟨i⟩
        fin_cases i
        · exact (Category.assoc biprod.inl h g).symm
        · exact (Category.assoc biprod.inr h g).symm }

private noncomputable def F_sum_right_adj : Functor.const (Discrete (Fin 2)) ⊣ F_sum :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z X =>
        { toFun := fun α => biprod.lift (α.app ⟨0⟩) (α.app ⟨1⟩)
          invFun := fun h =>
            { app := fun ⟨i⟩ => match i with
                | ⟨0, _⟩ => h ≫ biprod.fst
                | ⟨1, _⟩ => h ≫ biprod.snd
              naturality := fun ⟨i⟩ ⟨j⟩ hij => by
                have : i = j := Discrete.eq_of_hom hij
                subst this
                have : hij = 𝟙 _ := Subsingleton.elim _ _
                subst this
                simp }
          left_inv := fun α => by
            apply NatTrans.ext
            funext ⟨i⟩
            fin_cases i
            · exact biprod.lift_fst _ _
            · exact biprod.lift_snd _ _
          right_inv := fun h => by
            apply biprod.hom_ext
            · exact biprod.lift_fst _ _
            · exact biprod.lift_snd _ _ }
      homEquiv_naturality_left_symm := fun f h => by
        apply NatTrans.ext
        funext ⟨i⟩
        fin_cases i
        · exact Category.assoc f h biprod.fst
        · exact Category.assoc f h biprod.snd
      homEquiv_naturality_right := fun α g => by
        apply biprod.hom_ext
        · change biprod.lift ((α ≫ g).app ⟨0⟩) ((α ≫ g).app ⟨1⟩) ≫ biprod.fst =
            biprod.lift (α.app ⟨0⟩) (α.app ⟨1⟩) ≫ F_sum.map g ≫ biprod.fst
          simp [F_sum]
        · change biprod.lift ((α ≫ g).app ⟨0⟩) ((α ≫ g).app ⟨1⟩) ≫ biprod.snd =
            biprod.lift (α.app ⟨0⟩) (α.app ⟨1⟩) ≫ F_sum.map g ≫ biprod.snd
          simp [F_sum] }

private lemma not_isModuleCategory_D : ¬ IsModuleCategory.{w, z} D_cat := by
  rintro ⟨R, _, ⟨e⟩⟩
  let Q : D_cat := FGModuleCat.of ℚ ℚ
  let M : ModuleCat.{z} R := ModuleCat.of R (DirectSum ℕ (fun _ : ℕ => (e.functor.obj Q : Type z)))
  let ιR : ℕ → (e.functor.obj Q ⟶ M) := fun n =>
    ModuleCat.ofHom (DirectSum.lof R ℕ (fun _ : ℕ => (e.functor.obj Q : Type z)) n)
  let πR : ℕ → (M ⟶ e.functor.obj Q) := fun n =>
    ModuleCat.ofHom (DirectSum.component R ℕ (fun _ : ℕ => (e.functor.obj Q : Type z)) n)
  have hcomp_eq : ∀ n : ℕ, ιR n ≫ πR n = 𝟙 (e.functor.obj Q) := by
    intro n
    ext x
    change DirectSum.component R ℕ (fun _ : ℕ => (e.functor.obj Q : Type z)) n
      (DirectSum.lof R ℕ (fun _ : ℕ => (e.functor.obj Q : Type z)) n x) = x
    rw [DirectSum.component.of]
    simp
  have hcomp_ne : ∀ n m : ℕ, n ≠ m → ιR n ≫ πR m = 0 := by
    intro n m hnm
    ext x
    change DirectSum.component R ℕ (fun _ : ℕ => (e.functor.obj Q : Type z)) m
      (DirectSum.lof R ℕ (fun _ : ℕ => (e.functor.obj Q : Type z)) n x) = 0
    rw [DirectSum.component.of]
    simp [hnm]
  let S : D_cat := e.inverse.obj M
  let ι : ℕ → (Q ⟶ S) := fun n => e.unitIso.hom.app Q ≫ e.inverse.map (ιR n)
  let π : ℕ → (S ⟶ Q) := fun n => e.inverse.map (πR n) ≫ e.unitIso.inv.app Q
  have hS_eq : ∀ n : ℕ, ι n ≫ π n = 𝟙 Q := by
    intro n
    dsimp only [ι, π]
    rw [Category.assoc, ← Category.assoc (e.inverse.map (ιR n)), ← e.inverse.map_comp,
        hcomp_eq n, e.inverse.map_id, Category.id_comp]
    exact e.unitIso.hom_inv_id_app Q
  have hS_ne : ∀ n m : ℕ, n ≠ m → ι n ≫ π m = 0 := by
    intro n m hnm
    dsimp only [ι, π]
    rw [Category.assoc, ← Category.assoc (e.inverse.map (ιR n)), ← e.inverse.map_comp,
        hcomp_ne n m hnm, e.inverse.map_zero, Limits.zero_comp, Limits.comp_zero]
  let v : ℕ → S := fun n => (ι n).hom (1 : ℚ)
  have hli : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s c hsum n hn
    have h0 := congrArg (fun x => (π n).hom x) hsum
    rw [map_zero, map_sum] at h0
    have hterm : ∀ k ∈ s, (π n).hom (c k • v k) = if k = n then c n else 0 := by
      intro k _
      rw [map_smul]
      change c k • ((ι k ≫ π n).hom (1 : ℚ)) = _
      by_cases hkn : k = n
      · subst hkn
        rw [hS_eq k]
        simp [Q]
      · rw [hS_ne k n hkn]
        simp [hkn]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s n] at h0
    simpa [hn] using h0
  let N : ℕ := Module.finrank ℚ S + 1
  have hli_fin : LinearIndependent ℚ (fun i : Fin N => v i.val) :=
    hli.comp Fin.val Fin.val_injective
  have hcard := hli_fin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

theorem OMA.solution : type_of% @OMA.S_mo_374445.main := by
  refine ⟨C_cat, D_cat, inferInstance, inferInstance, inferInstance, inferInstance, F_sum,
    F_sum_faithful, F_sum_not_full, ⟨_, ⟨F_sum_right_adj⟩⟩, ⟨_, ⟨F_sum_left_adj⟩⟩, ?_⟩
  intro h
  exact not_isModuleCategory_D h.2
