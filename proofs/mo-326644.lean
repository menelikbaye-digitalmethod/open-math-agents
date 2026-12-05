-- Credit: @zhibuzhibu
import OMAStatements.S_mo_326644

namespace OMA.Work

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_mo_326644
open scoped ContinuousMap

universe u

def good {n : ℕ} (s : Fin (n + 1) → ℕ) : Prop :=
  (∀ i, s i ≠ 1 ∧ s i ≠ 2) ∨
    ∃ v : Fin 3, ∀ i, s i ≠ v.val ∧ s i < 3

theorem good_comp {n m : ℕ} {s : Fin (m + 1) → ℕ} (h : good s)
    (r : Fin (n + 1) → Fin (m + 1)) : good (s ∘ r) := by
  rcases h with h | ⟨v, h⟩
  · exact Or.inl (fun i ↦ h (r i))
  · exact Or.inr ⟨v, fun i ↦ h (r i)⟩

def Y : SSet.{u} where
  obj n := ULift.{u} {s : Fin (n.unop.len + 1) → ℕ // good s}
  map phi := ↾fun s ↦ ⟨⟨s.down.val ∘ phi.unop.toOrderHom, good_comp s.down.property _⟩⟩

abbrev val {n : SimplexCategoryᵒᵖ} (s : (Y.{u}).obj n) := s.down.val

theorem property {n : SimplexCategoryᵒᵖ} (s : (Y.{u}).obj n) : good s.down.val := s.down.property

def X : SSet.{u} := (Functor.const _).obj PUnit.{u + 1}

instance (n : SimplexCategoryᵒᵖ) : Subsingleton ((X.{u}).obj n) :=
  inferInstanceAs (Subsingleton PUnit)

def shift (v : ℕ) : ℕ := if v = 0 then 0 else v + 2

theorem shift_inj : Function.Injective shift := by
  intro i j h
  unfold shift at h
  split_ifs at h <;> omega

theorem shift_good {n : ℕ} (s : Fin (n + 1) → ℕ) : good (shift ∘ s) := by
  left
  intro i
  change (if s i = 0 then 0 else s i + 2) ≠ 1 ∧
    (if s i = 0 then 0 else s i + 2) ≠ 2
  split_ifs <;> omega

def b : (Y.{u}) ⟶ (Y.{u}) where
  app _ := ↾fun s ↦ ⟨⟨shift ∘ s.down.val, shift_good _⟩⟩

def f : (X.{u}) ⟶ (Y.{u}) where
  app _ := ↾fun _ ↦ ⟨⟨fun _ ↦ 0, Or.inl (by simp)⟩⟩

instance : Mono (b.{u}) := by
  haveI (n : SimplexCategoryᵒᵖ) : Mono ((b.{u}).app n) := by
    rw [CategoryTheory.mono_iff_injective]
    intro s t h
    apply ULift.ext
    apply Subtype.ext
    funext i
    exact shift_inj (congrFun (congrArg (fun s ↦ s.down.val) h) i)
  exact NatTrans.mono_of_mono_app (b.{u})

instance : Mono (f.{u}) := by
  haveI (n : SimplexCategoryᵒᵖ) : Mono ((f.{u}).app n) := by
    rw [CategoryTheory.mono_iff_injective]
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  exact NatTrans.mono_of_mono_app (f.{u})

theorem comm : (𝟙 (X.{u})) ≫ (f.{u}) = (f.{u}) ≫ (b.{u}) := by
  rfl

theorem square : IsPullback (𝟙 (X.{u})) (f.{u}) (f.{u}) (b.{u}) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  apply (CategoryTheory.Limits.Types.isPullback_iff _ _ _ _).2
  refine ⟨congrArg (fun k ↦ k.app n) (comm.{u}), ?_, ?_⟩
  · intro x y h
    exact Subsingleton.elim _ _
  · intro x y h
    refine ⟨x, rfl, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    funext i
    apply shift_inj
    exact congrFun (congrArg (fun s ↦ s.down.val) h) i

def edgeTuple (v w : Nat) (i : Fin 2) : Nat := if i = 0 then v else w

theorem good_edgeTuple_zero (v : ℕ) : good (edgeTuple 0 v) := by
  by_cases h1 : v = 1
  · subst v
    exact Or.inr ⟨2, by intro i; fin_cases i <;> simp [edgeTuple]⟩
  by_cases h2 : v = 2
  · subst v
    exact Or.inr ⟨1, by intro i; fin_cases i <;> simp [edgeTuple]⟩
  · exact Or.inl (by intro i; fin_cases i <;> simp [edgeTuple, h1, h2])

def vertex (v : ℕ) : (Y.{u}).obj (op (SimplexCategory.mk 0)) :=
  ⟨⟨fun _ ↦ v, by
    simpa [Function.comp_def, edgeTuple] using
      (good_comp (good_edgeTuple_zero v) (fun _ : Fin 1 ↦ (1 : Fin 2)))⟩⟩

def edgeZero (v : ℕ) : SSet.Edge ((vertex.{u}) 0) ((vertex.{u}) v) :=
  SSet.Edge.mk ⟨⟨edgeTuple 0 v, good_edgeTuple_zero v⟩⟩
    (by apply ULift.ext; apply Subtype.ext; funext i; fin_cases i; rfl)
    (by apply ULift.ext; apply Subtype.ext; funext i; fin_cases i; rfl)

instance : (X.{u}).IsConnected where
  allEq x y := by
    induction x using SSet.π₀.rec with | mk x =>
      induction y using SSet.π₀.rec with | mk y =>
        congr 1
  nonempty := ⟨PUnit.unit⟩

instance : (Y.{u}).IsConnected where
  allEq x y := by
    have hv (s : (Y.{u}).obj (op (SimplexCategory.mk 0))) :
        SSet.π₀.mk s = SSet.π₀.mk ((vertex.{u}) 0) := by
      have hs : s = (vertex.{u}) (s.down.val 0) := by
        apply ULift.ext
        apply Subtype.ext
        funext i
        fin_cases i
        rfl
      rw [hs]
      exact (SSet.π₀.sound ((edgeZero.{u}) (s.down.val 0))).symm
    induction x using SSet.π₀.rec with | mk x =>
      induction y using SSet.π₀.rec with | mk y =>
        exact (hv x).trans (hv y).symm
  nonempty := ⟨(vertex.{u}) 0⟩

abbrev R : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

def weight (v w : ℕ) : ℤ :=
  if v = 1 ∧ w = 2 then 1 else if v = 2 ∧ w = 1 then -1 else 0

theorem weight_cocycle (s : (Y.{u}).obj (op (SimplexCategory.mk 2))) :
    weight (s.down.val 1) (s.down.val 2) - weight (s.down.val 0) (s.down.val 2) +
      weight (s.down.val 0) (s.down.val 1) = 0 := by
  rcases s.down.property with h | ⟨v, h⟩
  · simp [weight, (h 0).1, (h 0).2, (h 1).1, (h 1).2]
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases v <;> dsimp at h0 h1 h2 <;>
      simp only [weight] <;> split_ifs <;> omega

noncomputable def cochain : ((Y.{u}).chainComplex (R.{u})).X 1 ⟶ (R.{u}) :=
  ((Y.{u}).isColimitChainComplexXCofan (R.{u}) 1).desc
    (Cofan.mk (R.{u}) (fun s ↦ weight (s.down.val 0) (s.down.val 1) • 𝟙 (R.{u})))

theorem cochain_ι (s : (Y.{u}).obj (op (SimplexCategory.mk 1))) :
    (Y.{u}).ιChainComplex s ≫ (cochain.{u}) = weight (s.down.val 0) (s.down.val 1) • 𝟙 (R.{u}) :=
  ((Y.{u}).isColimitChainComplexXCofan (R.{u}) 1).fac _ ⟨s⟩

theorem cochain_d : ((Y.{u}).chainComplex (R.{u})).d 2 1 ≫ (cochain.{u}) = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  erw [SSet.ιChainComplex_d_assoc]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, comp_zero]
  simp only [cochain_ι]
  erw [Fin.sum_univ_three]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, neg_one_sq, one_smul, neg_one_zsmul]
  change weight (s.down.val 1) (s.down.val 2) • 𝟙 (R.{u}) +
    -(weight (s.down.val 0) (s.down.val 2) • 𝟙 (R.{u})) +
    weight (s.down.val 0) (s.down.val 1) • 𝟙 (R.{u}) = 0
  rw [← neg_smul, ← add_smul, ← add_smul]
  convert zero_smul ℤ (𝟙 (R.{u})) using 1
  congr 1
  have := weight_cocycle s
  omega

def e01 : (Y.{u}).obj (op (SimplexCategory.mk 1)) := ⟨⟨edgeTuple 0 1, good_edgeTuple_zero 1⟩⟩

def e12 : (Y.{u}).obj (op (SimplexCategory.mk 1)) :=
  ⟨⟨edgeTuple 1 2, Or.inr ⟨0, by intro i; fin_cases i <;> simp [edgeTuple]⟩⟩⟩

def e20 : (Y.{u}).obj (op (SimplexCategory.mk 1)) :=
  ⟨⟨edgeTuple 2 0, Or.inr ⟨1, by intro i; fin_cases i <;> simp [edgeTuple]⟩⟩⟩

@[simp] theorem face_edgeTuple_zero (v w : ℕ) (h : good (edgeTuple v w)) :
    (Y.{u}).δ (0 : Fin 2) ⟨⟨edgeTuple v w, h⟩⟩ = (vertex.{u}) w := by
  apply ULift.ext
  apply Subtype.ext
  funext i
  fin_cases i
  rfl

@[simp] theorem face_edgeTuple_one (v w : ℕ) (h : good (edgeTuple v w)) :
    (Y.{u}).δ (1 : Fin 2) ⟨⟨edgeTuple v w, h⟩⟩ = (vertex.{u}) v := by
  apply ULift.ext
  apply Subtype.ext
  funext i
  fin_cases i
  rfl

noncomputable def cycle : (R.{u}) ⟶ ((Y.{u}).chainComplex (R.{u})).X 1 :=
  (Y.{u}).ιChainComplex (e01.{u}) + (Y.{u}).ιChainComplex (e12.{u}) + (Y.{u}).ιChainComplex (e20.{u})

theorem cycle_d : (cycle.{u}) ≫ ((Y.{u}).chainComplex (R.{u})).d 1 0 = 0 := by
  dsimp only [cycle]
  erw [Preadditive.add_comp, Preadditive.add_comp,
    SSet.ιChainComplex_d, SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  erw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [e01, e12, e20]
  erw [face_edgeTuple_zero, face_edgeTuple_one, face_edgeTuple_zero,
    face_edgeTuple_one, face_edgeTuple_zero, face_edgeTuple_one]
  norm_num
  abel

noncomputable def cycleClass : (R.{u}) ⟶ (Y.{u}).homology (R.{u}) 1 :=
  ((Y.{u}).chainComplex (R.{u})).liftCycles (cycle.{u}) 0 (by simp) (cycle_d.{u}) ≫ ((Y.{u}).chainComplex (R.{u})).homologyπ 1

noncomputable def character : (Y.{u}).homology (R.{u}) 1 ⟶ (R.{u}) :=
  ((Y.{u}).chainComplex (R.{u})).homologyι 1 ≫
    ((Y.{u}).chainComplex (R.{u})).descOpcycles (cochain.{u}) 2 (by simp) (cochain_d.{u})

theorem cycle_character : (cycleClass.{u}) ≫ (character.{u}) = 𝟙 (R.{u}) := by
  unfold cycleClass character
  erw [Category.assoc, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.p_descOpcycles]
  simp only [cycle, Preadditive.add_comp, cochain_ι]
  norm_num [e01, e12, e20, edgeTuple, weight]

theorem f_cochain : (SSet.chainComplexMap (f.{u}) (R.{u})).f 1 ≫ (cochain.{u}) = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  erw [SSet.ι_chainComplexMap_f_assoc, cochain_ι]
  simp [f, weight]

theorem f_character : SSet.homologyMap (f.{u}) (R.{u}) 1 ≫ (character.{u}) = 0 := by
  dsimp only [character, SSet.homologyMap]
  erw [← Category.assoc, HomologicalComplex.homologyι_naturality]
  erw [Category.assoc]
  have hz : HomologicalComplex.opcyclesMap (SSet.chainComplexMap (f.{u}) (R.{u})) 1 ≫
      ((Y.{u}).chainComplex (R.{u})).descOpcycles (cochain.{u}) 2 (by simp) (cochain_d.{u}) = 0 := by
    apply (cancel_epi (((X.{u}).chainComplex (R.{u})).pOpcycles 1)).1
    erw [HomologicalComplex.p_opcyclesMap_assoc,
      HomologicalComplex.p_descOpcycles, (f_cochain.{u}), comp_zero]
  rw [hz, comp_zero]

theorem homology_not_iso : ¬ IsIso (SSet.homologyMap (f.{u}) (R.{u}) 1) := by
  intro hi
  have hc : (character.{u}) = 0 := by
    apply (cancel_epi (SSet.homologyMap (f.{u}) (R.{u}) 1)).1
    simpa using (f_character.{u})
  have hid : (𝟙 (R.{u}) : (R.{u}) ⟶ (R.{u})) = 0 := by
    rw [← (cycle_character.{u}), hc, comp_zero]
  have hh := congrArg (fun k : (R.{u}) ⟶ (R.{u}) ↦ (k (ULift.up 1)).down) hid
  norm_num at hh

theorem disproof_of_tower_equivalence
    (tower_equivalence : WeakHomotopyEquivalence
      (realizationMap (towerMap (f.{u}) (square.{u}).w))) :
    ¬ (type_of% @OMA.S_mo_326644.main.{u}) := by
  intro h
  exact (homology_not_iso.{u}) ((h (X.{u}) (Y.{u}) (𝟙 (X.{u})) (b.{u}) (f.{u}) (square.{u}) tower_equivalence).2 1)

noncomputable section

abbrev Z : SSet.{u} := colimit (tower (b.{u}))

noncomputable def j (i : ℕ) : (Y.{u}) ⟶ (Z.{u}) := colimit.ι (tower (b.{u})) i

theorem j_next (i : ℕ) : (b.{u}) ≫ (j.{u}) (i + 1) = (j.{u}) i := by
  have h := colimit.w (tower (b.{u})) (homOfLE (Nat.le_add_right i 1))
  rw [show (tower (b.{u})).map (homOfLE (Nat.le_add_right i 1)) = (b.{u}) from
    Functor.ofSequence_map_homOfLE_succ _ i] at h
  change (b.{u}) ≫ (j.{u}) (i + 1) = (j.{u}) i at h
  exact h

noncomputable def degreeColimit (n : ℕ) :=
  isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌))
    (colimit.isColimit (tower (b.{u})))

theorem j_surj (n : ℕ) (s : (Z.{u}).obj (op ⦋n⦌)) :
    ∃ i t, ((j.{u}) i).app (op ⦋n⦌) t = s :=
  Types.jointly_surjective_of_isColimit ((degreeColimit.{u}) n) s

def coneY {n : ℕ} (s : (Y.{u}).obj (op ⦋n⦌)) : (Y.{u}).obj (op ⦋n + 1⦌) :=
  ⟨⟨Fin.cons 0 (shift ∘ s.down.val), Or.inl (by
    intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp
    · change shift (s.down.val k) ≠ 1 ∧ shift (s.down.val k) ≠ 2
      unfold shift
      split_ifs <;> omega)⟩⟩

theorem coneY_b {n : ℕ} (s : (Y.{u}).obj (op ⦋n⦌)) :
    (coneY.{u}) ((b.{u}).app _ s) = (b.{u}).app _ ((coneY.{u}) s) := by
  apply ULift.ext
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rfl
  · rfl

noncomputable def coneCocone (n : ℕ) :
    Cocone (tower (b.{u}) ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)) where
  pt := (Z.{u}).obj (op ⦋n + 1⦌)
  ι := NatTrans.ofSequence (fun i ↦ ↾fun s ↦ ((j.{u}) (i + 1)).app _ ((coneY.{u}) s)) (by
    intro i
    have hb : (tower (b.{u})).map (homOfLE (Nat.le_add_right i 1)) = (b.{u}) :=
      Functor.ofSequence_map_homOfLE_succ _ i
    change ((tower (b.{u})).map (homOfLE (Nat.le_add_right i 1))).app (op ⦋n⦌) ≫
      (↾fun s ↦ ((j.{u}) (i + 2)).app _ ((coneY.{u}) s)) =
        (↾fun s ↦ ((j.{u}) (i + 1)).app _ ((coneY.{u}) s))
    rw [hb]
    ext s
    change (Y.{u}).obj (op ⦋n⦌) at s
    change ((j.{u}) (i + 2)).app _ ((coneY.{u}) ((b.{u}).app _ s)) = ((j.{u}) (i + 1)).app _ ((coneY.{u}) s)
    rw [(coneY_b.{u})]
    exact congrArg (fun k : (Y.{u}) ⟶ (Z.{u}) ↦
      k.app (op ⦋n + 1⦌) ((coneY.{u}) s)) ((j_next.{u}) (i + 1)))

noncomputable def cone (n : ℕ) : (Z.{u}).obj (op ⦋n⦌) → (Z.{u}).obj (op ⦋n + 1⦌) :=
  ((degreeColimit.{u}) n).desc ((coneCocone.{u}) n)

theorem cone_j (n i : ℕ) (s : (Y.{u}).obj (op ⦋n⦌)) :
    (cone.{u}) n (((j.{u}) i).app _ s) = ((j.{u}) (i + 1)).app _ ((coneY.{u}) s) :=
  ConcreteCategory.congr_hom (((degreeColimit.{u}) n).fac ((coneCocone.{u}) n) i) s

def upMap {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) : ⦋n + 1⦌ ⟶ ⦋m + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cons 0 (fun i ↦ (φ.toOrderHom i).succ), by
    intro i k hik
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases k using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero _ hik).elim
      | succ k =>
        exact Fin.succ_le_succ_iff.mpr (φ.toOrderHom.monotone
          (Fin.succ_le_succ_iff.mp hik))⟩

theorem cone_map {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (s : (Z.{u}).obj (op ⦋m⦌)) :
    (cone.{u}) n ((Z.{u}).map φ.op s) = (Z.{u}).map (upMap φ).op ((cone.{u}) m s) := by
  obtain ⟨i, s, rfl⟩ := (j_surj.{u}) m s
  have hn := ConcreteCategory.congr_hom (((j.{u}) i).naturality φ.op) s
  have hn' := ConcreteCategory.congr_hom (((j.{u}) (i + 1)).naturality (upMap φ).op) ((coneY.{u}) s)
  change ((j.{u}) (i + 1)).app _ ((Y.{u}).map (upMap φ).op ((coneY.{u}) s)) =
    (Z.{u}).map (upMap φ).op (((j.{u}) (i + 1)).app _ ((coneY.{u}) s)) at hn'
  change ((j.{u}) i).app _ ((Y.{u}).map φ.op s) = (Z.{u}).map φ.op (((j.{u}) i).app _ s) at hn
  rw [← hn, (cone_j.{u}), (cone_j.{u}), ← hn']
  congr 1
  apply ULift.ext
  apply Subtype.ext
  funext k
  refine Fin.cases ?_ (fun k ↦ ?_) k <;> rfl

theorem cone_face (n : ℕ) (s : (Z.{u}).obj (op ⦋n⦌)) :
    (Z.{u}).map (SimplexCategory.δ (0 : Fin (n + 2))).op ((cone.{u}) n s) = s := by
  obtain ⟨i, s, rfl⟩ := (j_surj.{u}) n s
  rw [(cone_j.{u})]
  have hn := ConcreteCategory.congr_hom
    (((j.{u}) (i + 1)).naturality (SimplexCategory.δ (0 : Fin (n + 2))).op) ((coneY.{u}) s)
  have hs : (Y.{u}).map (SimplexCategory.δ (0 : Fin (n + 2))).op ((coneY.{u}) s) =
      (b.{u}).app _ s := by
    apply ULift.ext
    apply Subtype.ext
    funext k
    rfl
  change ((j.{u}) (i + 1)).app _ ((Y.{u}).map _ ((coneY.{u}) s)) = _ at hn
  rw [hs] at hn
  exact hn.symm.trans (congrArg (fun k : (Y.{u}) ⟶ (Z.{u}) ↦
    k.app (op ⦋n⦌) s) ((j_next.{u}) i))

noncomputable def p : (Z.{u}).obj (op ⦋0⦌) := ((j.{u}) 0).app _ ((vertex.{u}) 0)

theorem j_point (i : ℕ) : ((j.{u}) i).app _ ((vertex.{u}) 0) = (p.{u}) := by
  induction i with
  | zero => rfl
  | succ i hi =>
    have h := congrArg (fun k : (Y.{u}) ⟶ (Z.{u}) ↦
      k.app (op ⦋0⦌) ((vertex.{u}) 0)) ((j_next.{u}) i)
    have hb : (b.{u}).app (op ⦋0⦌) ((vertex.{u}) 0) = (vertex.{u}) 0 := by
      apply ULift.ext
      apply Subtype.ext
      funext k
      rfl
    simp only [NatTrans.comp_app, types_comp_apply, hb] at h
    exact h.trans hi

theorem cone_tip (n : ℕ) (s : (Z.{u}).obj (op ⦋n⦌)) :
    (Z.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op ((cone.{u}) n s) = (p.{u}) := by
  obtain ⟨i, s, rfl⟩ := (j_surj.{u}) n s
  rw [(cone_j.{u})]
  have hn := ConcreteCategory.congr_hom
    (((j.{u}) (i + 1)).naturality (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op) ((coneY.{u}) s)
  change ((j.{u}) (i + 1)).app _ ((vertex.{u}) 0) = _ at hn
  exact hn.symm.trans ((j_point.{u}) (i + 1))

theorem cone_point :
    (cone.{u}) 0 (p.{u}) = (Z.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (p.{u}) := by
  change (cone.{u}) 0 (((j.{u}) 0).app _ ((vertex.{u}) 0)) = _
  rw [(cone_j.{u}), ← (j_point.{u}) 1]
  have h := ConcreteCategory.congr_hom
    (((j.{u}) 1).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) ((vertex.{u}) 0)
  change ((j.{u}) 1).app _ ((Y.{u}).map _ ((vertex.{u}) 0)) = _ at h
  have hs : (coneY.{u}) ((vertex.{u}) 0) =
      (Y.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ((vertex.{u}) 0) := by
    apply ULift.ext
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  rw [hs]
  exact h

open scoped unitInterval

def mix {ι : Type} [Fintype ι] (r : unitInterval)
    (s t : stdSimplex ℝ ι) : stdSimplex ℝ ι :=
  ⟨(r : ℝ) • s.val + (1 - (r : ℝ)) • t.val,
    convex_stdSimplex ℝ ι s.property t.property r.property.1
      (sub_nonneg.mpr r.property.2) (by ring)⟩

@[simp] theorem mix_zero {ι : Type} [Fintype ι] (s t : stdSimplex ℝ ι) :
    mix 0 s t = t := by
  apply Subtype.ext
  simp [mix]

@[simp] theorem mix_one {ι : Type} [Fintype ι] (s t : stdSimplex ℝ ι) :
    mix 1 s t = s := by
  apply Subtype.ext
  simp [mix]

theorem map_mix {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → κ)
    (r : unitInterval) (s t : stdSimplex ℝ ι) :
    stdSimplex.map g (mix r s t) = mix r (stdSimplex.map g s) (stdSimplex.map g t) := by
  apply Subtype.ext
  exact (map_add (FunOnFinite.linearMap ℝ ℝ g) _ _).trans
    (congrArg₂ (· + ·) (map_smul (FunOnFinite.linearMap ℝ ℝ g) _ _)
      (map_smul (FunOnFinite.linearMap ℝ ℝ g) _ _))

def weights {n : ℕ} (r : unitInterval) (t : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex ℝ (Fin (n + 2)) :=
  mix r (stdSimplex.vertex 0) (stdSimplex.map Fin.succ t)

theorem weights_map {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (r : unitInterval)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map (upMap φ).toOrderHom (weights r t) =
      weights r (stdSimplex.map φ.toOrderHom t) := by
  rw [weights, map_mix, stdSimplex.map_vertex, stdSimplex.map_comp_apply,
    weights, stdSimplex.map_comp_apply]
  rfl

theorem weights_continuous (n : ℕ) :
    Continuous (fun q : unitInterval × stdSimplex ℝ (Fin (n + 1)) ↦ weights q.1 q.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : unitInterval × stdSimplex ℝ (Fin (n + 1)) ↦
    (q.1 : ℝ) • (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2))).val +
      (1 - (q.1 : ℝ)) • (stdSimplex.map Fin.succ q.2).val)
  fun_prop

def pointReal {A : SSet.{u}} (v : A.obj (op ⦋0⦌)) : Realization A :=
  Quot.mk (Glue A) ⟨⟨0, v⟩, stdSimplex.vertex 0⟩

def rawCone (n : ℕ) (s : (Z.{u}).obj (op ⦋n⦌))
    (t : stdSimplex ℝ (Fin (n + 1))) : C(unitInterval, Realization (Z.{u})) where
  toFun r := Quot.mk (Glue (Z.{u})) ⟨⟨n + 1, (cone.{u}) n s⟩, weights r t⟩
  continuous_toFun := continuous_quot_mk.comp (continuous_sigmaMk.comp
    ((weights_continuous n).comp (continuous_id.prodMk continuous_const)))

theorem rawCone_identify {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (s : (Z.{u}).obj (op ⦋m⦌)) (t : stdSimplex ℝ (Fin (n + 1))) :
    (rawCone.{u}) n ((Z.{u}).map φ.op s) t = (rawCone.{u}) m s (stdSimplex.map φ.toOrderHom t) := by
  ext r
  change Quot.mk (Glue (Z.{u})) ⟨⟨n + 1, (cone.{u}) n ((Z.{u}).map φ.op s)⟩, weights r t⟩ = _
  rw [(cone_map.{u})]
  exact (Quot.sound (Glue.identify (upMap φ) ((cone.{u}) m s) (weights r t))).trans
    (congrArg (fun u ↦ Quot.mk (Glue (Z.{u})) ⟨⟨m + 1, (cone.{u}) m s⟩, u⟩) (weights_map φ r t))

def conePath : C(Realization (Z.{u}), C(unitInterval, Realization (Z.{u}))) where
  toFun := Quot.lift (fun ⟨⟨n, s⟩, t⟩ ↦ (rawCone.{u}) n s t) (by
    intro aa bb h
    cases h with
    | identify φ s t => exact (rawCone_identify.{u}) φ s t)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma
    rintro ⟨n, s⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp
      ((weights_continuous n).comp continuous_swap))

theorem conePath_zero (x : Realization (Z.{u})) : (conePath.{u}) x 0 = x := by
  induction x using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨n, s⟩, t⟩
    change Quot.mk (Glue (Z.{u})) ⟨⟨n + 1, (cone.{u}) n s⟩, weights 0 t⟩ = _
    have h := Quot.sound (Glue.identify (SimplexCategory.δ (0 : Fin (n + 2)))
      ((cone.{u}) n s) t)
    rw [(cone_face.{u})] at h
    have he : (fun i ↦ (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i) = Fin.succ := by
      funext i
      rfl
    simpa only [weights, mix_zero, he] using h.symm

theorem conePath_one (x : Realization (Z.{u})) : (conePath.{u}) x 1 = pointReal (p.{u}) := by
  induction x using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨n, s⟩, t⟩
    change Quot.mk (Glue (Z.{u})) ⟨⟨n + 1, (cone.{u}) n s⟩, weights 1 t⟩ = _
    have h := Quot.sound (Glue.identify (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
      ((cone.{u}) n s) (stdSimplex.vertex 0))
    rw [(cone_tip.{u})] at h
    simpa only [weights, mix_one, stdSimplex.map_vertex, SimplexCategory.const_apply,
      pointReal] using h.symm

theorem conePath_point (r : unitInterval) : (conePath.{u}) (pointReal (p.{u})) r = pointReal (p.{u}) := by
  change Quot.mk (Glue (Z.{u})) ⟨⟨1, (cone.{u}) 0 (p.{u})⟩, weights r (stdSimplex.vertex 0)⟩ = _
  rw [(cone_point.{u})]
  have h := Quot.sound (Glue.identify (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (p.{u})
    (weights r (stdSimplex.vertex 0)))
  exact h.trans (congrArg (fun t ↦ Quot.mk (Glue (Z.{u})) ⟨⟨0, (p.{u})⟩, t⟩)
    (Subsingleton.elim _ _))

abbrev T : SSet.{u} := colimit (tower (𝟙 (X.{u})))

def tj (i : ℕ) : (X.{u}) ⟶ (T.{u}) := colimit.ι (tower (𝟙 (X.{u}))) i

def sourceVertex : (T.{u}).obj (op ⦋0⦌) := ((tj.{u}) 0).app _ PUnit.unit

theorem tj_same (i : ℕ) (n : SimplexCategoryᵒᵖ) (s : (X.{u}).obj n) :
    ((tj.{u}) i).app n s = ((tj.{u}) 0).app n PUnit.unit := by
  have h := colimit.w (tower (𝟙 (X.{u}))) (homOfLE (Nat.zero_le i))
  have hh := congrArg (fun k : (X.{u}) ⟶ (T.{u}) ↦ k.app n PUnit.unit) h
  have hs : ((tower (𝟙 (X.{u}))).map (homOfLE (Nat.zero_le i))).app n PUnit.unit = s := by
    change (_ : (X.{u}).obj n) = s
    exact Subsingleton.elim _ _
  change ((tj.{u}) i).app n
    (((tower (𝟙 (X.{u}))).map (homOfLE (Nat.zero_le i))).app n PUnit.unit) =
      ((tj.{u}) 0).app n PUnit.unit at hh
  rw [hs] at hh
  exact hh

instance (n : SimplexCategoryᵒᵖ) : Subsingleton ((T.{u}).obj n) where
  allEq s t := by
    have hc := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
      (colimit.isColimit (tower (𝟙 (X.{u}))))
    obtain ⟨i, s, rfl⟩ := Types.jointly_surjective_of_isColimit hc s
    obtain ⟨k, t, rfl⟩ := Types.jointly_surjective_of_isColimit hc t
    exact ((tj_same.{u}) i n s).trans ((tj_same.{u}) k n t).symm

theorem real_eq_point {A : SSet.{u}} [∀ n, Subsingleton (A.obj n)]
    (v : A.obj (op ⦋0⦌)) (x : Realization A) : x = pointReal v := by
  induction x using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨n, s⟩, t⟩
    have h := Quot.sound (Glue.identify (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) v t)
    have hs : A.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v = s := Subsingleton.elim _ _
    rw [hs] at h
    exact h.trans (congrArg (fun t ↦ Quot.mk (Glue A) ⟨⟨0, v⟩, t⟩)
      (Subsingleton.elim _ _))

instance : Subsingleton (Realization (T.{u})) where
  allEq x y := (real_eq_point (sourceVertex.{u}) x).trans
    (real_eq_point (sourceVertex.{u}) y).symm

def sourcePoint : Realization (T.{u}) := pointReal (sourceVertex.{u})

theorem tower_image :
    realizationMap (towerMap (f.{u}) (square.{u}).w) (sourcePoint.{u}) = pointReal (p.{u}) := by
  change Quot.mk (Glue (Z.{u}))
    ⟨⟨0, (towerMap (f.{u}) (square.{u}).w).app _ (sourceVertex.{u})⟩,
      stdSimplex.vertex 0⟩ = _
  apply congrArg (fun v ↦ Quot.mk (Glue (Z.{u})) ⟨⟨0, v⟩, stdSimplex.vertex 0⟩)
  change ((colimit.ι (tower (𝟙 (X.{u}))) 0) ≫ towerMap (f.{u}) (square.{u}).w).app _
    PUnit.unit = (p.{u})
  unfold towerMap
  rw [ι_colimMap]
  rfl

theorem loops_contract (n : ℕ)
    (q : GenLoop (Fin (n + 1)) (Realization (Z.{u})) (pointReal (p.{u}))) :
    GenLoop.Homotopic q GenLoop.const := by
  refine ⟨{
    toFun := fun a ↦ (conePath.{u}) (q a.2) a.1
    continuous_toFun := ?_
    map_zero_left := fun y ↦ (conePath_zero.{u}) (q y)
    map_one_left := fun y ↦ (conePath_one.{u}) (q y)
    prop' := ?_ }⟩
  · exact continuous_eval.comp (((conePath.{u}).continuous.comp
      (q.val.continuous.comp continuous_snd)).prodMk continuous_fst)
  · intro r y hy
    change (conePath.{u}) (q y) r = q y
    have hq : q y = pointReal (p.{u}) := GenLoop.boundary q y hy
    rw [hq]
    exact (conePath_point.{u}) r

theorem tower_equivalence : WeakHomotopyEquivalence
    (realizationMap (towerMap (f.{u}) (square.{u}).w)) := by
  let g := realizationMap (towerMap (f.{u}) (square.{u}).w)
  have hg (x : Realization (T.{u})) : g x = pointReal (p.{u}) := by
    rw [Subsingleton.elim x (sourcePoint.{u})]
    exact (tower_image.{u})
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨(sourcePoint.{u}), ?_⟩
    rw [(tower_image.{u})]
    exact ⟨(⟨(conePath.{u}) y, (conePath_zero.{u}) y,
      (conePath_one.{u}) y⟩ : Path y (pointReal (p.{u})) ).symm⟩
  · intro x x' _
    rw [Subsingleton.elim x x']
  · intro n x
    constructor
    · intro q r _
      have hqr : q = r := GenLoop.ext _ _ (fun _ ↦ Subsingleton.elim _ _)
      rw [hqr]
    · intro q
      refine ⟨GenLoop.const, ?_⟩
      have he : mapLoop g (GenLoop.const (N := Fin (n + 1)) (x := x)) = GenLoop.const := by
        apply GenLoop.ext
        intro y
        rfl
      change GenLoop.Homotopic (mapLoop g GenLoop.const) q
      rw [he]
      have hc : ∀ q : GenLoop (Fin (n + 1)) (Realization (Z.{u})) (g x),
          GenLoop.Homotopic q GenLoop.const := by
        rw [hg x]
        exact (loops_contract.{u}) n
      exact (hc q).symm

end
end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326644.main) := by
  apply OMA.Work.disproof_of_tower_equivalence
  exact OMA.Work.tower_equivalence
