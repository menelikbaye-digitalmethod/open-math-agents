import OMAStatements.S_mo_148525

namespace MO148525

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite OMA.S_mo_148525

section TelescopeHelpers

variable {C : Type} [SmallCategory C] (F G : C ⥤ C)

private lemma iterObj_zero (x : C) : iterObj F 0 x = x := rfl

private lemma iterObj_succ_inner (k : ℕ) (w : C) :
    iterObj G k (G.obj w) = iterObj G (k + 1) w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G.obj (iterObj G k (G.obj w)) = G.obj (iterObj G (k + 1) w)
    rw [ih]

private def iterMap {C : Type} [Category C] (G : C ⥤ C) :
    ∀ (n : ℕ) {x y : C}, (x ⟶ y) → (iterObj G n x ⟶ iterObj G n y)
  | 0, _, _, f => f
  | n + 1, _, _, f => G.map (iterMap G n f)

private lemma iterMap_eq_shiftBy (n : ℕ) {x y : C} (f : x ⟶ y) :
    iterMap F n f =
      eqToHom (congrArg (fun t => iterObj F t x) (Nat.zero_add n).symm) ≫
        shiftBy F (a := 0) (b := 0) n f ≫
        eqToHom (congrArg (fun t => iterObj F t y) (Nat.zero_add n)) := by
  induction n with
  | zero => dsimp [iterMap, shiftBy]; simp; erw [Category.comp_id]
  | succ n ih =>
    dsimp [iterMap, shiftBy]
    rw [ih, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
    rfl

private lemma iterMap_id (n : ℕ) (x : C) : iterMap G n (𝟙 x) = 𝟙 (iterObj G n x) := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [iterMap]; rw [ih, G.map_id]; rfl

private lemma iterMap_comp (n : ℕ) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    iterMap G n (f ≫ g) = iterMap G n f ≫ iterMap G n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [iterMap]; rw [ih, G.map_comp]; rfl

private lemma iterMap_succ_inner (k : ℕ) {x y : C} (f : x ⟶ y) :
    iterMap G k (G.map f) =
      eqToHom (iterObj_succ_inner G k x) ≫
        iterMap G (k + 1) f ≫
        eqToHom (iterObj_succ_inner G k y).symm := by
  induction k with
  | zero =>
    change G.map f = eqToHom (iterObj_succ_inner G 0 x) ≫ G.map f ≫
      eqToHom (iterObj_succ_inner G 0 y).symm
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  | succ k ih =>
    dsimp [iterMap]
    rw [ih, G.map_comp, G.map_comp, eqToHom_map, eqToHom_map]
    rfl

private lemma shiftBy_id (d a : ℕ) (x : C) :
    shiftBy F (a := a) (b := a) d (𝟙 (iterObj F a x)) = 𝟙 (iterObj F (a + d) x) := by
  induction d with
  | zero => rfl
  | succ d ih => dsimp [shiftBy]; rw [ih, F.map_id]; rfl

private lemma shiftBy_comp (d a b c : ℕ) {x y z : C}
    (f : iterObj F a x ⟶ iterObj F b y) (g : iterObj F b y ⟶ iterObj F c z) :
    shiftBy F d (f ≫ g) = shiftBy F d f ≫ shiftBy F d g := by
  induction d with
  | zero => rfl
  | succ d ih => dsimp [shiftBy]; rw [ih, F.map_comp]; rfl

private lemma shiftBy_eqToHom (d a a' : ℕ) (ha : a = a') (x : C) :
    shiftBy F d (eqToHom (congrArg (fun t => iterObj F t x) ha)) =
      eqToHom (congrArg (fun t => iterObj F t x) (congrArg (· + d) ha)) := by
  subst ha; exact shiftBy_id F d a x

private lemma shiftBy_cast {a b d₁ d₂ : ℕ} (hd : d₁ = d₂) {x y : C}
    (f : iterObj F a x ⟶ iterObj F b y) :
    shiftBy F d₁ f =
      eqToHom (congrArg (fun t => iterObj F t x) (congrArg (a + ·) hd)) ≫
        shiftBy F d₂ f ≫
        eqToHom (congrArg (fun t => iterObj F t y) (congrArg (b + ·) hd.symm)) := by
  subst hd; simp

private lemma shiftBy_add (d₁ d₂ a b : ℕ) {x y : C}
    (f : iterObj F a x ⟶ iterObj F b y) :
    shiftBy F d₂ (shiftBy F d₁ f) =
      eqToHom (congrArg (fun t => iterObj F t x) (Nat.add_assoc a d₁ d₂)) ≫
        shiftBy F (d₁ + d₂) f ≫
        eqToHom (congrArg (fun t => iterObj F t y) (Nat.add_assoc b d₁ d₂).symm) := by
  induction d₂ with
  | zero => simp [shiftBy]
  | succ d₂ ih =>
    dsimp [shiftBy]
    rw [ih, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
    rfl

private lemma shiftHom_refl {n m k : ℕ} (hn : n ≤ k) (hm : m ≤ k) {x y : C}
    (f : iterObj F (k - n) x ⟶ iterObj F (k - m) y) :
    shiftHom F hn hm le_rfl f = f := by
  have hk0 : ∀ {d : ℕ} (hd : d = 0) {a b : ℕ} {u v : C}
      (g : iterObj F a u ⟶ iterObj F b v),
      shiftBy F d g = eqToHom (by subst hd; rfl) ≫ g ≫ eqToHom (by subst hd; rfl) := by
    intro d hd a b u v g; subst hd; simp [shiftBy]
  dsimp [shiftHom]
  rw [hk0 (Nat.sub_self k)]
  simp

private lemma shiftHom_eq_self {n m k₁ k₂ : ℕ} {hn : n ≤ k₁} {hm : m ≤ k₁} {hk : k₁ ≤ k₂}
    (heq : k₁ = k₂) {x y : C} (f : iterObj F (k₁ - n) x ⟶ iterObj F (k₁ - m) y) :
    shiftHom F hn hm hk f =
      eqToHom (congrArg (fun t => iterObj F (t - n) x) heq.symm) ≫ f ≫
        eqToHom (congrArg (fun t => iterObj F (t - m) y) heq) := by
  subst heq; simp [shiftHom_refl]

private lemma shiftHom_id {n k k' : ℕ} (hn : n ≤ k) (hk : k ≤ k') (x : C) :
    shiftHom F hn hn hk (𝟙 (iterObj F (k - n) x)) = 𝟙 (iterObj F (k' - n) x) := by
  dsimp [shiftHom]; rw [shiftBy_id]; simp

private lemma shiftHom_comp {n m l k k' : ℕ} (hn : n ≤ k) (hm : m ≤ k) (hl : l ≤ k)
    (hk : k ≤ k') {x y z : C}
    (f : iterObj F (k - n) x ⟶ iterObj F (k - m) y)
    (g : iterObj F (k - m) y ⟶ iterObj F (k - l) z) :
    shiftHom F hn hl hk (f ≫ g) = shiftHom F hn hm hk f ≫ shiftHom F hm hl hk g := by
  dsimp [shiftHom]; rw [shiftBy_comp]; simp

private lemma shiftHom_trans {n m k₁ k₂ k₃ : ℕ} (hn : n ≤ k₁) (hm : m ≤ k₁)
    (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) {x y : C}
    (f : iterObj F (k₁ - n) x ⟶ iterObj F (k₁ - m) y) :
    shiftHom F (hn.trans h12) (hm.trans h12) h23 (shiftHom F hn hm h12 f) =
      shiftHom F hn hm (h12.trans h23) f := by
  dsimp [shiftHom]
  rw [shiftBy_comp, shiftBy_comp,
      shiftBy_eqToHom F (k₃ - k₂) (k₂ - n) (k₁ - n + (k₂ - k₁)) (by omega) x,
      shiftBy_eqToHom F (k₃ - k₂) (k₁ - m + (k₂ - k₁)) (k₂ - m) (by omega) y,
      shiftBy_add,
      shiftBy_cast F (show (k₂ - k₁) + (k₃ - k₂) = k₃ - k₁ by omega)]
  simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]

private def telescopeIn (n : ℕ) : C ⥤ Telescope C F where
  obj x := ⟨n, x⟩
  map f := ⟦⟨n, le_rfl, le_rfl, eqToHom (by rw [Nat.sub_self]; rfl) ≫ f ≫
    eqToHom (by rw [Nat.sub_self]; rfl)⟩⟧
  map_id x := by
    apply Quotient.sound
    refine ⟨n, le_rfl, le_rfl, ?_⟩
    simp [shiftHom_refl]
  map_comp {x y z} f g := by
    apply Quotient.sound
    refine ⟨n, le_rfl, (Nat.max_self n).le, ?_⟩
    dsimp
    rw [shiftHom_refl, shiftHom_eq_self F (Nat.max_self n),
        shiftHom_eq_self F (Nat.max_self n).symm, shiftHom_eq_self F (Nat.max_self n).symm]
    simp [eqToHom_trans_assoc, eqToHom_trans]

private def telescopeInIso (n : ℕ) : F ⋙ telescopeIn F (n + 1) ≅ telescopeIn F n :=
  NatIso.ofComponents
    (fun x =>
      { hom := ⟦⟨n + 1, Nat.le_refl (n + 1), Nat.le_succ n,
          eqToHom (by dsimp [telescopeIn]; rw [Nat.sub_self, show n + 1 - n = 1 by omega]; rfl)⟩⟧
        inv := ⟦⟨n + 1, Nat.le_succ n, Nat.le_refl (n + 1),
          eqToHom (by dsimp [telescopeIn]; rw [Nat.sub_self, show n + 1 - n = 1 by omega]; rfl)⟩⟧
        hom_inv_id := by
          apply Quotient.sound
          refine ⟨n + 1, (Nat.max_self (n + 1)).le, by dsimp [Functor.comp_obj, telescopeIn]; exact Nat.le_refl _, ?_⟩
          dsimp [Functor.comp_obj, telescopeIn]
          erw [shiftHom_eq_self F (Nat.max_self (n + 1)),
              shiftHom_eq_self F (Nat.max_self (n + 1)).symm,
              shiftHom_eq_self F (Nat.max_self (n + 1)).symm,
              shiftHom_refl]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id]
          erw [eqToHom_trans, eqToHom_refl]
        inv_hom_id := by
          apply Quotient.sound
          refine ⟨n + 1, (Nat.max_self (n + 1)).le, by dsimp [Functor.comp_obj, telescopeIn]; exact Nat.le_succ n, ?_⟩
          dsimp [Functor.comp_obj, telescopeIn]
          erw [shiftHom_eq_self F (Nat.max_self (n + 1)),
              shiftHom_eq_self F (Nat.max_self (n + 1)).symm,
              shiftHom_eq_self F (Nat.max_self (n + 1)).symm,
              shiftHom_id]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id]
          erw [eqToHom_trans, eqToHom_refl] })
    (fun {x y} f => by
      apply Quotient.sound
      refine ⟨n + 1, (Nat.max_self (n + 1)).le,
        by dsimp [Functor.comp_obj, telescopeIn]; omega, ?_⟩
      dsimp [Functor.comp_obj, Functor.comp_map, telescopeIn]
      have hf : shiftHom F (Nat.le_refl n) (Nat.le_refl n)
          (show n ≤ max (n + 1) n by omega)
          (eqToHom (by rw [Nat.sub_self]; rfl) ≫ f ≫
            eqToHom (by rw [Nat.sub_self]; rfl)) =
          eqToHom (by rw [show max (n + 1) n - n = 1 by omega]; rfl) ≫ F.map f ≫
            eqToHom (by rw [show max (n + 1) n - n = 1 by omega]; rfl) := by
        dsimp [shiftHom]
        have hstep : ∀ (d : ℕ) (hd : d = 1)
            (h1 : max (n + 1) n - n = (n - n) + d)
            (h2 : (n - n) + d = max (n + 1) n - n),
            eqToHom (congrArg (fun t => iterObj F t x) h1) ≫
              shiftBy F d (eqToHom (by rw [Nat.sub_self]; rfl) ≫ f ≫
                eqToHom (by rw [Nat.sub_self]; rfl)) ≫
              eqToHom (congrArg (fun t => iterObj F t y) h2) =
              eqToHom (by rw [show max (n + 1) n - n = 1 by omega]; rfl) ≫ F.map f ≫
                eqToHom (by rw [show max (n + 1) n - n = 1 by omega]; rfl) := by
          intro d hd h1 h2
          subst hd
          dsimp [shiftBy]
          simp [F.map_comp, eqToHom_map]
          erw [Category.assoc, eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
        exact hstep (max (n + 1) n - n) (by omega) (by omega) (by omega)
      erw [shiftHom_eq_self F (Nat.max_self (n + 1)),
          shiftHom_eq_self F (Nat.max_self (n + 1)).symm,
          shiftHom_eq_self F (Nat.max_self (n + 1)).symm,
          shiftHom_eq_self F (show max (n + 1) n = n + 1 by omega),
          shiftHom_eq_self F (show n + 1 = max (n + 1) n by omega),
          hf]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      erw [eqToHom_trans_assoc, eqToHom_trans])

private def levelIsoBy (n : ℕ) :
    ∀ (d : ℕ) (x : C), (⟨n + d, iterObj F d x⟩ : Telescope C F) ≅ ⟨n, x⟩
  | 0, _ => Iso.refl _
  | d + 1, x =>
    (telescopeInIso F (n + d)).app (iterObj F d x) ≪≫ levelIsoBy n d x

private lemma levelIsoBy_hom (n d : ℕ) (x : C) :
    (levelIsoBy F n d x).hom =
      ⟦⟨n + d, le_rfl, Nat.le_add_right n d,
        eqToHom (by rw [Nat.sub_self, Nat.add_sub_cancel_left]; rfl)⟩⟧ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((telescopeInIso F (n + d)).app (iterObj F d x) ≪≫ levelIsoBy F n d x).hom = _
    erw [Iso.trans_hom, ih]
    let m1 : (⟨n + (d + 1), iterObj F (d + 1) x⟩ : Telescope C F) ⟶ ⟨n + d, iterObj F d x⟩ :=
      ⟦⟨n + d + 1, by dsimp; omega, by dsimp; omega,
        eqToHom (by dsimp; rw [show n + d + 1 - (n + (d + 1)) = 0 by omega,
          show n + d + 1 - (n + d) = 1 by omega]; rfl)⟩⟧
    let m2 : (⟨n + d, iterObj F d x⟩ : Telescope C F) ⟶ ⟨n, x⟩ :=
      ⟦⟨n + d, Nat.le_refl (n + d), Nat.le_add_right n d,
        eqToHom (by rw [Nat.sub_self, Nat.add_sub_cancel_left]; rfl)⟩⟧
    change m1 ≫ m2 = _
    dsimp [m1, m2]
    apply Quotient.sound
    refine ⟨n + (d + 1), by dsimp; omega, Nat.le_refl _, ?_⟩
    dsimp
    rw [shiftHom_eq_self F (show max (n + d + 1) (n + d) = n + (d + 1) by omega),
        shiftHom_eq_self F (show n + d + 1 = max (n + d + 1) (n + d) by omega),
        shiftHom_refl]
    dsimp [shiftHom]
    have hstep : ∀ (K : ℕ) (hK : K = n + d + 1) (m : ℕ) (hm : m = 1)
        (w1 : iterObj F (n + d + 1 - (n + (d + 1))) (iterObj F (d + 1) x) ⟶
          iterObj F (n + d + 1 - (n + d)) (iterObj F d x))
        (hw1 : w1 = eqToHom (by rw [show n + d + 1 - (n + (d + 1)) = 0 by omega,
          show n + d + 1 - (n + d) = 1 by omega]; rfl))
        (h1 : K - (n + (d + 1)) = n + d + 1 - (n + (d + 1)))
        (h2 : n + d + 1 - (n + d) = K - (n + d))
        (h3 : K - (n + d) = (n + d - (n + d)) + m)
        (h4 : (n + d - n) + m = K - n),
        eqToHom (congrArg (fun t => iterObj F (t - (n + (d + 1))) (iterObj F (d + 1) x))
          (show n + (d + 1) = K by omega)) ≫
        ((eqToHom (congrArg (fun t => iterObj F t (iterObj F (d + 1) x)) h1) ≫
          w1 ≫
          eqToHom (congrArg (fun t => iterObj F t (iterObj F d x)) h2)) ≫
          eqToHom (congrArg (fun t => iterObj F t (iterObj F d x)) h3) ≫
          shiftBy F m (eqToHom (by rw [Nat.sub_self, Nat.add_sub_cancel_left]; rfl) :
            iterObj F (n + d - (n + d)) (iterObj F d x) ⟶ iterObj F (n + d - n) x) ≫
          eqToHom (congrArg (fun t => iterObj F t x) h4)) ≫
        eqToHom (congrArg (fun t => iterObj F (t - n) x)
          (show K = n + (d + 1) by omega)) =
        eqToHom (by rw [Nat.sub_self, Nat.add_sub_cancel_left]; rfl) := by
      intro K hK m hm w1 hw1 h1 h2 h3 h4
      subst hK hm hw1
      dsimp [shiftBy]
      simp [eqToHom_map, eqToHom_trans_assoc]
      erw [eqToHom_trans_assoc, eqToHom_trans]
    exact hstep (max (n + d + 1) (n + d)) (Nat.max_eq_left (Nat.le_succ _))
      (max (n + d + 1) (n + d) - (n + d)) (by omega) _ rfl
      (by omega) (by omega) (by omega) (by omega)

private def levelIso (n k : ℕ) (hn : n ≤ k) (x : C) :
    (⟨k, iterObj F (k - n) x⟩ : Telescope C F) ≅ ⟨n, x⟩ :=
  eqToIso (by congr 1; exact (Nat.add_sub_of_le hn).symm) ≪≫ levelIsoBy F n (k - n) x

private lemma levelIso_hom_aux (n k d : ℕ) (hd : k = n + d) (hn : n ≤ k) (x : C) :
    (eqToIso (by subst hd; rfl : (⟨k, iterObj F d x⟩ : Telescope C F) = ⟨n + d, iterObj F d x⟩) ≪≫
      levelIsoBy F n d x).hom =
      ⟦⟨k, le_rfl, hn, eqToHom (by rw [Nat.sub_self]; subst hd; rw [Nat.add_sub_cancel_left]; rfl)⟩⟧ := by
  subst hd
  simp only [eqToIso_refl, Iso.refl_trans, levelIsoBy_hom]

private lemma levelIso_hom (n k : ℕ) (hn : n ≤ k) (x : C) :
    (levelIso F n k hn x).hom =
      ⟦⟨k, le_rfl, hn, eqToHom (by rw [Nat.sub_self]; rfl)⟩⟧ := by
  have hd : n + (k - n) = k := Nat.add_sub_of_le hn
  exact levelIso_hom_aux F n k (k - n) hd.symm hn x

private lemma levelIso_inv (n k : ℕ) (hn : n ≤ k) (x : C) :
    (levelIso F n k hn x).inv =
      ⟦⟨k, hn, le_rfl, eqToHom (by rw [Nat.sub_self]; rfl)⟩⟧ := by
  apply Iso.inv_ext
  rw [levelIso_hom]
  apply Quotient.sound
  refine ⟨k, (Nat.max_self k).le, le_rfl, ?_⟩
  dsimp
  rw [shiftHom_eq_self F (Nat.max_self k),
      shiftHom_eq_self F (Nat.max_self k).symm,
      shiftHom_eq_self F (Nat.max_self k).symm,
      shiftHom_id]
  simp [eqToHom_trans]

private lemma telescope_hom_factor {n m k : ℕ} (ha : n ≤ k) (hb : m ≤ k) {x y : C}
    (f : iterObj F (k - n) x ⟶ iterObj F (k - m) y) :
    (⟦⟨k, ha, hb, f⟩⟧ : (⟨n, x⟩ : Telescope C F) ⟶ ⟨m, y⟩) =
      (levelIso F n k ha x).inv ≫
        (telescopeIn F k).map f ≫
        (levelIso F m k hb y).hom := by
  rw [levelIso_inv, levelIso_hom]
  dsimp [telescopeIn]
  apply Quotient.sound
  refine ⟨k, le_rfl, max_le le_rfl (max_le le_rfl le_rfl), ?_⟩
  dsimp
  rw [shiftHom_refl,
      shiftHom_eq_self F (show max k (max k k) = k by simp),
      shiftHom_eq_self F (show k = max k (max k k) by simp),
      shiftHom_eq_self F (show max k k = max k (max k k) by simp),
      shiftHom_eq_self F (Nat.max_self k).symm,
      shiftHom_eq_self F (Nat.max_self k).symm]
  simp [eqToHom_trans_assoc, eqToHom_trans]

end TelescopeHelpers

section AdjointPresheaf

variable {C : Type} [SmallCategory C] (F G : C ⥤ C) (adj : F ⊣ G)

private noncomputable def precompAdj :
    (whiskeringLeft Cᵒᵖ Cᵒᵖ Type).obj F.op ⊣ (whiskeringLeft Cᵒᵖ Cᵒᵖ Type).obj G.op :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun P =>
            { app := fun X => P.map (adj.counit.app X.unop).op
              naturality := fun X Y f => by
                dsimp
                rw [← P.map_comp, ← P.map_comp, ← Quiver.Hom.op_unop f, ← op_comp, ← op_comp]
                congr 2
                exact (adj.counit.naturality f.unop).symm }
          naturality := fun P Q η => by
            ext X a
            dsimp
            exact ConcreteCategory.congr_hom (η.naturality (adj.counit.app X.unop).op).symm a }
      counit :=
        { app := fun Q =>
            { app := fun X => Q.map (adj.unit.app X.unop).op
              naturality := fun X Y f => by
                dsimp
                rw [← Q.map_comp, ← Q.map_comp, ← Quiver.Hom.op_unop f, ← op_comp, ← op_comp]
                congr 2
                exact (adj.unit.naturality f.unop).symm }
          naturality := fun P Q η => by
            ext X a
            dsimp
            exact ConcreteCategory.congr_hom (η.naturality (adj.unit.app X.unop).op).symm a }
      left_triangle := by
        ext P X a
        dsimp
        exact congrArg (fun f : P.obj (op (F.obj X.unop)) ⟶ P.obj (op (F.obj X.unop)) => f a)
          (by rw [← P.map_comp, ← op_comp, adj.left_triangle_components (unop X)]; simp :
            P.map (adj.counit.app (F.obj X.unop)).op ≫ P.map (F.map (adj.unit.app X.unop)).op =
              𝟙 _)
      right_triangle := by
        ext Q X a
        dsimp
        exact congrArg (fun f : Q.obj (op (G.obj X.unop)) ⟶ Q.obj (op (G.obj X.unop)) => f a)
          (by rw [← Q.map_comp, ← op_comp, adj.right_triangle_components (unop X)]; simp :
            Q.map (G.map (adj.counit.app X.unop)).op ≫ Q.map (adj.unit.app (G.obj X.unop)).op =
              𝟙 _) }

private noncomputable def lanIsoPrecomp :
    G.op.lan ≅ (whiskeringLeft Cᵒᵖ Cᵒᵖ Type).obj F.op :=
  Adjunction.leftAdjointUniq (G.op.lanAdjunction (Type)) (precompAdj F G adj)

private noncomputable def indMapInclusionIso :
    indMap G ⋙ Ind.inclusion C ≅
      Ind.inclusion C ⋙ (whiskeringLeft Cᵒᵖ Cᵒᵖ Type).obj F.op :=
  isoWhiskerLeft (ObjectProperty.lift (IsIndObject (C := C)) (Ind.inclusion C ⋙ G.op.lan) _)
    (isoWhiskerRight (Ind.equivalence C).counitIso (ObjectProperty.ι _)) ≪≫
    isoWhiskerLeft (Ind.inclusion C) (lanIsoPrecomp F G adj)

end AdjointPresheaf

section IterAdjAndForward

variable {C : Type} [SmallCategory C] (F G : C ⥤ C) (adj : F ⊣ G)

private def iterAdj :
    ∀ (d : ℕ) {x y : C}, (iterObj F d x ⟶ y) ≃ (x ⟶ iterObj G d y)
  | 0, _, _ => Equiv.refl _
  | d + 1, x, y =>
    (adj.homEquiv (iterObj F d x) y).trans
      ((iterAdj d).trans
        { toFun := fun f => f ≫ eqToHom (iterObj_succ_inner G d y)
          invFun := fun f => f ≫ eqToHom (iterObj_succ_inner G d y).symm
          left_inv := fun f => by simp
          right_inv := fun f => by simp })

private lemma iterAdj_naturality_left (d : ℕ) {x' x y : C}
    (u : x' ⟶ x) (f : iterObj F d x ⟶ y) :
    iterAdj F G adj d (iterMap F d u ≫ f) = u ≫ iterAdj F G adj d f := by
  induction d generalizing y with
  | zero => rfl
  | succ d ih =>
    change ((iterAdj F G adj d) (adj.homEquiv (iterObj F d x') y
        (F.map (iterMap F d u) ≫ f))) ≫ eqToHom (iterObj_succ_inner G d y) = _
    erw [adj.homEquiv_naturality_left, ih]
    simp only [Category.assoc]
    rfl

private lemma iterAdj_naturality_right (d : ℕ) {x y y' : C}
    (f : iterObj F d x ⟶ y) (g : y ⟶ y') :
    iterAdj F G adj d (f ≫ g) = iterAdj F G adj d f ≫ iterMap G d g := by
  induction d generalizing y y' with
  | zero => rfl
  | succ d ih =>
    change ((iterAdj F G adj d) (adj.homEquiv (iterObj F d x) y' (f ≫ g))) ≫
        eqToHom (iterObj_succ_inner G d y') =
      ((iterAdj F G adj d) (adj.homEquiv (iterObj F d x) y f) ≫
        eqToHom (iterObj_succ_inner G d y)) ≫ iterMap G (d + 1) g
    erw [adj.homEquiv_naturality_right, ih, iterMap_succ_inner]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma iterAdj_succ_map (d : ℕ) {x y : C} (f : iterObj F d x ⟶ y) :
    iterAdj F G adj (d + 1) (F.map f) =
      iterAdj F G adj d f ≫
        iterMap G d (adj.unit.app y) ≫
        eqToHom (iterObj_succ_inner G d (F.obj y)) := by
  change ((iterAdj F G adj d) (adj.homEquiv (iterObj F d x) (F.obj y) (F.map f))) ≫
      eqToHom (iterObj_succ_inner G d (F.obj y)) = _
  have h1 : adj.homEquiv (iterObj F d x) (F.obj y) (F.map f) = f ≫ adj.unit.app y := by
    rw [adj.homEquiv_unit]
    exact (adj.unit.naturality f).symm
  rw [h1, iterAdj_naturality_right]
  simp

private def seqObj (n m : ℕ) (z : C) (d : ℕ) : C :=
  iterObj G ((max n m - n) + d) (iterObj F ((max n m - m) + d) z)

private def seqStep (n m : ℕ) (z : C) (d : ℕ) :
    seqObj F G n m z d ⟶ seqObj F G n m z (d + 1) :=
  iterMap G ((max n m - n) + d) (adj.unit.app (iterObj F ((max n m - m) + d) z)) ≫
    eqToHom (iterObj_succ_inner G ((max n m - n) + d) (iterObj F ((max n m - m) + (d + 1)) z))

private def seqDiagram (n m : ℕ) (z : C) : ℕ ⥤ C :=
  Functor.ofSequence (seqStep F G adj n m z)

private lemma iterAdj_shiftHom {n m : ℕ} (x z : C) (d₁ d₂ : ℕ) (hle : d₁ ≤ d₂)
    (f : iterObj F ((max n m - n) + d₁) x ⟶ iterObj F ((max n m - m) + d₁) z) :
    iterAdj F G adj ((max n m - n) + d₁) f ≫
        (seqDiagram F G adj n m z).map (homOfLE hle) =
      iterAdj F G adj ((max n m - n) + d₂)
        (eqToHom (by congr 1; omega) ≫
          shiftHom F (by omega : n ≤ max n m + d₁) (by omega : m ≤ max n m + d₁)
            (by omega : max n m + d₁ ≤ max n m + d₂)
            (eqToHom (by congr 1; omega) ≫ f ≫ eqToHom (by congr 1; omega)) ≫
          eqToHom (by congr 1; omega)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction t with
  | zero =>
    dsimp only [Nat.add_zero]
    rw [show homOfLE hle = 𝟙 d₁ from rfl, (seqDiagram F G adj n m z).map_id]
    erw [Category.comp_id]
    rw [shiftHom_refl]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    congr 1
  | succ t ih =>
    have h1 : d₁ ≤ d₁ + t := Nat.le_add_right d₁ t
    have h2 : d₁ + t ≤ d₁ + (t + 1) := Nat.le_add_right _ 1
    have hcomp : (seqDiagram F G adj n m z).map (homOfLE (h1.trans h2)) =
        (seqDiagram F G adj n m z).map (homOfLE h1) ≫
          (seqDiagram F G adj n m z).map (homOfLE h2) := by
      rw [← Functor.map_comp]
      rfl
    rw [show (homOfLE hle : d₁ ⟶ d₁ + (t + 1)) = homOfLE (h1.trans h2) from rfl, hcomp]
    erw [← Category.assoc, ih h1]
    dsimp [seqDiagram]
    rw [Functor.ofSequence_map_homOfLE_succ]
    dsimp [seqStep]
    have hs := iterAdj_succ_map F G adj ((max n m - n) + (d₁ + t))
      ((eqToHom (by congr 1; omega) :
          iterObj F ((max n m - n) + (d₁ + t)) x ⟶ iterObj F (max n m + (d₁ + t) - n) x) ≫
        shiftHom F (by omega : n ≤ max n m + d₁) (by omega : m ≤ max n m + d₁)
          (by omega : max n m + d₁ ≤ max n m + (d₁ + t))
          (eqToHom (by congr 1; omega) ≫ f ≫ eqToHom (by congr 1; omega)) ≫
        (eqToHom (by congr 1; omega) :
          iterObj F (max n m + (d₁ + t) - m) z ⟶ iterObj F ((max n m - m) + (d₁ + t)) z))
    change _ = iterAdj F G adj ((max n m - n) + (d₁ + t) + 1) _
    erw [← hs]
    congr 1
    rw [← shiftHom_trans F (by omega : n ≤ max n m + d₁) (by omega : m ≤ max n m + d₁)
          (by omega : max n m + d₁ ≤ max n m + (d₁ + t))
          (by omega : max n m + (d₁ + t) ≤ max n m + (d₁ + (t + 1)))]
    dsimp [shiftHom]
    have hstep : ∀ (s : ℕ) (hs1 : s = 1)
        (w : iterObj F ((max n m - n) + (d₁ + t)) x ⟶ iterObj F ((max n m - m) + (d₁ + t)) z)
        (w' : iterObj F (max n m + (d₁ + t) - n) x ⟶ iterObj F (max n m + (d₁ + t) - m) z)
        (hw : w = eqToHom (by congr 1; omega) ≫ w' ≫ eqToHom (by congr 1; omega))
        (h1' : max n m + (d₁ + (t + 1)) - n = max n m + (d₁ + t) - n + s)
        (h2' : max n m + (d₁ + t) - m + s = max n m + (d₁ + (t + 1)) - m)
        (ha1 : F.obj (iterObj F ((max n m - n) + (d₁ + t)) x) =
          iterObj F (max n m + (d₁ + (t + 1)) - n) x)
        (ha2 : iterObj F (max n m + (d₁ + (t + 1)) - m) z =
          F.obj (iterObj F ((max n m - m) + (d₁ + t)) z)),
        F.map w =
          eqToHom ha1 ≫
            (eqToHom (congrArg (fun k => iterObj F k x) h1') ≫ shiftBy F s w' ≫
              eqToHom (congrArg (fun k => iterObj F k z) h2')) ≫
            eqToHom ha2 := by
      intro s hs1 w w' hw h1' h2' ha1 ha2
      subst hs1
      subst hw
      dsimp [shiftBy]
      rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
      erw [Category.assoc, eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
      rfl
    exact hstep (max n m + (d₁ + (t + 1)) - (max n m + (d₁ + t))) (by omega) _ _ rfl
      (by omega) (by omega)
      (congrArg (fun k => iterObj F k x)
        (show (max n m - n) + (d₁ + t) + 1 = max n m + (d₁ + (t + 1)) - n by omega))
      (congrArg (fun k => iterObj F k z)
        (show max n m + (d₁ + (t + 1)) - m = (max n m - m) + (d₁ + t) + 1 by omega))

private noncomputable def seqCocone (n m : ℕ) (z : C) :
    Cocone (seqDiagram F G adj n m z ⋙ yoneda) where
  pt := (telescopeIn F n).op ⋙ yoneda.obj ⟨m, z⟩
  ι := NatTrans.ofSequence
    (fun d =>
      { app := fun x => TypeCat.ofHom (fun (u : unop x ⟶ seqObj F G n m z d) =>
          (⟦⟨max n m + d, by dsimp; omega, by dsimp; omega,
            eqToHom (by congr 1; dsimp; omega) ≫
              (iterAdj F G adj ((max n m - n) + d)).symm u ≫
              eqToHom (by congr 1; dsimp; omega)⟩⟧ :
            (⟨n, unop x⟩ : Telescope C F) ⟶ ⟨m, z⟩))
        naturality := fun x y g => by
          ext u
          let u0 : unop x ⟶ iterObj G ((max n m - n) + d) (iterObj F ((max n m - m) + d) z) := u
          change (⟦⟨max n m + d, (by omega : n ≤ max n m + d), (by omega : m ≤ max n m + d),
            eqToHom (congrArg (fun k => iterObj F k (unop y))
              (show max n m + d - n = (max n m - n) + d by omega)) ≫
              (iterAdj F G adj ((max n m - n) + d)).symm (g.unop ≫ u0) ≫
              eqToHom (congrArg (fun k => iterObj F k z)
                (show (max n m - m) + d = max n m + d - m by omega))⟩⟧ :
              (⟨n, unop y⟩ : Telescope C F) ⟶ ⟨m, z⟩) =
            ((⟦⟨n, le_rfl, le_rfl,
              eqToHom ((congrArg (fun k => iterObj F k (unop y)) (Nat.sub_self n)).trans
                  (iterObj_zero F (unop y))) ≫
                g.unop ≫ eqToHom ((iterObj_zero F (unop x)).symm.trans
                  (congrArg (fun k => iterObj F k (unop x)) (Nat.sub_self n).symm))⟩⟧ :
                (⟨n, unop y⟩ : Telescope C F) ⟶ ⟨n, unop x⟩) ≫
              (⟦⟨max n m + d, (by omega : n ≤ max n m + d), (by omega : m ≤ max n m + d),
                eqToHom (congrArg (fun k => iterObj F k (unop x))
                  (show max n m + d - n = (max n m - n) + d by omega)) ≫
                  (iterAdj F G adj ((max n m - n) + d)).symm u0 ≫
                  eqToHom (congrArg (fun k => iterObj F k z)
                    (show (max n m - m) + d = max n m + d - m by omega))⟩⟧ :
                  (⟨n, unop x⟩ : Telescope C F) ⟶ ⟨m, z⟩) :
                (⟨n, unop y⟩ : Telescope C F) ⟶ ⟨m, z⟩)
          apply Quotient.sound
          refine ⟨max n m + d, by dsimp only; omega, by dsimp only; omega, ?_⟩
          dsimp only
          erw [shiftHom_refl,
              shiftHom_eq_self F (show max n (max n m + d) = max n m + d by omega),
              shiftHom_eq_self F (show max n m + d = max n (max n m + d) by omega)]
          have hu : (iterAdj F G adj ((max n m - n) + d)).symm (g.unop ≫ u0) =
              iterMap F ((max n m - n) + d) g.unop ≫
                (iterAdj F G adj ((max n m - n) + d)).symm u0 := by
            apply (iterAdj F G adj _).injective
            rw [Equiv.apply_symm_apply, iterAdj_naturality_left, Equiv.apply_symm_apply]
          rw [hu]
          have hshift_unop : ∀ (d₀ a : ℕ) (ha : a = 0) {u' v' : C}
              (h₁ : iterObj F a u' = u') (h₂ : v' = iterObj F a v') (g' : u' ⟶ v'),
              shiftBy F (a := a) (b := a) d₀ (eqToHom h₁ ≫ g' ≫ eqToHom h₂) =
                eqToHom (by subst ha; rw [Nat.zero_add]) ≫
                  iterMap F d₀ g' ≫
                  eqToHom (by subst ha; rw [Nat.zero_add]) := by
            intro d₀ a ha u' v' h₁ h₂ g'
            subst ha
            induction d₀ with
            | zero =>
              dsimp [shiftBy, iterMap]
              erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
            | succ d₀ ih =>
              dsimp [shiftBy, iterMap]
              rw [ih, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
              rfl
          have hmap : shiftHom F le_rfl le_rfl (by omega : n ≤ max n (max n m + d))
              (eqToHom ((congrArg (fun k => iterObj F k (unop y)) (Nat.sub_self n)).trans
                  (iterObj_zero F (unop y))) ≫ g.unop ≫
                eqToHom ((iterObj_zero F (unop x)).symm.trans
                  (congrArg (fun k => iterObj F k (unop x)) (Nat.sub_self n).symm))) =
              eqToHom rfl ≫ iterMap F (max n (max n m + d) - n) g.unop ≫
                eqToHom rfl := by
            dsimp [shiftHom]
            rw [hshift_unop _ _ (Nat.sub_self n)]
            simp [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
          rw [hmap]
          have hcast : ∀ {a b : ℕ} (h : a = b),
              iterMap F a g.unop = eqToHom (congrArg (fun t => iterObj F t (unop y)) h) ≫
                iterMap F b g.unop ≫
                eqToHom (congrArg (fun t => iterObj F t (unop x)) h.symm) := by
            intro a b h; subst h; simp
          rw [hcast (show max n (max n m + d) - n = (max n m - n) + d by omega)]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id] })
    (fun d => by
      ext x u
      dsimp [seqDiagram, Functor.ofSequence_obj, seqObj] at u ⊢
      rw [Functor.ofSequence_map_homOfLE_succ]
      apply Quotient.sound
      refine ⟨max n m + (d + 1), by dsimp; omega, by dsimp; omega, ?_⟩
      rw [shiftHom_refl]
      have hadj : (iterAdj F G adj ((max n m - n) + (d + 1))).symm (u ≫ seqStep F G adj n m z d) =
          F.map ((iterAdj F G adj ((max n m - n) + d)).symm u) := by
        apply (iterAdj F G adj _).injective
        dsimp [seqStep]
        erw [Equiv.apply_symm_apply, iterAdj_succ_map, Equiv.apply_symm_apply]
        rfl
      dsimp
      erw [hadj]
      dsimp [shiftHom]
      have hstep : ∀ (t : ℕ) (ht : t = 1)
          (h3 : max n m + (d + 1) - n = max n m + d - n + t)
          (h4 : max n m + d - m + t = max n m + (d + 1) - m)
          (h5 : max n m + d - n = (max n m - n) + d)
          (h6 : (max n m - m) + d = max n m + d - m)
          (ha1 : iterObj F (max n m + (d + 1) - n) (unop x) =
            F.obj (iterObj F ((max n m - n) + d) (unop x)))
          (ha2 : F.obj (iterObj F ((max n m - m) + d) z) =
            iterObj F (max n m + (d + 1) - m) z),
          eqToHom ha1 ≫
            F.map ((iterAdj F G adj ((max n m - n) + d)).symm u) ≫
            eqToHom ha2 =
          eqToHom (congrArg (fun k => iterObj F k (unop x)) h3) ≫
            shiftBy F t (eqToHom (congrArg (fun k => iterObj F k (unop x)) h5) ≫
              (iterAdj F G adj ((max n m - n) + d)).symm u ≫
              eqToHom (congrArg (fun k => iterObj F k z) h6)) ≫
            eqToHom (congrArg (fun k => iterObj F k z) h4) := by
        intro t ht h3 h4 h5 h6 ha1 ha2
        subst ht
        dsimp [shiftBy]
        rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
        erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      exact hstep (max n m + (d + 1) - (max n m + d)) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (congrArg (fun k => iterObj F k (unop x))
          (show max n m + (d + 1) - n = (max n m - n) + d + 1 by omega))
        (congrArg (fun k => iterObj F k z)
          (show (max n m - m) + d + 1 = max n m + (d + 1) - m by omega)))

private noncomputable def seqCocone_eval_isColimit (n m : ℕ) (z : C) (x : Cᵒᵖ) :
    IsColimit (((evaluation Cᵒᵖ Type).obj x).mapCocone (seqCocone F G adj n m z)) := by
  let c := ((evaluation Cᵒᵖ Type).obj x).mapCocone (seqCocone F G adj n m z)
  refine
    { desc := fun s => TypeCat.ofHom (Quotient.lift
        (fun p : TelescopePreHom F ⟨n, unop x⟩ ⟨m, z⟩ =>
          let K := max (max n m) p.k
          let d := K - max n m
          have hK1 : max n m ≤ K := le_max_left _ _
          have hK2 : p.k ≤ K := le_max_right _ _
          let f' := shiftHom F p.ha p.hb hK2 p.hom
          let f'' := eqToHom (by congr 1; dsimp [K, d]; omega) ≫ f' ≫
            eqToHom (by congr 1; dsimp [K, d]; omega)
          s.ι.app d (iterAdj F G adj ((max n m - n) + d) f''))
        (fun p q hrel => by
          rcases hrel with ⟨K₀, hp, hq, hpq⟩
          dsimp [telescopeIn] at p q ⊢
          let K := max (max n m) K₀
          let d := K - max n m
          let dp := max (max n m) p.k - max n m
          let dq := max (max n m) q.k - max n m
          have hK : max n m ≤ K := le_max_left _ _
          have hK₀ : K₀ ≤ K := le_max_right _ _
          have hKp : max n m ≤ max (max n m) p.k := le_max_left _ _
          have hKq : max n m ≤ max (max n m) q.k := le_max_left _ _
          have hdp : dp ≤ d := by dsimp [d, dp, K]; omega
          have hdq : dq ≤ d := by dsimp [d, dq, K]; omega
          have hs1 := (ConcreteCategory.congr_hom (s.w (homOfLE hdp))
            (iterAdj F G adj ((max n m - n) + dp)
              (eqToHom (by congr 1; dsimp [dp, telescopeIn]; omega) ≫
                shiftHom F p.ha p.hb (le_max_right (max n m) p.k) p.hom ≫
                eqToHom (by congr 1; dsimp [dp, telescopeIn]; omega)))).symm
          have hs2 := (ConcreteCategory.congr_hom (s.w (homOfLE hdq))
            (iterAdj F G adj ((max n m - n) + dq)
              (eqToHom (by congr 1; dsimp [dq, telescopeIn]; omega) ≫
                shiftHom F q.ha q.hb (le_max_right (max n m) q.k) q.hom ≫
                eqToHom (by congr 1; dsimp [dq, telescopeIn]; omega)))).symm
          simp only [Functor.comp_map, evaluation_obj_map, yoneda_map_app] at hs1 hs2
          dsimp only [dp, dq] at hs1 hs2
          change _ = (ConcreteCategory.hom (s.ι.app d))
            ((iterAdj F G adj ((max n m - n) + dp) _) ≫ (seqDiagram F G adj n m z).map (homOfLE hdp)) at hs1
          change _ = (ConcreteCategory.hom (s.ι.app d))
            ((iterAdj F G adj ((max n m - n) + dq) _) ≫ (seqDiagram F G adj n m z).map (homOfLE hdq)) at hs2
          erw [hs1, hs2]
          congr 1
          rw [iterAdj_shiftHom F G adj (unop x) z dp d hdp,
              iterAdj_shiftHom F G adj (unop x) z dq d hdq]
          congr 1
          have hp_tr := shiftHom_trans F p.ha p.hb (le_max_right (max n m) p.k)
            (by dsimp [K]; omega : max (max n m) p.k ≤ K) p.hom
          have hq_tr := shiftHom_trans F q.ha q.hb (le_max_right (max n m) q.k)
            (by dsimp [K]; omega : max (max n m) q.k ≤ K) q.hom
          have hp0 := shiftHom_trans F p.ha p.hb hp (le_max_right (max n m) K₀) p.hom
          have hq0 := shiftHom_trans F q.ha q.hb hq (le_max_right (max n m) K₀) q.hom
          have hKeq : shiftHom F p.ha p.hb (by dsimp [K]; omega : p.k ≤ K) p.hom =
              shiftHom F q.ha q.hb (by dsimp [K]; omega : q.k ≤ K) q.hom := by
            erw [← hp0, hpq, hq0]
          have hp_cast : shiftHom F (by omega : n ≤ max n m + dp) (by omega : m ≤ max n m + dp)
              (by dsimp [dp, d, K]; omega : max n m + dp ≤ max n m + d)
              (eqToHom (congrArg (fun t => iterObj F (t - n) (unop x))
                (show max n m + dp = max (max n m) p.k by dsimp [dp]; omega)) ≫
                shiftHom F p.ha p.hb (le_max_right _ _) p.hom ≫
                eqToHom (congrArg (fun t => iterObj F (t - m) z)
                  (show max (max n m) p.k = max n m + dp by dsimp [dp]; omega))) =
              eqToHom (congrArg (fun t => iterObj F (t - n) (unop x))
                (show max n m + d = K by dsimp [d, K]; omega)) ≫
                shiftHom F p.ha p.hb (by dsimp [K]; omega : p.k ≤ K) p.hom ≫
                eqToHom (congrArg (fun t => iterObj F (t - m) z)
                  (show K = max n m + d by dsimp [d, K]; omega)) := by
            have h1 : max n m + dp = max (max n m) p.k := by dsimp [dp]; omega
            have h2 : max n m + d = K := by dsimp [d, K]; omega
            have hcast1 : ∀ (s1 s2 : ℕ) (hs1 : s1 = max (max n m) p.k) (hs2 : s2 = K)
                (hns1 : n ≤ s1) (hms1 : m ≤ s1) (hs12 : s1 ≤ s2)
                (hp_tr' : shiftHom F (p.ha.trans (le_max_right _ _)) (p.hb.trans (le_max_right _ _))
                  (by dsimp [K]; omega : max (max n m) p.k ≤ K)
                  (shiftHom F p.ha p.hb (le_max_right (max n m) p.k) p.hom) =
                  shiftHom F p.ha p.hb (by dsimp [K]; omega : p.k ≤ K) p.hom),
                shiftHom F hns1 hms1 hs12
                  (eqToHom (congrArg (fun t => iterObj F (t - n) (unop x)) hs1) ≫
                    shiftHom F p.ha p.hb (le_max_right _ _) p.hom ≫
                    eqToHom (congrArg (fun t => iterObj F (t - m) z) hs1.symm)) =
                  eqToHom (congrArg (fun t => iterObj F (t - n) (unop x)) hs2) ≫
                    shiftHom F p.ha p.hb (by dsimp [K]; omega : p.k ≤ K) p.hom ≫
                    eqToHom (congrArg (fun t => iterObj F (t - m) z) hs2.symm) := by
              intro s1 s2 hs1 hs2 hns1 hms1 hs12 hp_tr'
              subst hs1; subst hs2
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              erw [hp_tr']
            exact hcast1 (max n m + dp) (max n m + d) h1 h2 _ _ _ hp_tr
          have hq_cast : shiftHom F (by omega : n ≤ max n m + dq) (by omega : m ≤ max n m + dq)
              (by dsimp [dq, d, K]; omega : max n m + dq ≤ max n m + d)
              (eqToHom (congrArg (fun t => iterObj F (t - n) (unop x))
                (show max n m + dq = max (max n m) q.k by dsimp [dq]; omega)) ≫
                shiftHom F q.ha q.hb (le_max_right _ _) q.hom ≫
                eqToHom (congrArg (fun t => iterObj F (t - m) z)
                  (show max (max n m) q.k = max n m + dq by dsimp [dq]; omega))) =
              eqToHom (congrArg (fun t => iterObj F (t - n) (unop x))
                (show max n m + d = K by dsimp [d, K]; omega)) ≫
                shiftHom F q.ha q.hb (by dsimp [K]; omega : q.k ≤ K) q.hom ≫
                eqToHom (congrArg (fun t => iterObj F (t - m) z)
                  (show K = max n m + d by dsimp [d, K]; omega)) := by
            have h1 : max n m + dq = max (max n m) q.k := by dsimp [dq]; omega
            have h2 : max n m + d = K := by dsimp [d, K]; omega
            have hcast2 : ∀ (s1 s2 : ℕ) (hs1 : s1 = max (max n m) q.k) (hs2 : s2 = K)
                (hns1 : n ≤ s1) (hms1 : m ≤ s1) (hs12 : s1 ≤ s2)
                (hq_tr' : shiftHom F (q.ha.trans (le_max_right _ _)) (q.hb.trans (le_max_right _ _))
                  (by dsimp [K]; omega : max (max n m) q.k ≤ K)
                  (shiftHom F q.ha q.hb (le_max_right (max n m) q.k) q.hom) =
                  shiftHom F q.ha q.hb (by dsimp [K]; omega : q.k ≤ K) q.hom),
                shiftHom F hns1 hms1 hs12
                  (eqToHom (congrArg (fun t => iterObj F (t - n) (unop x)) hs1) ≫
                    shiftHom F q.ha q.hb (le_max_right _ _) q.hom ≫
                    eqToHom (congrArg (fun t => iterObj F (t - m) z) hs1.symm)) =
                  eqToHom (congrArg (fun t => iterObj F (t - n) (unop x)) hs2) ≫
                    shiftHom F q.ha q.hb (by dsimp [K]; omega : q.k ≤ K) q.hom ≫
                    eqToHom (congrArg (fun t => iterObj F (t - m) z) hs2.symm) := by
              intro s1 s2 hs1 hs2 hns1 hms1 hs12 hq_tr'
              subst hs1; subst hs2
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              erw [hq_tr']
            exact hcast2 (max n m + dq) (max n m + d) h1 h2 _ _ _ hq_tr
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
          erw [hp_cast, hq_cast, hKeq]))
      fac := fun s d => by
        ext u
        dsimp [c, seqCocone, seqDiagram, seqObj] at u ⊢
        have hK : ∀ {K' d' : ℕ} (hK' : K' = max n m + d) (hd' : d' = d)
            (hK1 : max n m ≤ K') (hK2 : max n m + d ≤ K'),
            s.ι.app d' (iterAdj F G adj ((max n m - n) + d')
              ((eqToHom (by congr 1; omega) :
                  iterObj F ((max n m - n) + d') (unop x) ⟶ iterObj F (K' - n) (unop x)) ≫
                shiftHom F (by omega) (by omega) hK2
                  ((eqToHom (by congr 1; omega) :
                      iterObj F (max n m + d - n) (unop x) ⟶ iterObj F ((max n m - n) + d) (unop x)) ≫
                    (iterAdj F G adj ((max n m - n) + d)).symm u ≫
                    (eqToHom (by congr 1; omega) :
                      iterObj F ((max n m - m) + d) z ⟶ iterObj F (max n m + d - m) z)) ≫
                (eqToHom (by congr 1; omega) :
                  iterObj F (K' - m) z ⟶ iterObj F ((max n m - m) + d') z))) = s.ι.app d u := by
          intro K' d' hK' hd' hK1 hK2
          subst hK'
          subst hd'
          simp only [shiftHom_refl, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg (s.ι.app d') ((iterAdj F G adj _).apply_symm_apply u)
        change s.ι.app (max (max n m) (max n m + d) - max n m)
            (iterAdj F G adj ((max n m - n) + (max (max n m) (max n m + d) - max n m))
              (eqToHom (by congr 1; omega) ≫
                shiftHom F (by omega) (by omega) (le_max_right (max n m) (max n m + d))
                  (eqToHom (by congr 1; omega) ≫
                    (iterAdj F G adj ((max n m - n) + d)).symm u ≫
                    eqToHom (by congr 1; omega)) ≫
                eqToHom (by congr 1; omega))) = s.ι.app d u
        exact hK (by omega) (by omega) (le_max_left _ _) (le_max_right _ _)
      uniq := fun s m' hm => by
        ext q
        refine Quotient.inductionOn q fun p => ?_
        dsimp [c, telescopeIn] at p ⊢
        let K := max (max n m) p.k
        let d := K - max n m
        have hK1 : max n m ≤ K := le_max_left _ _
        have hK2 : p.k ≤ K := le_max_right _ _
        let f' := shiftHom F p.ha p.hb hK2 p.hom
        let f'' : iterObj F ((max n m - n) + d) (unop x) ⟶ iterObj F ((max n m - m) + d) z :=
          eqToHom (by congr 1; dsimp [K, d, telescopeIn]; omega) ≫ f' ≫
            eqToHom (by congr 1; dsimp [K, d, telescopeIn]; omega)
        let u := iterAdj F G adj ((max n m - n) + d) f''
        have hq : (⟦p⟧ : (⟨n, unop x⟩ : Telescope C F) ⟶ ⟨m, z⟩) = c.ι.app d u := by
          dsimp [c, seqCocone, u, f'', f']
          apply Quotient.sound
          refine ⟨K, hK2, by dsimp [K, d]; omega, ?_⟩
          have h1 : max n m + d = K := by dsimp [K, d]; omega
          rw [shiftHom_eq_self F h1]
          simp [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        rw [hq]
        refine (ConcreteCategory.congr_hom (hm d) u).trans ?_
        erw [← hq]
        rfl }

private noncomputable def seqCoconeIsColimit (n m : ℕ) (z : C) :
    IsColimit (seqCocone F G adj n m z) :=
  evaluationJointlyReflectsColimits _ (seqCocone_eval_isColimit F G adj n m z)

include G adj in
private lemma isInd_seqObj_yoneda (n : ℕ) (t : Telescope C F) :
    IsIndObject ((telescopeIn F n).op ⋙ yoneda.obj t) := by
  rcases t with ⟨m, z⟩
  exact IsIndObject.mk (IndObjectPresentation.ofCocone
    (seqCocone F G adj n m z) (seqCoconeIsColimit F G adj n m z))

include G adj in
private lemma isInd_seqObj (n : ℕ) (X : Ind (Telescope C F)) :
    IsIndObject ((telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X) := by
  let P := X.isIndObject_inclusion_obj.presentation
  let W := (whiskeringLeft Cᵒᵖ (Telescope C F)ᵒᵖ Type).obj (telescopeIn F n).op
  have hc : IsColimit (W.mapCocone P.cocone) := isColimitOfPreserves W P.coconeIsColimit
  let D : P.I ⥤ Cᵒᵖ ⥤ Type := (P.F ⋙ yoneda) ⋙ W
  have hD : ∀ i, IsIndObject (D.obj i) := fun i => isInd_seqObj_yoneda F G adj n (P.F.obj i)
  have hcol : IsIndObject (colimit D) := isIndObject_colimit P.I D hD
  let e := (colimit.isColimit D).coconePointUniqueUpToIso hc
  exact @IsIndObject.map _ _ _ _ e.hom e.isIso_hom hcol

private noncomputable def toLimObj (X : Ind (Telescope C F)) (n : ℕ) : Ind C :=
  (Ind.equivalence C).inverse.obj
    ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
      isInd_seqObj F G adj n X⟩

private noncomputable def toLimInclusionIso (X : Ind (Telescope C F)) (n : ℕ) :
    (Ind.inclusion C).obj (toLimObj F G adj X n) ≅
      (telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X :=
  (ObjectProperty.ι _).mapIso ((Ind.equivalence C).counitIso.app _)

private def telescopeInOpIso (n : ℕ) :
    F.op ⋙ (telescopeIn F (n + 1)).op ≅ (telescopeIn F n).op :=
  NatIso.ofComponents (fun x => ((telescopeInIso F n).app (unop x)).op.symm)
    (fun {x y} f => by
      dsimp [Iso.op]
      rw [← op_comp, ← op_comp]
      exact congrArg Quiver.Hom.op ((telescopeInIso F n).inv.naturality f.unop).symm)

private noncomputable def toLim : Ind (Telescope C F) ⥤ LimInd C G where
  obj X :=
    { obj := toLimObj F G adj X
      iso := fun n =>
        Ind.inclusion.fullyFaithful.preimageIso <|
          (indMapInclusionIso F G adj).app (toLimObj F G adj X (n + 1)) ≪≫
          isoWhiskerLeft F.op (toLimInclusionIso F G adj X (n + 1)) ≪≫
          (Functor.associator F.op (telescopeIn F (n + 1)).op
            ((Ind.inclusion (Telescope C F)).obj X)).symm ≪≫
          isoWhiskerRight (telescopeInOpIso F n) ((Ind.inclusion (Telescope C F)).obj X) ≪≫
          (toLimInclusionIso F G adj X n).symm }
  map {X Y} f :=
    { app := fun n => (Ind.equivalence C).inverse.map
        (ObjectProperty.homMk
          (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
            isInd_seqObj F G adj n X⟩)
          (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
            isInd_seqObj F G adj n Y⟩)
          (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f)))
      naturality := fun n => by
        apply (Ind.inclusion C).map_injective
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.preimageIso_hom,
            Ind.inclusion.fullyFaithful.map_preimage, Ind.inclusion.fullyFaithful.map_preimage]
        rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
            Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
            Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom,
            isoWhiskerRight_hom, isoWhiskerRight_hom,
            isoWhiskerLeft_hom, isoWhiskerLeft_hom]
        have hinc : (Ind.inclusion C).map ((indMap G).map ((Ind.equivalence C).inverse.map
              (ObjectProperty.homMk
                (X := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
                  isInd_seqObj F G adj (n + 1) X⟩)
                (Y := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
                  isInd_seqObj F G adj (n + 1) Y⟩)
                (whiskerLeft (telescopeIn F (n + 1)).op ((Ind.inclusion (Telescope C F)).map f))))) ≫
              (indMapInclusionIso F G adj).hom.app (toLimObj F G adj Y (n + 1)) =
            (indMapInclusionIso F G adj).hom.app (toLimObj F G adj X (n + 1)) ≫
              F.op.whiskerLeft ((Ind.inclusion C).map ((Ind.equivalence C).inverse.map
                (ObjectProperty.homMk
                  (X := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
                    isInd_seqObj F G adj (n + 1) X⟩)
                  (Y := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
                    isInd_seqObj F G adj (n + 1) Y⟩)
                  (whiskerLeft (telescopeIn F (n + 1)).op ((Ind.inclusion (Telescope C F)).map f))))) :=
          (indMapInclusionIso F G adj).hom.naturality _
        erw [← Category.assoc, hinc, Category.assoc]
        have hnat1 := ((Ind.equivalence C).counitIso.hom).naturality
          (ObjectProperty.homMk
            (X := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
              isInd_seqObj F G adj (n + 1) X⟩)
            (Y := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
              isInd_seqObj F G adj (n + 1) Y⟩)
            (whiskerLeft (telescopeIn F (n + 1)).op ((Ind.inclusion (Telescope C F)).map f)))
        have hnat2 := ((Ind.equivalence C).counitIso.hom).naturality
          (ObjectProperty.homMk
            (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
              isInd_seqObj F G adj n X⟩)
            (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
              isInd_seqObj F G adj n Y⟩)
            (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f)))
        have h1 : (Ind.inclusion C).map ((Ind.equivalence C).inverse.map
            (ObjectProperty.homMk
              (X := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
                isInd_seqObj F G adj (n + 1) X⟩)
              (Y := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
                isInd_seqObj F G adj (n + 1) Y⟩)
              (whiskerLeft (telescopeIn F (n + 1)).op ((Ind.inclusion (Telescope C F)).map f)))) ≫
            (toLimInclusionIso F G adj Y (n + 1)).hom =
            (toLimInclusionIso F G adj X (n + 1)).hom ≫
              whiskerLeft (telescopeIn F (n + 1)).op
                ((Ind.inclusion (Telescope C F)).map f) :=
          (ObjectProperty.ι _).congr_map hnat1
        have h2 : (Ind.inclusion C).map ((Ind.equivalence C).inverse.map
            (ObjectProperty.homMk
              (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
                isInd_seqObj F G adj n X⟩)
              (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
                isInd_seqObj F G adj n Y⟩)
              (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f)))) ≫
            (toLimInclusionIso F G adj Y n).hom =
            (toLimInclusionIso F G adj X n).hom ≫
              whiskerLeft (telescopeIn F n).op
                ((Ind.inclusion (Telescope C F)).map f) :=
          (ObjectProperty.ι _).congr_map hnat2
        have h1w : whiskerLeft F.op ((Ind.inclusion C).map ((Ind.equivalence C).inverse.map
            (ObjectProperty.homMk
              (X := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
                isInd_seqObj F G adj (n + 1) X⟩)
              (Y := ⟨(telescopeIn F (n + 1)).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
                isInd_seqObj F G adj (n + 1) Y⟩)
              (whiskerLeft (telescopeIn F (n + 1)).op ((Ind.inclusion (Telescope C F)).map f))))) ≫
            whiskerLeft F.op (toLimInclusionIso F G adj Y (n + 1)).hom =
            whiskerLeft F.op (toLimInclusionIso F G adj X (n + 1)).hom ≫
              whiskerLeft F.op (whiskerLeft (telescopeIn F (n + 1)).op
                ((Ind.inclusion (Telescope C F)).map f)) := by
          erw [← whiskerLeft_comp, ← whiskerLeft_comp, h1]
          rfl
        simp only [Category.assoc]
        change (indMapInclusionIso F G adj).hom.app (toLimObj F G adj X (n + 1)) ≫ _ =
          (indMapInclusionIso F G adj).hom.app (toLimObj F G adj X (n + 1)) ≫ _
        refine congrArg ((indMapInclusionIso F G adj).hom.app (toLimObj F G adj X (n + 1)) ≫ ·) ?_
        erw [← Category.assoc _ (whiskerLeft F.op (toLimInclusionIso F G adj Y (n + 1)).hom),
            h1w, Category.assoc]
        refine congrArg (F.op.whiskerLeft (toLimInclusionIso F G adj X (n + 1)).hom ≫ ·) ?_
        have htel0 : whiskerLeft F.op (whiskerLeft (telescopeIn F (n + 1)).op
              ((Ind.inclusion (Telescope C F)).map f)) ≫
            (Functor.associator F.op (telescopeIn F (n + 1)).op
              ((Ind.inclusion (Telescope C F)).obj Y)).inv ≫
            whiskerRight (telescopeInOpIso F n).hom ((Ind.inclusion (Telescope C F)).obj Y) =
            (Functor.associator F.op (telescopeIn F (n + 1)).op
              ((Ind.inclusion (Telescope C F)).obj X)).inv ≫
            whiskerRight (telescopeInOpIso F n).hom ((Ind.inclusion (Telescope C F)).obj X) ≫
              whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f) := by
          ext x a
          dsimp [Functor.associator, telescopeInOpIso]
          exact ConcreteCategory.congr_hom
            (((Ind.inclusion (Telescope C F)).map f).naturality
              ((telescopeInIso F n).inv.app (unop x)).op).symm a
        have htel : whiskerLeft F.op (whiskerLeft (telescopeIn F (n + 1)).op
              ((Ind.inclusion (Telescope C F)).map f)) ≫
            (Functor.associator F.op (telescopeIn F (n + 1)).op
              ((Ind.inclusion (Telescope C F)).obj Y)).inv ≫
            whiskerRight (telescopeInOpIso F n).hom ((Ind.inclusion (Telescope C F)).obj Y) ≫
            (toLimInclusionIso F G adj Y n).inv =
            (Functor.associator F.op (telescopeIn F (n + 1)).op
              ((Ind.inclusion (Telescope C F)).obj X)).inv ≫
            whiskerRight (telescopeInOpIso F n).hom ((Ind.inclusion (Telescope C F)).obj X) ≫
            whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f) ≫
            (toLimInclusionIso F G adj Y n).inv := by
          rw [← Category.assoc _ _ (toLimInclusionIso F G adj Y n).inv,
              ← Category.assoc _ _ (toLimInclusionIso F G adj Y n).inv,
              ← Category.assoc _ _ (toLimInclusionIso F G adj Y n).inv,
              ← Category.assoc _ _ (toLimInclusionIso F G adj Y n).inv, htel0]
        erw [htel]
        have h2inv : whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f) ≫
            (toLimInclusionIso F G adj Y n).inv =
            (toLimInclusionIso F G adj X n).inv ≫
              (Ind.inclusion C).map ((Ind.equivalence C).inverse.map
                (ObjectProperty.homMk
                  (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
                    isInd_seqObj F G adj n X⟩)
                  (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
                    isInd_seqObj F G adj n Y⟩)
                  (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f)))) := by
          have hstep1 : whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f) ≫
              (toLimInclusionIso F G adj Y n).inv =
              (toLimInclusionIso F G adj X n).inv ≫
                ((toLimInclusionIso F G adj X n).hom ≫
                  whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f)) ≫
                (toLimInclusionIso F G adj Y n).inv := by
            simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          have hstep2 := congrArg ((toLimInclusionIso F G adj X n).inv ≫ ·)
            (congrArg (· ≫ (toLimInclusionIso F G adj Y n).inv) h2.symm)
          have hstep3 : (toLimInclusionIso F G adj X n).inv ≫
              (((Ind.inclusion C).map ((Ind.equivalence C).inverse.map
                (ObjectProperty.homMk
                  (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
                    isInd_seqObj F G adj n X⟩)
                  (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
                    isInd_seqObj F G adj n Y⟩)
                  (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f)))) ≫
                (toLimInclusionIso F G adj Y n).hom) ≫
                (toLimInclusionIso F G adj Y n).inv) =
              (toLimInclusionIso F G adj X n).inv ≫
                (Ind.inclusion C).map ((Ind.equivalence C).inverse.map
                  (ObjectProperty.homMk
                    (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
                      isInd_seqObj F G adj n X⟩)
                    (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
                      isInd_seqObj F G adj n Y⟩)
                    (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f)))) :=
            congrArg ((toLimInclusionIso F G adj X n).inv ≫ ·)
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (Iso.hom_inv_id (toLimInclusionIso F G adj Y n))).trans
                  (Category.comp_id _)))
          exact (hstep1.trans hstep2).trans hstep3
        erw [h2inv]
        rfl }
  map_id X := by
    have hext : ∀ {A B : LimInd C G} {g₁ g₂ : A ⟶ B},
        (∀ n, g₁.app n = g₂.app n) → g₁ = g₂ := by
      intro A B ⟨g₁, _⟩ ⟨g₂, _⟩ h
      congr 1; exact funext h
    apply hext
    intro n
    have hid : (ObjectProperty.homMk
        (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
          isInd_seqObj F G adj n X⟩)
        (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
          isInd_seqObj F G adj n X⟩)
        (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map (𝟙 X)))) = 𝟙 _ := by
      apply ObjectProperty.hom_ext
      ext x a
      dsimp
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact (congrArg (Ind.equivalence C).inverse.map hid).trans
      ((Ind.equivalence C).inverse.map_id _)
  map_comp {X Y Z} f g := by
    have hext : ∀ {A B : LimInd C G} {g₁ g₂ : A ⟶ B},
        (∀ n, g₁.app n = g₂.app n) → g₁ = g₂ := by
      intro A B ⟨g₁, _⟩ ⟨g₂, _⟩ h
      congr 1; exact funext h
    apply hext
    intro n
    have hcomp : (ObjectProperty.homMk
        (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
          isInd_seqObj F G adj n X⟩)
        (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Z,
          isInd_seqObj F G adj n Z⟩)
        (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map (f ≫ g)))) =
        ObjectProperty.homMk
          (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
            isInd_seqObj F G adj n X⟩)
          (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
            isInd_seqObj F G adj n Y⟩)
          (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map f)) ≫
        ObjectProperty.homMk
          (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
            isInd_seqObj F G adj n Y⟩)
          (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj Z,
            isInd_seqObj F G adj n Z⟩)
          (whiskerLeft (telescopeIn F n).op ((Ind.inclusion (Telescope C F)).map g)) := by
      apply ObjectProperty.hom_ext
      ext x a
      dsimp
      rw [CategoryTheory.Functor.map_comp]
      rfl
    exact (congrArg (Ind.equivalence C).inverse.map hcomp).trans
      ((Ind.equivalence C).inverse.map_comp _ _)

end IterAdjAndForward

section BackwardAndEquiv

variable {C : Type} [SmallCategory C] (F G : C ⥤ C) (adj : F ⊣ G)

private noncomputable def limStepIso (Y : LimInd C G) (n : ℕ) :
    ((whiskeringLeft Cᵒᵖ Cᵒᵖ Type).obj F.op).obj ((Ind.inclusion C).obj (Y.obj (n + 1))) ≅
      (Ind.inclusion C).obj (Y.obj n) :=
  ((indMapInclusionIso F G adj).app (Y.obj (n + 1))).symm ≪≫
    (Ind.inclusion C).mapIso (Y.iso n)

private noncomputable def pullBy (Y : LimInd C G) (n : ℕ) :
    ∀ (d : ℕ) (z : C),
      ((Ind.inclusion C).obj (Y.obj (n + d))).obj (op (iterObj F d z)) ≃
        ((Ind.inclusion C).obj (Y.obj n)).obj (op z)
  | 0, _ => Equiv.refl _
  | d + 1, z =>
    ((limStepIso F G adj Y (n + d)).app (op (iterObj F d z))).toEquiv.trans (pullBy Y n d z)

private lemma pullBy_succ (Y : LimInd C G) (n d : ℕ) (z : C) (a) :
    pullBy F G adj Y n (d + 1) z a =
      pullBy F G adj Y n d z (((limStepIso F G adj Y (n + d)).hom.app (op (iterObj F d z))) a) := rfl

private lemma pullBy_natural (Y : LimInd C G) (n d : ℕ) {z₁ z₂ : C} (g : z₁ ⟶ z₂)
    (a : ((Ind.inclusion C).obj (Y.obj (n + d))).obj (op (iterObj F d z₂))) :
    pullBy F G adj Y n d z₁
        (((Ind.inclusion C).obj (Y.obj (n + d))).map (iterMap F d g).op a) =
      ((Ind.inclusion C).obj (Y.obj n)).map g.op (pullBy F G adj Y n d z₂ a) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pullBy_succ, pullBy_succ]
    dsimp [iterMap]
    have hnat := ConcreteCategory.congr_hom
      ((limStepIso F G adj Y (n + d)).hom.naturality (iterMap F d g).op) a
    erw [hnat, ih]
    rfl

private noncomputable def pullIso (Y : LimInd C G) (n k : ℕ) (hn : n ≤ k) (z : C) :
    ((Ind.inclusion C).obj (Y.obj k)).obj (op (iterObj F (k - n) z)) ≃
      ((Ind.inclusion C).obj (Y.obj n)).obj (op z) :=
  (eqToIso (congrArg (fun t => ((Ind.inclusion C).obj (Y.obj t)).obj
    (op (iterObj F (k - n) z))) (Nat.add_sub_of_le hn).symm)).toEquiv.trans
    (pullBy F G adj Y n (k - n) z)

private lemma pullIso_eq_pullBy (Y : LimInd C G) (n d : ℕ) (z : C)
    (a : ((Ind.inclusion C).obj (Y.obj (n + d))).obj (op (iterObj F (n + d - n) z))) :
    pullIso F G adj Y n (n + d) (Nat.le_add_right n d) z a =
      pullBy F G adj Y n d z
        (((Ind.inclusion C).obj (Y.obj (n + d))).map
          (eqToHom (by rw [Nat.add_sub_cancel_left])).op a) := by
  have he : ∀ (m : ℕ) (hm : m = d) (heq : n + m = n + d)
      (b : ((Ind.inclusion C).obj (Y.obj (n + d))).obj (op (iterObj F m z))),
      pullBy F G adj Y n m z ((eqToIso (congrArg (fun t => ((Ind.inclusion C).obj (Y.obj t)).obj
        (op (iterObj F m z))) heq.symm)).toEquiv b) =
        pullBy F G adj Y n d z (((Ind.inclusion C).obj (Y.obj (n + d))).map
          (eqToHom (by subst hm; rfl)).op b) := by
    intro m hm heq b
    subst hm
    rw [show heq = rfl from Subsingleton.elim _ _]
    simp
  exact he (n + d - n) (Nat.add_sub_cancel_left n d) (Nat.add_sub_of_le (Nat.le_add_right n d)) a

private lemma pullIso_natural (Y : LimInd C G) (n k : ℕ) (hn : n ≤ k) {z₁ z₂ : C} (g : z₁ ⟶ z₂)
    (a : ((Ind.inclusion C).obj (Y.obj k)).obj (op (iterObj F (k - n) z₂))) :
    pullIso F G adj Y n k hn z₁
        (((Ind.inclusion C).obj (Y.obj k)).map (iterMap F (k - n) g).op a) =
      ((Ind.inclusion C).obj (Y.obj n)).map g.op (pullIso F G adj Y n k hn z₂ a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pullIso_eq_pullBy, pullIso_eq_pullBy]
  have hn_left : ∀ (d₁ : ℕ) (hd : d₁ = d) (w : ((Ind.inclusion C).obj (Y.obj (n + d))).obj
      (op (iterObj F d₁ z₂))),
      pullBy F G adj Y n d z₁ (((Ind.inclusion C).obj (Y.obj (n + d))).map
        (eqToHom (by subst hd; rfl) : iterObj F d z₁ ⟶ iterObj F d₁ z₁).op
        (((Ind.inclusion C).obj (Y.obj (n + d))).map (iterMap F d₁ g).op w)) =
      ((Ind.inclusion C).obj (Y.obj n)).map g.op
        (pullBy F G adj Y n d z₂ (((Ind.inclusion C).obj (Y.obj (n + d))).map
          (eqToHom (by subst hd; rfl) : iterObj F d z₂ ⟶ iterObj F d₁ z₂).op w)) := by
    intro d₁ hd w
    subst hd
    simp
    exact pullBy_natural F G adj Y n d₁ g w
  exact hn_left (n + d - n) (Nat.add_sub_cancel_left n d) a

private lemma pullIso_refl (Y : LimInd C G) (n : ℕ) (z : C)
    (a : ((Ind.inclusion C).obj (Y.obj n)).obj (op (iterObj F (n - n) z))) :
    pullIso F G adj Y n n le_rfl z a =
      ((Ind.inclusion C).obj (Y.obj n)).map
        (eqToHom ((congrArg (fun t => iterObj F t z) (Nat.sub_self n)).trans
          (iterObj_zero F z)).symm).op a := by
  exact pullIso_eq_pullBy F G adj Y n 0 z a

private lemma pullIso_refl_symm (Y : LimInd C G) (n : ℕ) (z : C)
    (a : ((Ind.inclusion C).obj (Y.obj n)).obj (op z)) :
    (pullIso F G adj Y n n le_rfl z).symm a =
      ((Ind.inclusion C).obj (Y.obj n)).map
        (eqToHom ((congrArg (fun t => iterObj F t z) (Nat.sub_self n)).trans (iterObj_zero F z))).op a := by
  apply (pullIso F G adj Y n n le_rfl z).injective
  rw [Equiv.apply_symm_apply, pullIso_refl, ← ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp, ← op_comp]
  simp

private lemma pullIso_succ (Y : LimInd C G) (n k : ℕ) (hn : n ≤ k) (z : C)
    (a : ((Ind.inclusion C).obj (Y.obj (k + 1))).obj (op (iterObj F (k + 1 - n) z))) :
    pullIso F G adj Y n (k + 1) (Nat.le_succ_of_le hn) z a =
      pullIso F G adj Y n k hn z
        (((limStepIso F G adj Y k).hom.app (op (iterObj F (k - n) z)))
          (((Ind.inclusion C).obj (Y.obj (k + 1))).map
            (eqToHom (by congr 1; rw [Nat.succ_sub hn]; rfl)) a)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  change pullIso F G adj Y n (n + (d + 1)) (Nat.le_add_right n (d + 1)) z a = _
  rw [pullIso_eq_pullBy, pullIso_eq_pullBy, pullBy_succ]
  apply congrArg (pullBy F G adj Y n d z)
  have h2 : n + d - n = d := Nat.add_sub_cancel_left n d
  have hnat := ConcreteCategory.congr_hom
    ((limStepIso F G adj Y (n + d)).hom.naturality
      (eqToHom (by rw [h2]) : iterObj F d z ⟶ iterObj F (n + d - n) z).op)
  dsimp at hnat
  rw [← hnat]
  apply congrArg ((limStepIso F G adj Y (n + d)).hom.app (op (iterObj F d z)))
  have heq : (eqToHom (by rw [Nat.add_sub_cancel_left]) :
      iterObj F (d + 1) z ⟶ iterObj F (n + (d + 1) - n) z).op =
    (eqToHom (by rw [Nat.succ_sub hn]; rfl) :
      F.obj (iterObj F (n + d - n) z) ⟶ iterObj F (n + d + 1 - n) z).op ≫
      (F.map (eqToHom (by rw [h2]) : iterObj F d z ⟶ iterObj F (n + d - n) z)).op := by
    rw [← op_comp]
    congr 1
    simp [eqToHom_map, eqToHom_trans]
    rfl
  erw [heq, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  simp [eqToHom_op]
  rfl

private noncomputable def gluePreMap (Y : LimInd C G) {a b : Telescope C F}
    (p : TelescopePreHom F b a) :
    ((Ind.inclusion C).obj (Y.obj a.level)).obj (op a.obj) →
      ((Ind.inclusion C).obj (Y.obj b.level)).obj (op b.obj) :=
  fun v => pullIso F G adj Y b.level p.k p.ha b.obj
    (((Ind.inclusion C).obj (Y.obj p.k)).map p.hom.op
      ((pullIso F G adj Y a.level p.k p.hb a.obj).symm v))

private lemma map_conj_eqToHom {C : Type} [SmallCategory C] (F : C ⥤ C)
    {P₁ P₂ : Cᵒᵖ ⥤ Type} (e : F.op ⋙ P₂ ≅ P₁)
    {u u' v v' : C} (hu : u' = F.obj u) (hv : v' = F.obj v) (f : u ⟶ v)
    (a : P₁.obj (op v)) :
    e.hom.app (op u) (P₂.map (eqToHom hu.symm).op
      (P₂.map (eqToHom hu ≫ F.map f ≫ eqToHom hv.symm).op
        (P₂.map (eqToHom hv).op (e.inv.app (op v) a)))) = P₁.map f.op a := by
  subst hu; subst hv
  simp
  have hnat := ConcreteCategory.congr_hom (e.inv.naturality f.op) a
  dsimp at hnat
  rw [← hnat]
  erw [← ConcreteCategory.comp_apply, e.inv_hom_id_app]
  simp

private lemma gluePreMap_shift_succ (Y : LimInd C G) {a b : Telescope C F}
    (p : TelescopePreHom F b a) (v : ((Ind.inclusion C).obj (Y.obj a.level)).obj (op a.obj)) :
    gluePreMap F G adj Y ⟨p.k + 1, Nat.le_succ_of_le p.ha, Nat.le_succ_of_le p.hb,
      shiftHom F p.ha p.hb (Nat.le_succ p.k) p.hom⟩ v =
      gluePreMap F G adj Y p v := by
  dsimp [gluePreMap]
  rw [pullIso_succ F G adj Y b.level p.k p.ha b.obj]
  have hsymm : (pullIso F G adj Y a.level (p.k + 1) (Nat.le_succ_of_le p.hb) a.obj).symm v =
      ((Ind.inclusion C).obj (Y.obj (p.k + 1))).map
        (eqToHom (by rw [Nat.succ_sub p.hb]; rfl) :
          iterObj F (p.k + 1 - a.level) a.obj ⟶ F.obj (iterObj F (p.k - a.level) a.obj)).op
        (show ((Ind.inclusion C).obj (Y.obj (p.k + 1))).obj
            (op (F.obj (iterObj F (p.k - a.level) a.obj))) from
          ((limStepIso F G adj Y p.k).inv.app (op (iterObj F (p.k - a.level) a.obj)))
            ((pullIso F G adj Y a.level p.k p.hb a.obj).symm v)) := by
    apply (pullIso F G adj Y a.level (p.k + 1) (Nat.le_succ_of_le p.hb) a.obj).injective
    rw [Equiv.apply_symm_apply, pullIso_succ F G adj Y a.level p.k p.hb a.obj]
    have hc : ∀ w, ((Ind.inclusion C).obj (Y.obj (p.k + 1))).map
        (eqToHom (by congr 1; rw [Nat.succ_sub p.hb]; rfl))
        (((Ind.inclusion C).obj (Y.obj (p.k + 1))).map
          (eqToHom (by rw [Nat.succ_sub p.hb]; rfl) :
            iterObj F (p.k + 1 - a.level) a.obj ⟶
              F.obj (iterObj F (p.k - a.level) a.obj)).op w) = w := by
      intro w
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
      simp
    rw [hc]
    have hinv : ((limStepIso F G adj Y p.k).hom.app (op (iterObj F (p.k - a.level) a.obj)))
        (((limStepIso F G adj Y p.k).inv.app (op (iterObj F (p.k - a.level) a.obj)))
          ((pullIso F G adj Y a.level p.k p.hb a.obj).symm v)) =
        (pullIso F G adj Y a.level p.k p.hb a.obj).symm v :=
      ConcreteCategory.congr_hom ((limStepIso F G adj Y p.k).inv_hom_id_app _) _
    rw [hinv, Equiv.apply_symm_apply]
  rw [hsymm]
  have hsh : shiftHom F p.ha p.hb (Nat.le_succ p.k) p.hom =
      eqToHom (by rw [Nat.succ_sub p.ha]; rfl) ≫ F.map p.hom ≫
        eqToHom (by rw [Nat.succ_sub p.hb]; rfl) := by
    dsimp [shiftHom]
    have hstep : ∀ (d : ℕ) (hd : d = 1)
        (h1 : p.k + 1 - b.level = p.k - b.level + d)
        (h2 : p.k - a.level + d = p.k + 1 - a.level),
        eqToHom (congrArg (fun t => iterObj F t b.obj) h1) ≫
          shiftBy F d p.hom ≫
          eqToHom (congrArg (fun t => iterObj F t a.obj) h2) =
          eqToHom (by rw [Nat.succ_sub p.ha]; rfl) ≫ F.map p.hom ≫
            eqToHom (by rw [Nat.succ_sub p.hb]; rfl) := by
      intro d hd h1 h2
      subst hd
      dsimp [shiftBy]
      rfl
    have ha := p.ha
    have hb := p.hb
    exact hstep (p.k + 1 - p.k) (by omega) (by omega) (by omega)
  rw [hsh]
  have heq_out : (eqToHom (by congr 1; rw [Nat.succ_sub p.ha]; rfl) :
      op (iterObj F (p.k + 1 - b.level) b.obj) ⟶ op (F.obj (iterObj F (p.k - b.level) b.obj))) =
      (eqToHom (by rw [Nat.succ_sub p.ha]; rfl) :
        F.obj (iterObj F (p.k - b.level) b.obj) ⟶ iterObj F (p.k + 1 - b.level) b.obj).op := by
    simp [eqToHom_op]
  rw [heq_out]
  congr 1
  exact map_conj_eqToHom F (limStepIso F G adj Y p.k)
    (u' := iterObj F (p.k + 1 - b.level) b.obj)
    (v' := iterObj F (p.k + 1 - a.level) a.obj)
    (by rw [Nat.succ_sub p.ha]; rfl) (by rw [Nat.succ_sub p.hb]; rfl) p.hom
    ((pullIso F G adj Y a.level p.k p.hb a.obj).symm v)

private lemma gluePreMap_shift (Y : LimInd C G) {a b : Telescope C F}
    (p : TelescopePreHom F b a) (k : ℕ) (hk : p.k ≤ k)
    (v : ((Ind.inclusion C).obj (Y.obj a.level)).obj (op a.obj)) :
    gluePreMap F G adj Y ⟨k, p.ha.trans hk, p.hb.trans hk, shiftHom F p.ha p.hb hk p.hom⟩ v =
      gluePreMap F G adj Y p v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    simp [shiftHom_refl]
  | succ d ih =>
    have h1 : p.k ≤ p.k + d := Nat.le_add_right p.k d
    have htr := shiftHom_trans F p.ha p.hb h1 (Nat.le_succ (p.k + d)) p.hom
    rw [← htr]
    exact (gluePreMap_shift_succ F G adj Y
      ⟨p.k + d, p.ha.trans h1, p.hb.trans h1, shiftHom F p.ha p.hb h1 p.hom⟩ v).trans (ih h1)

private noncomputable def gluePresheaf (Y : LimInd C G) : (Telescope C F)ᵒᵖ ⥤ Type where
  obj a := ((Ind.inclusion C).obj (Y.obj a.unop.level)).obj (op a.unop.obj)
  map {a b} f := TypeCat.ofHom (Quotient.liftOn f.unop (gluePreMap F G adj Y)
    (fun p q ⟨k, hp, hq, hpq⟩ => by
      funext v
      rw [← gluePreMap_shift F G adj Y p k hp v, ← gluePreMap_shift F G adj Y q k hq v]
      exact congrArg (fun h => gluePreMap F G adj Y ⟨k, p.ha.trans hp, p.hb.trans hp, h⟩ v) hpq))
  map_id a := by
    ext v
    dsimp [CategoryStruct.id]
    change gluePreMap F G adj Y ⟨a.unop.level, le_rfl, le_rfl, 𝟙 _⟩ v = v
    dsimp [gluePreMap]
    rw [pullIso_refl, pullIso_refl_symm, ← ConcreteCategory.comp_apply,
        ← CategoryTheory.Functor.map_comp]
    simp
  map_comp {a b c} f g := by
    rcases f with ⟨f⟩; rcases g with ⟨g⟩
    refine Quotient.inductionOn f (fun p => Quotient.inductionOn g (fun q => ?_))
    ext v
    change gluePreMap F G adj Y ⟨max q.k p.k, _, _, _⟩ v =
      gluePreMap F G adj Y q (gluePreMap F G adj Y p v)
    rw [← gluePreMap_shift F G adj Y p (max q.k p.k) (le_max_right _ _) v,
        ← gluePreMap_shift F G adj Y q (max q.k p.k) (le_max_left _ _) _]
    dsimp [gluePreMap]
    simp [CategoryTheory.Functor.map_comp]

private lemma gluePresheaf_map_mk (Y : LimInd C G) {a b : Telescope C F}
    (p : TelescopePreHom F b a) (v : (gluePresheaf F G adj Y).obj (op a)) :
    ((gluePresheaf F G adj Y).map (op ⟦p⟧)) v = gluePreMap F G adj Y p v := rfl

include F G adj in
private lemma isFiltered_gluePresheaf (Y : LimInd C G) :
    IsFiltered (CostructuredArrow yoneda (gluePresheaf F G adj Y)) := by
  refine
    { nonempty := by
        have : IsFiltered (CostructuredArrow yoneda ((Ind.inclusion C).obj (Y.obj 0))) :=
          ((isIndObject_iff _).1 (Y.obj 0).isIndObject_inclusion_obj).1
        obtain ⟨X₀⟩ := ‹IsFiltered (CostructuredArrow yoneda ((Ind.inclusion C).obj (Y.obj 0)))›.nonempty
        let x₀ : (gluePresheaf F G adj Y).obj (op ⟨0, X₀.left⟩) :=
          (yonedaEquiv X₀.hom : ((Ind.inclusion C).obj (Y.obj 0)).obj (op X₀.left))
        exact ⟨CostructuredArrow.mk (yonedaEquiv.symm x₀)⟩
      cocone_objs := fun A B => by
        let n := A.left.level
        let x := A.left.obj
        let m := B.left.level
        let y := B.left.obj
        let k := max n m
        have hn : n ≤ k := le_max_left _ _
        have hm : m ≤ k := le_max_right _ _
        let a0 : (gluePresheaf F G adj Y).obj (op A.left) := yonedaEquiv A.hom
        let b0 : (gluePresheaf F G adj Y).obj (op B.left) := yonedaEquiv B.hom
        let a : ((Ind.inclusion C).obj (Y.obj n)).obj (op x) := a0
        let b : ((Ind.inclusion C).obj (Y.obj m)).obj (op y) := b0
        let a' := (pullIso F G adj Y n k hn x).symm a
        let b' := (pullIso F G adj Y m k hm y).symm b
        let A' : CostructuredArrow yoneda ((Ind.inclusion C).obj (Y.obj k)) :=
          CostructuredArrow.mk (yonedaEquiv.symm a')
        let B' : CostructuredArrow yoneda ((Ind.inclusion C).obj (Y.obj k)) :=
          CostructuredArrow.mk (yonedaEquiv.symm b')
        have instFk : IsFiltered (CostructuredArrow yoneda ((Ind.inclusion C).obj (Y.obj k))) :=
          ((isIndObject_iff _).1 (Y.obj k).isIndObject_inclusion_obj).1
        let Z' := @IsFiltered.max _ _ instFk.toIsFilteredOrEmpty A' B'
        let u' : A' ⟶ Z' := @IsFiltered.leftToMax _ _ instFk.toIsFilteredOrEmpty A' B'
        let v' : B' ⟶ Z' := @IsFiltered.rightToMax _ _ instFk.toIsFilteredOrEmpty A' B'
        let c : ((Ind.inclusion C).obj (Y.obj k)).obj (op Z'.left) := yonedaEquiv Z'.hom
        let c0 : (gluePresheaf F G adj Y).obj (op ⟨k, Z'.left⟩) := c
        let Z : CostructuredArrow yoneda (gluePresheaf F G adj Y) :=
          CostructuredArrow.mk (yonedaEquiv.symm c0)
        let u_tel : A.left ⟶ Z.left :=
          ⟦⟨k, hn, le_rfl, u'.left ≫
            eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
              (iterObj_zero F Z'.left)).symm⟩⟧
        let v_tel : B.left ⟶ Z.left :=
          ⟦⟨k, hm, le_rfl, v'.left ≫
            eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
              (iterObj_zero F Z'.left)).symm⟩⟧
        have hu : yoneda.map u_tel ≫ Z.hom = A.hom := by
          apply yonedaEquiv.injective
          rw [← yonedaEquiv_naturality]
          dsimp only [u_tel, Z, CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self]
          rw [Equiv.apply_symm_apply]
          erw [gluePresheaf_map_mk]
          dsimp only [gluePreMap, Z, CostructuredArrow.mk_left]
          have hw := congrArg yonedaEquiv (CostructuredArrow.w u')
          dsimp [A'] at hw
          rw [← yonedaEquiv_naturality] at hw
          simp only [Equiv.apply_symm_apply] at hw
          rw [pullIso_refl_symm]
          have hc' : ((Ind.inclusion C).obj (Y.obj k)).map
              (u'.left ≫ eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
                (iterObj_zero F Z'.left)).symm).op
              (((Ind.inclusion C).obj (Y.obj k)).map
                (eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
                  (iterObj_zero F Z'.left))).op c) =
              ((Ind.inclusion C).obj (Y.obj k)).map u'.left.op c := by
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
                ← op_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [hc', hw, Equiv.apply_symm_apply]
        have hv : yoneda.map v_tel ≫ Z.hom = B.hom := by
          apply yonedaEquiv.injective
          rw [← yonedaEquiv_naturality]
          dsimp only [v_tel, Z, CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self]
          rw [Equiv.apply_symm_apply]
          erw [gluePresheaf_map_mk]
          dsimp only [gluePreMap, Z, CostructuredArrow.mk_left]
          have hw := congrArg yonedaEquiv (CostructuredArrow.w v')
          dsimp [B'] at hw
          rw [← yonedaEquiv_naturality] at hw
          simp only [Equiv.apply_symm_apply] at hw
          rw [pullIso_refl_symm]
          have hc' : ((Ind.inclusion C).obj (Y.obj k)).map
              (v'.left ≫ eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
                (iterObj_zero F Z'.left)).symm).op
              (((Ind.inclusion C).obj (Y.obj k)).map
                (eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
                  (iterObj_zero F Z'.left))).op c) =
              ((Ind.inclusion C).obj (Y.obj k)).map v'.left.op c := by
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
                ← op_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [hc', hw, Equiv.apply_symm_apply]
        exact ⟨Z, CostructuredArrow.homMk u_tel hu, CostructuredArrow.homMk v_tel hv, trivial⟩
      cocone_maps := fun {A B} u v => by
        obtain ⟨pu, hpu⟩ := Quotient.exists_rep u.left
        obtain ⟨pv, hpv⟩ := Quotient.exists_rep v.left
        let k := max pu.k pv.k
        have hku : pu.k ≤ k := le_max_left _ _
        have hkv : pv.k ≤ k := le_max_right _ _
        let u' := shiftHom F pu.ha pu.hb hku pu.hom
        let v' := shiftHom F pv.ha pv.hb hkv pv.hom
        have ha : A.left.level ≤ k := pu.ha.trans hku
        have hb : B.left.level ≤ k := pu.hb.trans hku
        let a0 : (gluePresheaf F G adj Y).obj (op A.left) := yonedaEquiv A.hom
        let b0 : (gluePresheaf F G adj Y).obj (op B.left) := yonedaEquiv B.hom
        let a : ((Ind.inclusion C).obj (Y.obj A.left.level)).obj (op A.left.obj) := a0
        let b : ((Ind.inclusion C).obj (Y.obj B.left.level)).obj (op B.left.obj) := b0
        let a' := (pullIso F G adj Y A.left.level k ha A.left.obj).symm a
        let b' := (pullIso F G adj Y B.left.level k hb B.left.obj).symm b
        let A' : CostructuredArrow yoneda ((Ind.inclusion C).obj (Y.obj k)) :=
          CostructuredArrow.mk (yonedaEquiv.symm a')
        let B' : CostructuredArrow yoneda ((Ind.inclusion C).obj (Y.obj k)) :=
          CostructuredArrow.mk (yonedaEquiv.symm b')
        have huw : yoneda.map u' ≫ B'.hom = A'.hom := by
          apply yonedaEquiv.injective
          rw [← yonedaEquiv_naturality]
          simp only [B', A', CostructuredArrow.mk_hom_eq_self, Equiv.apply_symm_apply]
          have hwu := congrArg (fun (φ : yoneda.obj A.left ⟶ gluePresheaf F G adj Y) => yonedaEquiv φ)
            (CostructuredArrow.w u)
          rw [← yonedaEquiv_naturality, ← hpu] at hwu
          change gluePreMap F G adj Y pu b = a at hwu
          rw [← gluePreMap_shift F G adj Y pu k hku] at hwu
          dsimp only [gluePreMap] at hwu
          apply (pullIso F G adj Y A.left.level k ha A.left.obj).injective
          rw [Equiv.apply_symm_apply]
          exact hwu
        have hvw : yoneda.map v' ≫ B'.hom = A'.hom := by
          apply yonedaEquiv.injective
          rw [← yonedaEquiv_naturality]
          simp only [B', A', CostructuredArrow.mk_hom_eq_self, Equiv.apply_symm_apply]
          have hwv := congrArg (fun (φ : yoneda.obj A.left ⟶ gluePresheaf F G adj Y) => yonedaEquiv φ)
            (CostructuredArrow.w v)
          rw [← yonedaEquiv_naturality, ← hpv] at hwv
          change gluePreMap F G adj Y pv b = a at hwv
          rw [← gluePreMap_shift F G adj Y pv k hkv] at hwv
          dsimp only [gluePreMap] at hwv
          apply (pullIso F G adj Y A.left.level k ha A.left.obj).injective
          rw [Equiv.apply_symm_apply]
          exact hwv
        have instFk : IsFiltered (CostructuredArrow yoneda ((Ind.inclusion C).obj (Y.obj k))) :=
          ((isIndObject_iff _).1 (Y.obj k).isIndObject_inclusion_obj).1
        let U' : A' ⟶ B' := CostructuredArrow.homMk u' huw
        let V' : A' ⟶ B' := CostructuredArrow.homMk v' hvw
        let Z' := @IsFiltered.coeq _ _ instFk.toIsFilteredOrEmpty A' B' U' V'
        let w' : B' ⟶ Z' := @IsFiltered.coeqHom _ _ instFk.toIsFilteredOrEmpty A' B' U' V'
        have heq : u' ≫ w'.left = v' ≫ w'.left :=
          congrArg CommaMorphism.left (@IsFiltered.coeq_condition _ _ instFk.toIsFilteredOrEmpty A' B' U' V')
        let z0 : (gluePresheaf F G adj Y).obj (op ⟨k, Z'.left⟩) :=
          (yonedaEquiv Z'.hom : ((Ind.inclusion C).obj (Y.obj k)).obj (op Z'.left))
        let Z : CostructuredArrow yoneda (gluePresheaf F G adj Y) :=
          CostructuredArrow.mk (yonedaEquiv.symm z0)
        let w_tel : B.left ⟶ Z.left :=
          ⟦⟨k, hb, le_rfl, w'.left ≫
            eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
              (iterObj_zero F Z'.left)).symm⟩⟧
        have hw : yoneda.map w_tel ≫ Z.hom = B.hom := by
          apply yonedaEquiv.injective
          rw [← yonedaEquiv_naturality]
          dsimp only [w_tel, Z, CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self]
          rw [Equiv.apply_symm_apply]
          erw [gluePresheaf_map_mk]
          dsimp only [gluePreMap, Z, CostructuredArrow.mk_left]
          have hww := congrArg yonedaEquiv (CostructuredArrow.w w')
          dsimp [B'] at hww
          rw [← yonedaEquiv_naturality] at hww
          simp only [Equiv.apply_symm_apply] at hww
          rw [pullIso_refl_symm]
          have hc' : ((Ind.inclusion C).obj (Y.obj k)).map
              (w'.left ≫ eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
                (iterObj_zero F Z'.left)).symm).op
              (((Ind.inclusion C).obj (Y.obj k)).map
                (eqToHom ((congrArg (fun t => iterObj F t Z'.left) (Nat.sub_self k)).trans
                  (iterObj_zero F Z'.left))).op z0) =
              ((Ind.inclusion C).obj (Y.obj k)).map w'.left.op z0 := by
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
                ← op_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [hc', hww, Equiv.apply_symm_apply]
        refine ⟨Z, CostructuredArrow.homMk w_tel hw, ?_⟩
        ext1
        simp only [CostructuredArrow.comp_left, CostructuredArrow.homMk_left]
        dsimp only [Z, CostructuredArrow.mk_left]
        rw [← hpu, ← hpv]
        apply Quotient.sound
        refine ⟨k, max_le hku le_rfl, max_le hkv le_rfl, ?_⟩
        dsimp only [w_tel]
        erw [shiftHom_comp F (pu.ha.trans (le_max_left _ _)) (pu.hb.trans (le_max_left _ _))
              (le_max_right _ _) (max_le hku le_rfl),
            shiftHom_comp F (pv.ha.trans (le_max_left _ _)) (pv.hb.trans (le_max_left _ _))
              (le_max_right _ _) (max_le hkv le_rfl),
            shiftHom_trans, shiftHom_trans, shiftHom_trans, shiftHom_trans,
            shiftHom_refl]
        simp only [← Category.assoc]
        congr 1 }

private lemma finallySmall_costructuredArrow {D : Type} [SmallCategory D] (Q : Dᵒᵖ ⥤ Type) :
    FinallySmall.{0} (CostructuredArrow yoneda Q) := by
  have : EssentiallySmall.{0} (CostructuredArrow yoneda Q) := by
    let S : Type := Σ d : D, Q.obj (op d)
    let instS : SmallCategory S :=
      { Hom := fun p q => { f : p.1 ⟶ q.1 // Q.map f.op q.2 = p.2 }
        id := fun p => ⟨𝟙 p.1, by simp⟩
        comp := fun f g => ⟨f.1 ≫ g.1, by simp [f.2, g.2]⟩
        id_comp := fun f => by ext; simp
        comp_id := fun f => by ext; simp
        assoc := fun f g h => by ext; simp }
    let F_eq : CostructuredArrow yoneda Q ⥤ S :=
      { obj := fun X => ⟨X.left, yonedaEquiv X.hom⟩
        map := fun {X Y} f => ⟨f.left, by
          have hw := congrArg yonedaEquiv (CostructuredArrow.w f)
          rw [← yonedaEquiv_naturality] at hw
          exact hw⟩ }
    let G_eq : S ⥤ CostructuredArrow yoneda Q :=
      { obj := fun p => CostructuredArrow.mk (yonedaEquiv.symm p.2)
        map := fun {p q} f => CostructuredArrow.homMk f.1 (by
          apply yonedaEquiv.injective
          rw [← yonedaEquiv_naturality]
          simp [f.2]) }
    refine ⟨S, instS, ⟨CategoryTheory.Equivalence.mk F_eq G_eq ?_ ?_⟩⟩
    · refine NatIso.ofComponents (fun X => CostructuredArrow.isoMk (Iso.refl _) (by
        apply yonedaEquiv.injective; simp [F_eq, G_eq]))
        (fun f => by ext; simp [F_eq, G_eq])
    · refine NatIso.ofComponents (fun p =>
        { hom := ⟨𝟙 p.1, by simp [F_eq, G_eq]⟩
          inv := ⟨𝟙 p.1, by simp [F_eq, G_eq]⟩
          hom_inv_id := by apply Subtype.ext; change 𝟙 p.1 ≫ 𝟙 p.1 = 𝟙 p.1; simp
          inv_hom_id := by apply Subtype.ext; change 𝟙 p.1 ≫ 𝟙 p.1 = 𝟙 p.1; simp })
        (fun f => by apply Subtype.ext; change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1; simp)
  exact finallySmall_of_essentiallySmall (CostructuredArrow yoneda Q)

include F G adj in
private lemma isInd_gluePresheaf (Y : LimInd C G) :
    IsIndObject (gluePresheaf F G adj Y) := by
  rw [isIndObject_iff]
  exact ⟨isFiltered_gluePresheaf F G adj Y, finallySmall_costructuredArrow (gluePresheaf F G adj Y)⟩

private noncomputable def glueNatTrans {Y₁ Y₂ : LimInd C G} (f : Y₁ ⟶ Y₂) :
    gluePresheaf F G adj Y₁ ⟶ gluePresheaf F G adj Y₂ where
  app a := ((Ind.inclusion C).map (f.app a.unop.level)).app (op a.unop.obj)
  naturality a b g := by
    rcases g with ⟨g⟩
    refine Quotient.inductionOn g fun p => ?_
    ext v
    change ((Ind.inclusion C).map (f.app b.unop.level)).app (op b.unop.obj)
        (gluePreMap F G adj Y₁ p v) =
      gluePreMap F G adj Y₂ p (((Ind.inclusion C).map (f.app a.unop.level)).app (op a.unop.obj) v)
    have hnat_step : ∀ (n : ℕ) (z : C) (w : ((Ind.inclusion C).obj (Y₁.obj (n + 1))).obj (op (F.obj z))),
        ((Ind.inclusion C).map (f.app n)).app (op z) ((limStepIso F G adj Y₁ n).hom.app (op z) w) =
          (limStepIso F G adj Y₂ n).hom.app (op z)
            (((Ind.inclusion C).map (f.app (n + 1))).app (op (F.obj z)) w) := by
      intro n z w
      have hfn := (Ind.inclusion C).congr_map (f.naturality n)
      rw [Functor.map_comp, Functor.map_comp] at hfn
      have hinc := (indMapInclusionIso F G adj).inv.naturality (f.app (n + 1))
      dsimp only [Functor.comp_map] at hinc
      have hcomp : (limStepIso F G adj Y₁ n).hom ≫ (Ind.inclusion C).map (f.app n) =
          whiskerLeft F.op ((Ind.inclusion C).map (f.app (n + 1))) ≫
            (limStepIso F G adj Y₂ n).hom := by
        simp only [limStepIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
        rw [Category.assoc, ← hfn, ← Category.assoc]
        erw [← hinc]
        rw [Category.assoc]
        rfl
      have hcomp_app := congr_app hcomp (op z)
      simp only [NatTrans.comp_app, whiskerLeft_app] at hcomp_app
      have hcomp_w := ConcreteCategory.congr_hom hcomp_app w
      simp only [ConcreteCategory.comp_apply] at hcomp_w
      exact hcomp_w
    have hnat_pull : ∀ (n k : ℕ) (hn : n ≤ k) (z : C)
        (w : ((Ind.inclusion C).obj (Y₁.obj k)).obj (op (iterObj F (k - n) z))),
        ((Ind.inclusion C).map (f.app n)).app (op z) (pullIso F G adj Y₁ n k hn z w) =
          pullIso F G adj Y₂ n k hn z
            (((Ind.inclusion C).map (f.app k)).app (op (iterObj F (k - n) z)) w) := by
      intro n k hn z w
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pullIso_eq_pullBy, pullIso_eq_pullBy]
      have hpull : ∀ (m : ℕ) (w' : ((Ind.inclusion C).obj (Y₁.obj (n + m))).obj (op (iterObj F m z))),
          ((Ind.inclusion C).map (f.app n)).app (op z) (pullBy F G adj Y₁ n m z w') =
            pullBy F G adj Y₂ n m z
              (((Ind.inclusion C).map (f.app (n + m))).app (op (iterObj F m z)) w') := by
        intro m
        induction m with
        | zero => intro w'; rfl
        | succ m ih =>
          intro w'
          have hs := hnat_step (n + m) (iterObj F m z) w'
          rw [pullBy_succ, pullBy_succ, ih, hs]
          rfl
      have hd : ∀ (m : ℕ) (hm : m = d) (w' : ((Ind.inclusion C).obj (Y₁.obj (n + d))).obj (op (iterObj F m z))),
          ((Ind.inclusion C).map (f.app n)).app (op z)
            (pullBy F G adj Y₁ n d z (((Ind.inclusion C).obj (Y₁.obj (n + d))).map
              (eqToHom (by subst hm; rfl)).op w')) =
            pullBy F G adj Y₂ n d z (((Ind.inclusion C).obj (Y₂.obj (n + d))).map
              (eqToHom (by subst hm; rfl)).op
              (((Ind.inclusion C).map (f.app (n + d))).app (op (iterObj F m z)) w')) := by
        intro m hm w'; subst hm
        simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        exact hpull m w'
      exact hd (n + d - n) (Nat.add_sub_cancel_left n d) w
    dsimp only [gluePreMap]
    rw [hnat_pull b.unop.level p.k p.ha b.unop.obj]
    congr 1
    let v0 : ((Ind.inclusion C).obj (Y₁.obj a.unop.level)).obj (op a.unop.obj) := v
    change ((Ind.inclusion C).map (f.app p.k)).app (op (iterObj F (p.k - b.unop.level) b.unop.obj))
        (((Ind.inclusion C).obj (Y₁.obj p.k)).map p.hom.op
          ((pullIso F G adj Y₁ a.unop.level p.k p.hb a.unop.obj).symm v0)) =
      ((Ind.inclusion C).obj (Y₂.obj p.k)).map p.hom.op
        ((pullIso F G adj Y₂ a.unop.level p.k p.hb a.unop.obj).symm
          (((Ind.inclusion C).map (f.app a.unop.level)).app (op a.unop.obj) v0))
    have hnat_p := ConcreteCategory.congr_hom (((Ind.inclusion C).map (f.app p.k)).naturality p.hom.op)
      ((pullIso F G adj Y₁ a.unop.level p.k p.hb a.unop.obj).symm v0)
    simp only [ConcreteCategory.comp_apply] at hnat_p
    rw [hnat_p]
    congr 1
    apply (pullIso F G adj Y₂ a.unop.level p.k p.hb a.unop.obj).injective
    rw [Equiv.apply_symm_apply, ← hnat_pull a.unop.level p.k p.hb a.unop.obj,
        Equiv.apply_symm_apply]

private noncomputable def fromLim : LimInd C G ⥤ Ind (Telescope C F) where
  obj Y := (Ind.equivalence (Telescope C F)).inverse.obj
    ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩
  map {Y₁ Y₂} f := (Ind.equivalence (Telescope C F)).inverse.map
    (ObjectProperty.homMk
      (X := ⟨gluePresheaf F G adj Y₁, isInd_gluePresheaf F G adj Y₁⟩)
      (Y := ⟨gluePresheaf F G adj Y₂, isInd_gluePresheaf F G adj Y₂⟩)
      (glueNatTrans F G adj f))
  map_id Y := by
    have h : ObjectProperty.homMk
        (X := ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩)
        (Y := ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩)
        (glueNatTrans F G adj (𝟙 Y)) =
        (𝟙 (⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩ :
          ObjectProperty.FullSubcategory IsIndObject)) := by
      apply ObjectProperty.hom_ext
      ext a v
      dsimp [glueNatTrans]
      rw [show (𝟙 Y : Y ⟶ Y).app (unop a).level = 𝟙 (Y.obj (unop a).level) from rfl,
          CategoryTheory.Functor.map_id]
      rfl
    rw [h, CategoryTheory.Functor.map_id]
  map_comp {Y₁ Y₂ Y₃} f g := by
    have h : ObjectProperty.homMk
        (X := ⟨gluePresheaf F G adj Y₁, isInd_gluePresheaf F G adj Y₁⟩)
        (Y := ⟨gluePresheaf F G adj Y₃, isInd_gluePresheaf F G adj Y₃⟩)
        (glueNatTrans F G adj (f ≫ g)) =
        ObjectProperty.homMk
          (X := ⟨gluePresheaf F G adj Y₁, isInd_gluePresheaf F G adj Y₁⟩)
          (Y := ⟨gluePresheaf F G adj Y₂, isInd_gluePresheaf F G adj Y₂⟩)
          (glueNatTrans F G adj f) ≫
          ObjectProperty.homMk
            (X := ⟨gluePresheaf F G adj Y₂, isInd_gluePresheaf F G adj Y₂⟩)
            (Y := ⟨gluePresheaf F G adj Y₃, isInd_gluePresheaf F G adj Y₃⟩)
            (glueNatTrans F G adj g) := by
      apply ObjectProperty.hom_ext
      ext a
      dsimp [glueNatTrans]
      rw [show (f ≫ g).app (unop a).level = f.app (unop a).level ≫ g.app (unop a).level from rfl,
          CategoryTheory.Functor.map_comp, NatTrans.comp_app]
      rfl
    rw [h, CategoryTheory.Functor.map_comp]

private lemma pullBy_toLim (X : Ind (Telescope C F)) (n d : ℕ) (z : C)
    (a : ((Ind.inclusion C).obj ((toLim F G adj).obj X |>.obj (n + d))).obj (op (iterObj F d z))) :
    pullBy F G adj ((toLim F G adj).obj X) n d z a =
      ((toLimInclusionIso F G adj X n).inv.app (op z))
        (((Ind.inclusion (Telescope C F)).obj X).map (levelIsoBy F n d z).inv.op
          (((toLimInclusionIso F G adj X (n + d)).hom.app (op (iterObj F d z))) a)) := by
  induction d with
  | zero =>
    dsimp [pullBy, levelIsoBy, toLim, toLimObj]
    change a = ((toLimInclusionIso F G adj X n).inv.app (op z))
      (((Ind.inclusion (Telescope C F)).obj X).map (𝟙 _)
        (((toLimInclusionIso F G adj X n).hom.app (op z)) a))
    simp
    exact (ConcreteCategory.congr_hom ((toLimInclusionIso F G adj X n).hom_inv_id_app (op z)) a).symm
  | succ d ih =>
    rw [pullBy_succ]
    dsimp [levelIsoBy]
    rw [ih]
    refine congrArg (((toLimInclusionIso F G adj X n).inv.app (op z)) ·) ?_
    have hstep_nat : (limStepIso F G adj ((toLim F G adj).obj X) (n + d)).hom ≫
        (toLimInclusionIso F G adj X (n + d)).hom =
        whiskerLeft F.op (toLimInclusionIso F G adj X (n + d + 1)).hom ≫
          (Functor.associator F.op (telescopeIn F (n + d + 1)).op
            ((Ind.inclusion (Telescope C F)).obj X)).inv ≫
          whiskerRight (telescopeInOpIso F (n + d)).hom ((Ind.inclusion (Telescope C F)).obj X) := by
      dsimp [limStepIso, toLim]
      erw [Functor.FullyFaithful.preimageIso_hom, Ind.inclusion.fullyFaithful.map_preimage]
      rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom]
      simp only [Category.assoc]
      erw [← Category.assoc _ ((indMapInclusionIso F G adj).hom.app _),
          Iso.inv_hom_id_app, Category.id_comp]
    have hstep_app := ConcreteCategory.congr_hom (congr_app hstep_nat (op (iterObj F d z))) a
    dsimp [Functor.associator, telescopeInOpIso] at hstep_app
    erw [hstep_app]
    erw [Category.id_comp, ConcreteCategory.comp_apply]
    erw [Iso.trans_inv, op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    rfl

private lemma pullIso_toLim (X : Ind (Telescope C F)) (n k : ℕ) (hn : n ≤ k) (z : C)
    (a : ((Ind.inclusion C).obj ((toLim F G adj).obj X |>.obj k)).obj (op (iterObj F (k - n) z))) :
    pullIso F G adj ((toLim F G adj).obj X) n k hn z a =
      ((toLimInclusionIso F G adj X n).inv.app (op z))
        (((Ind.inclusion (Telescope C F)).obj X).map (levelIso F n k hn z).inv.op
          (((toLimInclusionIso F G adj X k).hom.app (op (iterObj F (k - n) z))) a)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pullIso_eq_pullBy]
  have hd : ∀ (m : ℕ) (hm : m = d) (a' : ((Ind.inclusion C).obj ((toLim F G adj).obj X |>.obj (n + d))).obj
      (op (iterObj F m z))) (h1 : n + d = n + m),
      pullBy F G adj ((toLim F G adj).obj X) n d z
        (((Ind.inclusion C).obj ((toLim F G adj).obj X |>.obj (n + d))).map
          (eqToHom (by subst hm; rfl)).op a') =
      ((toLimInclusionIso F G adj X n).inv.app (op z))
        (((Ind.inclusion (Telescope C F)).obj X).map
          (eqToIso (congrArg (fun t => (⟨t, iterObj F m z⟩ : Telescope C F)) h1) ≪≫
            levelIsoBy F n m z).inv.op
          (((toLimInclusionIso F G adj X (n + d)).hom.app (op (iterObj F m z))) a')) := by
    intro m hm a' h1
    cases hm
    rw [show h1 = rfl from Subsingleton.elim _ _]
    simp only [eqToIso_refl, Iso.refl_trans, eqToHom_refl, op_id]
    rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    exact pullBy_toLim F G adj X n d z a'
  exact hd (n + d - n) (Nat.add_sub_cancel_left n d) a (Nat.add_sub_of_le (Nat.le_add_right n d)).symm

private noncomputable def unitPresheafIso (X : Ind (Telescope C F)) :
    (Ind.inclusion (Telescope C F)).obj X ≅ gluePresheaf F G adj ((toLim F G adj).obj X) :=
  NatIso.ofComponents
    (fun a => ((toLimInclusionIso F G adj X a.unop.level).app (op a.unop.obj)).symm)
    (fun {a b} g => by
      rcases g with ⟨g⟩
      refine Quotient.inductionOn g fun p => ?_
      ext v
      change ((toLimInclusionIso F G adj X b.unop.level).app (op b.unop.obj)).inv
          (((Ind.inclusion (Telescope C F)).obj X).map (op ⟦p⟧) v) =
        ((gluePresheaf F G adj ((toLim F G adj).obj X)).map (op ⟦p⟧))
          (((toLimInclusionIso F G adj X a.unop.level).app (op a.unop.obj)).inv v)
      erw [gluePresheaf_map_mk]
      dsimp only [gluePreMap]
      change ((toLimInclusionIso F G adj X b.unop.level).app (op b.unop.obj)).inv
          (((Ind.inclusion (Telescope C F)).obj X).map (op ⟦p⟧) v) =
        pullIso F G adj ((toLim F G adj).obj X) b.unop.level p.k p.ha b.unop.obj
          (((Ind.inclusion C).obj (((toLim F G adj).obj X).obj p.k)).map p.hom.op
            ((pullIso F G adj ((toLim F G adj).obj X) a.unop.level p.k p.hb a.unop.obj).symm
              (((toLimInclusionIso F G adj X a.unop.level).app (op a.unop.obj)).inv v)))
      symm
      have happ_a : ((toLimInclusionIso F G adj X a.unop.level).app (op a.unop.obj)).inv =
          (toLimInclusionIso F G adj X a.unop.level).inv.app (op a.unop.obj) := rfl
      have happ_b : ((toLimInclusionIso F G adj X b.unop.level).app (op b.unop.obj)).inv =
          (toLimInclusionIso F G adj X b.unop.level).inv.app (op b.unop.obj) := rfl
      rw [happ_a, happ_b, pullIso_toLim]
      have hsymm : (pullIso F G adj ((toLim F G adj).obj X) a.unop.level p.k p.hb a.unop.obj).symm
          (((toLimInclusionIso F G adj X a.unop.level).inv.app (op a.unop.obj)) v) =
          ((toLimInclusionIso F G adj X p.k).inv.app (op (iterObj F (p.k - a.unop.level) a.unop.obj)))
            (((Ind.inclusion (Telescope C F)).obj X).map
              (levelIso F a.unop.level p.k p.hb a.unop.obj).hom.op v) := by
        apply (pullIso F G adj ((toLim F G adj).obj X) a.unop.level p.k p.hb a.unop.obj).injective
        erw [Equiv.apply_symm_apply, pullIso_toLim]
        have hc1 : ((toLimInclusionIso F G adj X p.k).hom.app _)
            (((toLimInclusionIso F G adj X p.k).inv.app _)
              (((Ind.inclusion (Telescope C F)).obj X).map
                (levelIso F a.unop.level p.k p.hb a.unop.obj).hom.op v)) =
            ((Ind.inclusion (Telescope C F)).obj X).map
              (levelIso F a.unop.level p.k p.hb a.unop.obj).hom.op v :=
          ConcreteCategory.congr_hom ((toLimInclusionIso F G adj X p.k).inv_hom_id_app _) _
        have hc1' : ((Ind.inclusion (Telescope C F)).obj X).map
            (levelIso F a.unop.level p.k p.hb a.unop.obj).inv.op
            (((Ind.inclusion (Telescope C F)).obj X).map
              (levelIso F a.unop.level p.k p.hb a.unop.obj).hom.op v) = v := by
          rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
              Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        erw [hc1, hc1']
        exact ConcreteCategory.congr_hom
          ((toLimInclusionIso F G adj X a.unop.level).inv_hom_id_app (op a.unop.obj)) v
      rw [hsymm]
      have hnat_p : ((toLimInclusionIso F G adj X p.k).inv.app
            (op (iterObj F (p.k - (unop b).level) (unop b).obj)))
          (((telescopeIn F p.k).op ⋙ (Ind.inclusion (Telescope C F)).obj X).map p.hom.op
            (((Ind.inclusion (Telescope C F)).obj X).map
              (levelIso F a.unop.level p.k p.hb a.unop.obj).hom.op v)) =
          ((Ind.inclusion C).obj (toLimObj F G adj X p.k)).map p.hom.op
            (((toLimInclusionIso F G adj X p.k).inv.app
              (op (iterObj F (p.k - (unop a).level) (unop a).obj)))
              (((Ind.inclusion (Telescope C F)).obj X).map
                (levelIso F a.unop.level p.k p.hb a.unop.obj).hom.op v)) :=
        ConcreteCategory.congr_hom ((toLimInclusionIso F G adj X p.k).inv.naturality p.hom.op) _
      have hc2 : ∀ (c0 : Cᵒᵖ) z, ((toLimInclusionIso F G adj X p.k).hom.app c0)
          (((toLimInclusionIso F G adj X p.k).inv.app c0) z) = z := fun c0 z =>
        ConcreteCategory.congr_hom ((toLimInclusionIso F G adj X p.k).inv_hom_id_app c0) z
      have h1_eq : ((toLimInclusionIso F G adj X p.k).hom.app
            (op (iterObj F (p.k - (unop b).level) (unop b).obj)))
          (((Ind.inclusion C).obj (toLimObj F G adj X p.k)).map p.hom.op
            (((toLimInclusionIso F G adj X p.k).inv.app
              (op (iterObj F (p.k - (unop a).level) (unop a).obj)))
              (((Ind.inclusion (Telescope C F)).obj X).map
                (levelIso F a.unop.level p.k p.hb a.unop.obj).hom.op v))) =
          (((telescopeIn F p.k).op ⋙ (Ind.inclusion (Telescope C F)).obj X).map p.hom.op)
            (((Ind.inclusion (Telescope C F)).obj X).map
              (levelIso F a.unop.level p.k p.hb a.unop.obj).hom.op v) := by
        rw [← hnat_p]
        exact hc2 _ _
      erw [h1_eq]
      congr 1
      have hfac := congrArg (fun (φ : (⟨(unop b).level, (unop b).obj⟩ : Telescope C F) ⟶
          ⟨(unop a).level, (unop a).obj⟩) =>
          ConcreteCategory.hom (((Ind.inclusion (Telescope C F)).obj X).map φ.op) v)
        (telescope_hom_factor F p.ha p.hb p.hom)
      dsimp only [telescopeIn] at hfac
      erw [op_comp, op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hfac
      erw [← hfac]
      rfl)

private noncomputable def unitIso :
    𝟭 (Ind (Telescope C F)) ≅ toLim F G adj ⋙ fromLim F G adj :=
  NatIso.ofComponents
    (fun X => Ind.inclusion.fullyFaithful.preimageIso
      (unitPresheafIso F G adj X ≪≫
        ((ObjectProperty.ι _).mapIso ((Ind.equivalence (Telescope C F)).counitIso.app
          ⟨gluePresheaf F G adj ((toLim F G adj).obj X),
            isInd_gluePresheaf F G adj ((toLim F G adj).obj X)⟩)).symm))
    (fun {X Y} f => by
      apply (Ind.inclusion (Telescope C F)).map_injective
      dsimp [fromLim]
      simp only [CategoryTheory.Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Ind.inclusion.fullyFaithful.map_preimage]
      erw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      have hnat := ((Ind.equivalence (Telescope C F)).counitIso.inv).naturality
        (ObjectProperty.homMk
          (X := ⟨gluePresheaf F G adj ((toLim F G adj).obj X),
            isInd_gluePresheaf F G adj ((toLim F G adj).obj X)⟩)
          (Y := ⟨gluePresheaf F G adj ((toLim F G adj).obj Y),
            isInd_gluePresheaf F G adj ((toLim F G adj).obj Y)⟩)
          (glueNatTrans F G adj ((toLim F G adj).map f)))
      have hnat' := congrArg (fun φ => φ.hom) hnat
      dsimp [fromLim, Ind.inclusion] at hnat' ⊢
      erw [← Category.assoc, ← hnat', Category.assoc]
      erw [← Category.assoc _ (unitPresheafIso F G adj Y).hom,
          ← Category.assoc (unitPresheafIso F G adj X).hom]
      refine congrArg (· ≫ ((Ind.equivalence (Telescope C F)).counitIso.inv.app
        { obj := gluePresheaf F G adj ((toLim F G adj).obj Y),
          property := isInd_gluePresheaf F G adj ((toLim F G adj).obj Y) }).hom) ?_
      ext a v
      dsimp [unitPresheafIso, glueNatTrans, toLim]
      have ht := ((Ind.equivalence C).counitIso.inv).naturality
        (ObjectProperty.homMk
          (X := ⟨(telescopeIn F a.unop.level).op ⋙ (Ind.inclusion (Telescope C F)).obj X,
            isInd_seqObj F G adj a.unop.level X⟩)
          (Y := ⟨(telescopeIn F a.unop.level).op ⋙ (Ind.inclusion (Telescope C F)).obj Y,
            isInd_seqObj F G adj a.unop.level Y⟩)
          (whiskerLeft (telescopeIn F a.unop.level).op
            ((Ind.inclusion (Telescope C F)).map f)))
      have ht' := congrArg (fun φ => φ.hom) ht
      exact ConcreteCategory.congr_hom (congr_app ht' (op a.unop.obj)) v)

private noncomputable def glueLevelIso (Y : LimInd C G) (n : ℕ) :
    (telescopeIn F n).op ⋙ gluePresheaf F G adj Y ≅ (Ind.inclusion C).obj (Y.obj n) :=
  NatIso.ofComponents
    (fun _ => Iso.refl _)
    (fun {x y} f => by
      simp only [Functor.comp_map, Iso.refl_hom]
      ext v
      change ((gluePresheaf F G adj Y).map (op (⟦(⟨n, le_rfl, le_rfl,
        eqToHom ((congrArg (fun t => iterObj F t (unop y)) (Nat.sub_self n)).trans
          (iterObj_zero F (unop y))) ≫
        f.unop ≫
        eqToHom ((iterObj_zero F (unop x)).symm.trans
          (congrArg (fun t => iterObj F t (unop x)) (Nat.sub_self n).symm))⟩ :
          TelescopePreHom F ⟨n, unop y⟩ ⟨n, unop x⟩)⟧))) v =
        ((Ind.inclusion C).obj (Y.obj n)).map f v
      erw [gluePresheaf_map_mk]
      dsimp only [gluePreMap]
      erw [pullIso_refl, pullIso_refl_symm, ← ConcreteCategory.comp_apply,
          ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp]
      simp
      rfl)

private noncomputable def counitObjIso (Y : LimInd C G) (n : ℕ) :
    ((fromLim F G adj ⋙ toLim F G adj).obj Y).obj n ≅ Y.obj n :=
  Ind.inclusion.fullyFaithful.preimageIso
    (toLimInclusionIso F G adj ((fromLim F G adj).obj Y) n ≪≫
      isoWhiskerLeft (telescopeIn F n).op
        ((ObjectProperty.ι _).mapIso ((Ind.equivalence (Telescope C F)).counitIso.app
          ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩)) ≪≫
      glueLevelIso F G adj Y n)

private lemma whiskerLeft_natTrans_naturality (P Q : Cᵒᵖ ⥤ Type)
    (η : ((whiskeringLeft Cᵒᵖ Cᵒᵖ Type).obj F.op).obj P ⟶ Q) {a b : C} (f : b ⟶ a)
    (w : P.obj (op (F.obj a))) :
    Q.map f.op (η.app (op a) w) = η.app (op b) (P.map (F.map f).op w) :=
  ConcreteCategory.congr_hom (η.naturality f.op).symm w

private lemma counitObjIso_naturality (Y : LimInd C G) (n : ℕ) :
    (indMap G).map (counitObjIso F G adj Y (n + 1)).hom ≫ (Y.iso n).hom =
      (((fromLim F G adj ⋙ toLim F G adj).obj Y).iso n).hom ≫
        (counitObjIso F G adj Y n).hom := by
  apply (Ind.inclusion C).map_injective
  dsimp [counitObjIso, Functor.comp_obj, toLim]
  simp only [CategoryTheory.Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
    Ind.inclusion.fullyFaithful.map_preimage]
  erw [Iso.trans_hom, Iso.trans_hom, isoWhiskerLeft_hom]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.symm_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom]
  simp only [Category.assoc]
  dsimp [Functor.associator, telescopeInOpIso]
  erw [Category.id_comp]
  have hnat_ind :
      (Ind.inclusion C).map ((indMap G).map
        ((Ind.inclusion.fullyFaithful.preimageIso
          (toLimInclusionIso F G adj ((fromLim F G adj).obj Y) (n + 1) ≪≫
            isoWhiskerLeft (telescopeIn F (n + 1)).op
              ((ObjectProperty.ι _).mapIso ((Ind.equivalence (Telescope C F)).counitIso.app
                ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩)) ≪≫
            glueLevelIso F G adj Y (n + 1))).hom)) =
      (indMapInclusionIso F G adj).hom.app _ ≫
        whiskerLeft F.op ((toLimInclusionIso F G adj ((fromLim F G adj).obj Y) (n + 1)).hom ≫
          whiskerLeft (telescopeIn F (n + 1)).op
            (((Ind.equivalence (Telescope C F)).counitIso.app
              ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩).hom.hom) ≫
          (glueLevelIso F G adj Y (n + 1)).hom) ≫
        (indMapInclusionIso F G adj).inv.app (Y.obj (n + 1)) := by
    have hn0 := (indMapInclusionIso F G adj).hom.naturality
      ((Ind.inclusion.fullyFaithful.preimageIso
        (toLimInclusionIso F G adj ((fromLim F G adj).obj Y) (n + 1) ≪≫
          isoWhiskerLeft (telescopeIn F (n + 1)).op
            ((ObjectProperty.ι _).mapIso ((Ind.equivalence (Telescope C F)).counitIso.app
              ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩)) ≪≫
          glueLevelIso F G adj Y (n + 1))).hom)
    have hn1 := congrArg (· ≫ (indMapInclusionIso F G adj).inv.app (Y.obj (n + 1))) hn0
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at hn1
    dsimp only [Functor.comp_map] at hn1
    erw [Ind.inclusion.fullyFaithful.map_preimage, Iso.trans_hom, Iso.trans_hom,
        isoWhiskerLeft_hom] at hn1
    exact hn1
  erw [hnat_ind]
  simp only [whiskerLeft_comp, Category.assoc]
  refine congrArg ((indMapInclusionIso F G adj).hom.app _ ≫
    whiskerLeft F.op (toLimInclusionIso F G adj ((fromLim F G adj).obj Y) (n + 1)).hom ≫ ·) ?_
  have hcancel : (toLimInclusionIso F G adj ((fromLim F G adj).obj Y) n).inv ≫
      (toLimInclusionIso F G adj ((fromLim F G adj).obj Y) n).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  rw [← Category.assoc _ (toLimInclusionIso F G adj ((fromLim F G adj).obj Y) n).hom,
      hcancel, Category.id_comp]
  ext x w
  have hglue : (gluePresheaf F G adj Y).map ((telescopeInIso F n).inv.app (unop x)).op =
      (limStepIso F G adj Y n).hom.app x := by
    ext v
    dsimp only [Functor.comp_obj, telescopeIn, gluePresheaf] at v ⊢
    have h_tel_eq : iterObj F (n + 1 - n) (unop x) =
        iterObj F (n + 1 - (n + 1)) (F.obj (unop x)) := by
      rw [Nat.sub_self, show n + 1 - n = 1 by omega]; rfl
    change ((gluePresheaf F G adj Y).map (op (⟦⟨n + 1, Nat.le_succ n, Nat.le_refl (n + 1),
        eqToHom h_tel_eq⟩⟧ :
        (⟨n, unop x⟩ : Telescope C F) ⟶ ⟨n + 1, F.obj (unop x)⟩))) v =
      (limStepIso F G adj Y n).hom.app x v
    erw [gluePresheaf_map_mk]
    dsimp only [gluePreMap]
    erw [pullIso_refl_symm]
    change pullIso F G adj Y n (n + 1) (Nat.le_succ n) (unop x) _ = _
    erw [pullIso_succ F G adj Y n n le_rfl (unop x), pullIso_refl]
    rw [whiskerLeft_natTrans_naturality F ((Ind.inclusion C).obj (Y.obj (n + 1)))
      ((Ind.inclusion C).obj (Y.obj n)) (limStepIso F G adj Y n).hom]
    congr 1
    have h_inner : ∀ {A B D E : C} (h₁ : B = A) (h₂ : D = F.obj A) (h₃ : D = E)
        (h₄ : E = F.obj B)
        (w0 : ((Ind.inclusion C).obj (Y.obj (n + 1))).obj (op (F.obj B))),
        ((Ind.inclusion C).obj (Y.obj (n + 1))).map (F.map (eqToHom h₁)).op
          (((Ind.inclusion C).obj (Y.obj (n + 1))).map (eqToHom (congrArg op h₂))
            (((Ind.inclusion C).obj (Y.obj (n + 1))).map (eqToHom h₃).op
              (((Ind.inclusion C).obj (Y.obj (n + 1))).map (eqToHom h₄).op w0))) = w0 := by
      intro A B D E h₁ h₂ h₃ h₄ w0
      subst h₁; subst h₂; subst h₃
      simp only [CategoryTheory.Functor.map_id, eqToHom_refl, op_id, ConcreteCategory.id_apply]
    exact h_inner
      ((congrArg (fun t => iterObj F t (unop x)) (Nat.sub_self n)).trans
        (iterObj_zero F (unop x))).symm
      ((congrArg (fun t => iterObj F t (unop x)) (show n + 1 - n = 1 by omega)).trans
        (congrArg F.obj (congrArg (fun t => iterObj F t (unop x)) (Nat.sub_self n).symm)))
      h_tel_eq
      ((congrArg (fun t => iterObj F t (F.obj (unop x))) (Nat.sub_self (n + 1))).trans
        (iterObj_zero F (F.obj (unop x))))
      v
  have hnat := ConcreteCategory.congr_hom
    (((Ind.equivalence (Telescope C F)).counitIso.app
      ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩).hom.hom.naturality
      ((telescopeInIso F n).inv.app (unop x)).op) w
  have hlhs : ConcreteCategory.hom
      ((F.op.whiskerLeft ((telescopeIn F (n + 1)).op.whiskerLeft
          ((Ind.equivalence (Telescope C F)).counitIso.app
            ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩).hom.hom) ≫
        F.op.whiskerLeft (glueLevelIso F G adj Y (n + 1)).hom ≫
        (indMapInclusionIso F G adj).inv.app (Y.obj (n + 1)) ≫
        (Ind.inclusion C).map (Y.iso n).hom).app x) w =
      (limStepIso F G adj Y n).hom.app x
        (((Ind.equivalence (Telescope C F)).counitIso.app
          ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩).hom.hom.app
          (op ((telescopeIn F (n + 1)).obj (F.obj (unop x)))) w) := by
    dsimp only [limStepIso, glueLevelIso, NatIso.ofComponents_hom_app, Iso.refl_hom,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.whiskeringLeft_obj_obj,
      Functor.comp_map, NatTrans.comp_app, whiskerLeft_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
    rfl
  have hrhs : ConcreteCategory.hom
      (((Functor.associator F.op (telescopeIn F (n + 1)).op
          ((Ind.inclusion (Telescope C F)).obj ((fromLim F G adj).obj Y))).inv ≫
        whiskerRight (telescopeInOpIso F n).hom
          ((Ind.inclusion (Telescope C F)).obj ((fromLim F G adj).obj Y)) ≫
        (telescopeIn F n).op.whiskerLeft
          ((Ind.equivalence (Telescope C F)).counitIso.app
            ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩).hom.hom ≫
        (glueLevelIso F G adj Y n).hom).app x) w =
      ((Ind.equivalence (Telescope C F)).counitIso.app
        ⟨gluePresheaf F G adj Y, isInd_gluePresheaf F G adj Y⟩).hom.hom.app
        (op ((telescopeIn F n).obj (unop x)))
        (((Ind.inclusion (Telescope C F)).obj ((fromLim F G adj).obj Y)).map
          ((telescopeInIso F n).inv.app (unop x)).op w) := by
    dsimp only [glueLevelIso, NatIso.ofComponents_hom_app, Iso.refl_hom,
      Functor.comp_map, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      Functor.associator, telescopeInOpIso, Iso.op, Iso.symm_hom,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
    rfl
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  erw [← hglue]
  dsimp only [fromLim, Ind.inclusion] at hnat ⊢
  exact hnat.symm

private noncomputable def counitIso :
    fromLim F G adj ⋙ toLim F G adj ≅ 𝟭 (LimInd C G) :=
  NatIso.ofComponents
    (fun Y =>
      { hom :=
          { app := fun n => (counitObjIso F G adj Y n).hom
            naturality := fun n => counitObjIso_naturality F G adj Y n }
        inv :=
          { app := fun n => (counitObjIso F G adj Y n).inv
            naturality := fun n => by
              have hhom := counitObjIso_naturality F G adj Y n
              calc (indMap G).map (counitObjIso F G adj Y (n + 1)).inv ≫
                    (((fromLim F G adj ⋙ toLim F G adj).obj Y).iso n).hom
                  = (indMap G).map (counitObjIso F G adj Y (n + 1)).inv ≫
                      (((fromLim F G adj ⋙ toLim F G adj).obj Y).iso n).hom ≫
                      (counitObjIso F G adj Y n).hom ≫ (counitObjIso F G adj Y n).inv := by
                      simp
                _ = (indMap G).map (counitObjIso F G adj Y (n + 1)).inv ≫
                      ((indMap G).map (counitObjIso F G adj Y (n + 1)).hom ≫ (Y.iso n).hom) ≫
                      (counitObjIso F G adj Y n).inv := by
                      rw [← Category.assoc _ _ (counitObjIso F G adj Y n).inv, ← hhom,
                          Category.assoc]
                _ = (Y.iso n).hom ≫ (counitObjIso F G adj Y n).inv := by
                      simp only [Category.assoc]
                      rw [← (indMap G).map_comp_assoc, Iso.inv_hom_id,
                          (indMap G).map_id, Category.id_comp] }
        hom_inv_id := by
          have hext : ∀ {A B : LimInd C G} {g₁ g₂ : A ⟶ B},
              (∀ n, g₁.app n = g₂.app n) → g₁ = g₂ := by
            intro A B ⟨g₁, _⟩ ⟨g₂, _⟩ h
            congr 1; exact funext h
          apply hext; intro n; exact (counitObjIso F G adj Y n).hom_inv_id
        inv_hom_id := by
          have hext : ∀ {A B : LimInd C G} {g₁ g₂ : A ⟶ B},
              (∀ n, g₁.app n = g₂.app n) → g₁ = g₂ := by
            intro A B ⟨g₁, _⟩ ⟨g₂, _⟩ h
            congr 1; exact funext h
          apply hext; intro n; exact (counitObjIso F G adj Y n).inv_hom_id })
    (fun {Y₁ Y₂} f => by
      have hext : ∀ {A B : LimInd C G} {g₁ g₂ : A ⟶ B},
          (∀ n, g₁.app n = g₂.app n) → g₁ = g₂ := by
        intro A B ⟨g₁, _⟩ ⟨g₂, _⟩ h
        congr 1; exact funext h
      apply hext
      intro n
      apply (Ind.inclusion C).map_injective
      have happ : ∀ {A B D : LimInd C G} (g₁ : A ⟶ B) (g₂ : B ⟶ D) (k : ℕ),
          (g₁ ≫ g₂).app k = g₁.app k ≫ g₂.app k := fun _ _ _ => rfl
      rw [happ, happ]
      erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      dsimp only [counitObjIso, Functor.comp_obj, toLim, fromLim]
      simp only [Functor.FullyFaithful.preimageIso_hom, Ind.inclusion.fullyFaithful.map_preimage]
      erw [Iso.trans_hom, Iso.trans_hom, isoWhiskerLeft_hom, Category.assoc]
      have h1 := congrArg (fun φ => φ.hom)
        (((Ind.equivalence C).counitIso.hom).naturality
          (ObjectProperty.homMk
            (X := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj ((fromLim F G adj).obj Y₁),
              isInd_seqObj F G adj n ((fromLim F G adj).obj Y₁)⟩)
            (Y := ⟨(telescopeIn F n).op ⋙ (Ind.inclusion (Telescope C F)).obj ((fromLim F G adj).obj Y₂),
              isInd_seqObj F G adj n ((fromLim F G adj).obj Y₂)⟩)
            (whiskerLeft (telescopeIn F n).op
              ((Ind.inclusion (Telescope C F)).map ((fromLim F G adj).map f)))))
      have h2 := congrArg (fun φ => φ.hom)
        (((Ind.equivalence (Telescope C F)).counitIso.hom).naturality
          (ObjectProperty.homMk
            (X := ⟨gluePresheaf F G adj Y₁, isInd_gluePresheaf F G adj Y₁⟩)
            (Y := ⟨gluePresheaf F G adj Y₂, isInd_gluePresheaf F G adj Y₂⟩)
            (glueNatTrans F G adj f)))
      dsimp [Ind.inclusion, fromLim] at h1 h2 ⊢
      erw [← Category.assoc _ ((Ind.equivalence C).counitIso.hom.app _).hom, h1, Category.assoc]
      congr 1
      erw [← Category.assoc _ (whiskerLeft (telescopeIn F n).op _), ← whiskerLeft_comp, h2,
          whiskerLeft_comp, Category.assoc])

private noncomputable def mainEquiv : Ind (Telescope C F) ≌ LimInd C G :=
  CategoryTheory.Equivalence.mk (toLim F G adj) (fromLim F G adj)
    (unitIso F G adj) (counitIso F G adj)

end BackwardAndEquiv

end MO148525

theorem OMA.solution : type_of% @OMA.S_mo_148525.main := by
  intro C _ F G ⟨adj⟩
  exact ⟨MO148525.mainEquiv F G adj⟩
