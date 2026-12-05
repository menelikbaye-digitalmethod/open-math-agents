import OMAStatements.S_mo_166246

namespace Mo166246Proof

open CategoryTheory

private def countLt {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (n + 2)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (m + 1) => (f i).val < j.val)).card

private lemma countLt_lt {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (n + 2)) :
    countLt f j < m + 2 := by
  have hle : countLt f j ≤ m + 1 := by
    calc countLt f j
        ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_filter_le _ _
      _ = m + 1 := Finset.card_fin _
  omega

private def dMap {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) :
    Fin (n + 2) →o Fin (m + 2) where
  toFun j := ⟨countLt f j, countLt_lt f j⟩
  monotone' j₁ j₂ hj := by
    change countLt f j₁ ≤ countLt f j₂
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi hj

private lemma card_filter_lt_eq {m : ℕ} (i : Fin (m + 1)) :
    (Finset.univ.filter (fun k : Fin (m + 1) => k.val < i.val)).card = i.val := by
  have h : Finset.univ.filter (fun k : Fin (m + 1) => k.val < i.val) =
      Finset.map (Fin.castLEEmb i.is_lt.le) (Finset.univ : Finset (Fin i.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply,
      Fin.ext_iff]
    exact ⟨fun hk => ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.is_lt⟩
  rw [h, Finset.card_map, Finset.card_fin]

private lemma dMap_lt_iff {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (i : Fin (m + 1)) (j : Fin (n + 2)) :
    i.val < (dMap f j).val ↔ (f i).val < j.val := by
  change i.val < (Finset.univ.filter (fun k : Fin (m + 1) => (f k).val < j.val)).card ↔
    (f i).val < j.val
  set S := Finset.univ.filter (fun k : Fin (m + 1) => (f k).val < j.val)
  set T := Finset.univ.filter (fun k : Fin (m + 1) => k.val < i.val)
  have hT : T.card = i.val := card_filter_lt_eq i
  constructor
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ T := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hki
      have hik : i ≤ k := Fin.le_def.mpr (by omega)
      have hfk : (f i).val ≤ (f k).val := Fin.le_def.mp (f.monotone hik)
      omega
    have hcard := Finset.card_le_card hsub
    omega
  · intro hfi
    have hss : T ⊂ S := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp [S, hfi]
        · simp [T]
      · intro k hk
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfk : (f k).val ≤ (f i).val := Fin.le_def.mp (f.monotone (Fin.le_def.mpr hk.le))
        omega
    have hcard := Finset.card_lt_card hss
    omega

private lemma orderHom_ext_of_lt_iff {a b : ℕ} {g₁ g₂ : Fin a →o Fin (b + 1)}
    (h : ∀ (j : Fin b) (i : Fin a), j.val < (g₁ i).val ↔ j.val < (g₂ i).val) :
    g₁ = g₂ := by
  ext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h' := (h ⟨(g₁ i).val, by omega⟩ i).mpr hlt
    dsimp only at h'
    omega
  · have h' := (h ⟨(g₂ i).val, by omega⟩ i).mp hlt
    dsimp only at h'
    omega

private lemma orderHom_ext_of_val_lt_iff {a b : ℕ} {g₁ g₂ : Fin a →o Fin b}
    (h : ∀ (j : Fin b) (i : Fin a), (g₁ i).val < j.val ↔ (g₂ i).val < j.val) :
    g₁ = g₂ := by
  ext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h' := (h (g₂ i) i).mp hlt
    omega
  · have h' := (h (g₁ i) i).mpr hlt
    omega

private lemma dMap_id (m : ℕ) :
    dMap (OrderHom.id : Fin (m + 1) →o Fin (m + 1)) = OrderHom.id := by
  refine orderHom_ext_of_lt_iff fun i j => ?_
  rw [dMap_lt_iff]
  rfl

private lemma dMap_comp {m n p : ℕ}
    (f : Fin (m + 1) →o Fin (n + 1)) (g : Fin (n + 1) →o Fin (p + 1)) :
    dMap (g.comp f) = (dMap f).comp (dMap g) := by
  refine orderHom_ext_of_lt_iff fun i k => ?_
  rw [dMap_lt_iff]
  change (g (f i)).val < k.val ↔ i.val < (dMap f (dMap g k)).val
  rw [dMap_lt_iff, dMap_lt_iff]

private lemma dMap_injective {m n : ℕ} :
    Function.Injective (dMap (m := m) (n := n)) := by
  intro f₁ f₂ h
  refine orderHom_ext_of_val_lt_iff fun j i => ?_
  have h1 : i.val < (dMap f₁ j.castSucc).val ↔
      i.val < (dMap f₂ j.castSucc).val := by
    rw [h]
  rw [dMap_lt_iff, dMap_lt_iff] at h1
  simpa only [Fin.val_castSucc] using h1

private lemma dMap_sigma {n : ℕ} (i : Fin (n + 1)) :
    dMap (SimplexCategory.σ i).toOrderHom =
      (SimplexCategory.δ (n := n + 1) i.succ.castSucc).toOrderHom := by
  refine orderHom_ext_of_lt_iff fun k j => ?_
  rw [dMap_lt_iff]
  change (i.predAbove k).val < j.val ↔ k.val < (i.succ.castSucc.succAbove j).val
  dsimp only [Fin.predAbove, Fin.succAbove]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.dite_val, Fin.ite_val,
    Fin.val_pred, Fin.coe_castPred]
  split_ifs <;> omega

private lemma dMap_delta {n : ℕ} (i : Fin (n + 2)) :
    dMap (SimplexCategory.δ i).toOrderHom =
      (SimplexCategory.σ (n := n + 1) i).toOrderHom := by
  refine orderHom_ext_of_lt_iff fun k j => ?_
  rw [dMap_lt_iff]
  change (i.succAbove k).val < j.val ↔ k.val < (i.predAbove j).val
  dsimp only [Fin.succAbove, Fin.predAbove]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.dite_val, Fin.ite_val,
    Fin.val_pred, Fin.coe_castPred]
  split_ifs <;> omega

private def D : Opposite SimplexCategory ⥤ SimplexCategory where
  obj X := SimplexCategory.mk (X.unop.len + 1)
  map f := SimplexCategory.mkHom (dMap f.unop.toOrderHom)
  map_id X := by
    apply SimplexCategory.Hom.ext
    exact dMap_id X.unop.len
  map_comp f g := by
    apply SimplexCategory.Hom.ext
    exact dMap_comp g.unop.toOrderHom f.unop.toOrderHom

end Mo166246Proof

theorem OMA.solution : type_of% @OMA.S_mo_166246.main := by
  refine ⟨Mo166246Proof.D, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro X Y hXY
    cases X with | op X =>
    cases Y with | op Y =>
    cases X with | mk lx =>
    cases Y with | mk ly =>
    have hl : lx + 1 = ly + 1 := congrArg SimplexCategory.len hXY
    have : lx = ly := by omega
    subst this
    rfl
  · refine ⟨fun {X Y} f g hfg => ?_⟩
    have h1 : Mo166246Proof.dMap f.unop.toOrderHom = Mo166246Proof.dMap g.unop.toOrderHom :=
      congrArg SimplexCategory.Hom.toOrderHom hfg
    have h2 : f.unop.toOrderHom = g.unop.toOrderHom := Mo166246Proof.dMap_injective h1
    exact Quiver.Hom.unop_inj (SimplexCategory.Hom.ext f.unop g.unop h2)
  · intro n i
    apply SimplexCategory.Hom.ext
    exact Mo166246Proof.dMap_sigma i
  · intro n i
    apply SimplexCategory.Hom.ext
    exact Mo166246Proof.dMap_delta i
