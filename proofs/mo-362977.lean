import OMAStatements.S_mo_362977

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]

/-- A map into the quotient lifts if its composition with the extension class is zero. -/
private theorem lift_of_ext_comp_eq_zero {S : ShortComplex C} (hS : S.ShortExact)
    {A : C} (f : A ⟶ S.X₃) (hf : (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0) :
    ∃ m : A ⟶ S.X₂, m ≫ S.g = f := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ A hS (Ext.mk₀ f) (zero_add 1) hf
  obtain ⟨m, rfl⟩ := (Ext.mk₀_bijective A S.X₂).surjective x
  rw [Ext.mk₀_comp_mk₀] at hx
  exact ⟨m, (Ext.mk₀_bijective A S.X₃).injective hx⟩

private theorem extClass_ne_zero {S : ShortComplex C} (hS : S.ShortExact)
    (hind : Indecomposable S.X₂) (hX : ¬ IsZero S.X₁) (hY : ¬ IsZero S.X₃) :
    hS.extClass ≠ 0 := by
  intro hzero
  obtain ⟨s, hs⟩ := lift_of_ext_comp_eq_zero hS (𝟙 S.X₃) (by simp [hzero])
  let splitting := ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f
  exact (hind.2 S.X₁ S.X₃ splitting.isoBinaryBiproduct).elim hX hY

/-- Equality of extension classes gives a map of sequences with identity endpoint maps. -/
private theorem commuting_iso_of_extClass_eq {X Y M N : C}
    {i : X ⟶ M} {q : M ⟶ Y} {j : X ⟶ N} {p : N ⟶ Y}
    {zeroM : i ≫ q = 0} {zeroN : j ≫ p = 0}
    (hM : (ShortComplex.mk i q zeroM).ShortExact)
    (hN : (ShortComplex.mk j p zeroN).ShortExact)
    (heq : hM.extClass = hN.extClass) :
    ∃ e : M ≅ N, i ≫ e.hom = j ∧ e.hom ≫ p = q := by
  let S := ShortComplex.mk i q zeroM
  let T := ShortComplex.mk j p zeroN
  obtain ⟨m, hm⟩ : ∃ m : M ⟶ N, m ≫ p = q :=
    lift_of_ext_comp_eq_zero hN q (by
      rw [← heq]
      exact hM.comp_extClass)
  have hik : (i ≫ m) ≫ p = 0 := by rw [Category.assoc, hm, zeroM]
  let lift := KernelFork.IsLimit.lift' hN.fIsKernel (i ≫ m) hik
  let a : X ⟶ X := lift.val
  have ha : a ≫ j = i ≫ m := lift.property
  let φ : S ⟶ T := ShortComplex.homMk a m (𝟙 Y) ha (by
    change m ≫ p = q ≫ 𝟙 Y
    rwa [Category.comp_id])
  have hnat : hM.extClass.comp (Ext.mk₀ a) (add_zero 1) = hN.extClass := by
    have h := hM.extClass_naturality hN φ
    change hM.extClass.comp (Ext.mk₀ a) (add_zero 1) =
      (Ext.mk₀ (𝟙 Y)).comp hN.extClass (zero_add 1) at h
    simpa only [Ext.mk₀_id_comp] using h
  -- Extend the difference between the induced map on X and the identity.
  let δ : (X ⟶ X) →+ Ext.{w} Y X 1 :=
    (hM.extClass.precomp X (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have hδ : hM.extClass.comp (Ext.mk₀ (a - 𝟙 X)) (add_zero 1) = 0 := by
    change δ (a - 𝟙 X) = 0
    rw [map_sub]
    change hM.extClass.comp (Ext.mk₀ a) (add_zero 1) -
      hM.extClass.comp (Ext.mk₀ (𝟙 X)) (add_zero 1) = 0
    rw [hnat, Ext.comp_mk₀_id, heq, sub_self]
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hM X (Ext.mk₀ (a - 𝟙 X)) (add_zero 1) hδ
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective M X).surjective x
  rw [Ext.mk₀_comp_mk₀] at hx
  have hb : i ≫ b = a - 𝟙 X := (Ext.mk₀_bijective X X).injective hx
  let f : M ⟶ N := m - b ≫ j
  have hf₁ : i ≫ f = j := by
    dsimp [f]
    rw [Preadditive.comp_sub, ← Category.assoc, hb, Preadditive.sub_comp,
      Category.id_comp, ha, sub_sub_cancel]
  have hf₂ : f ≫ p = q := by
    dsimp [f]
    rw [Preadditive.sub_comp, hm, Category.assoc, zeroN, comp_zero, sub_zero]
  let ψ : S ⟶ T := ShortComplex.homMk (𝟙 X) f (𝟙 Y) (by
    change 𝟙 X ≫ j = i ≫ f
    rw [Category.id_comp, hf₁]) (by
    change f ≫ p = q ≫ 𝟙 Y
    rwa [Category.comp_id])
  have : IsIso f :=
    ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' ψ hM hN
      (show IsIso (𝟙 X) from inferInstance) (show IsIso (𝟙 Y) from inferInstance)
  exact ⟨asIso f, hf₁, hf₂⟩

theorem OMA.solution : type_of% @OMA.S_mo_362977.main := by
  intro R _ X M N Y i q j p zeroM zeroN hM hN _ _ hindM hindN ⟨e⟩
  have ha : e.symm 1 ≠ 0 := by
    intro h
    have : (1 : ZMod 2) = 0 := e.symm.injective (h.trans e.symm.map_zero.symm)
    exact one_ne_zero this
  have hX : ¬ IsZero X := by
    intro h
    apply ha
    calc
      e.symm 1 = (e.symm 1).comp (Ext.mk₀ (𝟙 X)) (add_zero 1) := (Ext.comp_mk₀_id _).symm
      _ = 0 := by rw [h.eq_of_src (𝟙 X) 0]; simp
  have hY : ¬ IsZero Y := by
    intro h
    apply ha
    calc
      e.symm 1 = (Ext.mk₀ (𝟙 Y)).comp (e.symm 1) (zero_add 1) := (Ext.mk₀_id_comp _).symm
      _ = 0 := by rw [h.eq_of_src (𝟙 Y) 0]; simp
  have hMnonzero := extClass_ne_zero hM hindM hX hY
  have hNnonzero := extClass_ne_zero hN hindN hX hY
  have to_one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hOne (x : Ext Y X 1) (hx : x ≠ 0) : e x = 1 :=
    to_one (e x) (fun h => hx (e.injective (h.trans e.map_zero.symm)))
  have heq : hM.extClass = hN.extClass :=
    e.injective ((hOne _ hMnonzero).trans (hOne _ hNnonzero).symm)
  obtain ⟨iso, hf₁, hf₂⟩ := commuting_iso_of_extClass_eq hM hN heq
  exact ⟨⟨iso⟩, iso.hom, hf₁, hf₂⟩
