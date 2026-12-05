import OMAStatements.S_mo_495082

namespace OMA.S_mo_495082

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {I D W : MorphismProperty C}

private theorem inflation_from_zero (E : IsQuillenExact I D) (X : C) :
    I (0 : (0 : C) ⟶ X) := by
  let := E.deflations_multiplicative
  let := E.inflations_respect_iso
  obtain ⟨K, k, hk, h, ⟨hkern⟩, _⟩ := E.deflation_has_pair (D.id_mem X)
  have hK : IsZero K := KernelFork.IsLimit.isZero_of_mono hkern
  have hki : (hK.iso (isZero_zero C)).inv ≫ k = (0 : (0 : C) ⟶ X) :=
    (isZero_zero C).eq_of_src _ _
  rw [← hki]
  exact MorphismProperty.RespectsIso.precomp I _ _ hk

variable [HasBinaryBiproducts C]

private theorem inflation_biprod_graph (E : IsQuillenExact I D)
    {A B X : C} {i : A ⟶ B} (hi : I i) (f : A ⟶ X) :
    I (biprod.lift i f) := by
  let := E.inflations_cobase_change
  let := E.inflations_multiplicative
  have hgraph : IsPushout (0 : (0 : C) ⟶ X) (0 : (0 : C) ⟶ A)
      biprod.inr (biprod.lift (𝟙 A) f) := by
    apply IsPushout.mk' (by simp)
    · intro T s t hr hg
      apply biprod.hom_ext' _ _ _ hr
      have hs : biprod.lift (𝟙 A) f = biprod.inl + f ≫ biprod.inr := by
        apply biprod.hom_ext <;> simp [Preadditive.add_comp]
      simpa [hs, Preadditive.add_comp, Category.assoc, hr] using hg
    · intro T s t _
      refine ⟨biprod.desc (t - f ≫ s) s, by simp, ?_⟩
      simp [biprod.lift_desc]
  have hbiprod : IsPushout i (biprod.inl : A ⟶ A ⊞ X)
      (biprod.inl : B ⟶ B ⊞ X) (biprod.map i (𝟙 X)) := by
    refine IsPushout.of_left ?_ (by simp) (IsPushout.of_has_biproduct A X)
    simp
  have hg := I.of_isPushout hgraph.flip (inflation_from_zero E X)
  have hb := I.of_isPushout hbiprod.flip hi
  have heq : biprod.lift (𝟙 A) f ≫ biprod.map i (𝟙 X) = biprod.lift i f := by
    apply biprod.hom_ext <;> simp
  rw [← heq]
  exact I.comp_mem _ _ hg hb

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- Gluing over an unchanged base when both legs of each span are inflations. -/
private theorem weak_two_inflation_pushout (E : IsQuillenExact I D)
    (H : IsSchlichtingWeakEquivalence I D W)
    {A B X P B' X' P' : C} {i : A ⟶ B} {j : A ⟶ X} {k : B ⟶ P} {l : X ⟶ P}
    {i' : A ⟶ B'} {j' : A ⟶ X'} {k' : B' ⟶ P'} {l' : X' ⟶ P'}
    {b : B ⟶ B'} {c : X ⟶ X'} {p : P ⟶ P'}
    (s : IsPushout i j k l) (t : IsPushout i' j' k' l')
    (hj : I j) (hi' : I i') (hib : i ≫ b = i') (hjc : j ≫ c = j')
    (hkp : k ≫ p = b ≫ k') (hlp : l ≫ p = c ≫ l')
    (hb : W b) (hc : W c) : W p := by
  let := E.inflations_cobase_change
  let := H.two_out_of_three
  obtain ⟨M, lM, kM, hm'⟩ := E.pushout_exists i' hj
  have hm := hm'.flip
  let x : P ⟶ M := s.desc (b ≫ kM) lM (by rw [← Category.assoc, hib, hm.w])
  let y : M ⟶ P' := hm.desc k' (c ≫ l') (by rw [← Category.assoc, hjc, t.w])
  have hxk : k ≫ x = b ≫ kM := s.inl_desc ..
  have hxl : l ≫ x = lM := s.inr_desc ..
  have hyk : kM ≫ y = k' := hm.inl_desc ..
  have hyl : lM ≫ y = c ≫ l' := hm.inr_desc ..
  have sx : IsPushout k b x kM := by
    refine IsPushout.of_top ?_ hxk s.flip
    rw [hib, hxl]
    exact hm.flip
  have sy : IsPushout lM c y l' := by
    refine IsPushout.of_top ?_ hyl hm
    rw [hjc, hyk]
    exact t
  have hx := (H.pushouts (I.of_isPushout s hj)).of_isPushout sx hb
  have hy := (H.pushouts (I.of_isPushout hm.flip hi')).of_isPushout sy hc
  have hp : x ≫ y = p := by
    apply s.hom_ext
    · rw [← Category.assoc, hxk, Category.assoc, hyk, hkp]
    · rw [← Category.assoc, hxl, hyl, hlp]
  rw [← hp]
  exact W.comp_mem _ _ hx hy

omit [HasZeroObject C] in
/-- The double pushout of an inflation with cokernel q is B ⊞ Q. -/
private theorem double_pushout
    {A B Q : C} {i : A ⟶ B} {q : B ⟶ Q} {eq : i ≫ q = 0}
    (hq : IsColimit (CokernelCofork.ofπ q eq)) :
    IsPushout i i biprod.inl (biprod.lift (𝟙 B) q) := by
  let : Epi q := epi_of_isColimit_cofork hq
  apply IsPushout.mk'
  · apply biprod.hom_ext <;> simp [eq]
  · intro T s t hs ht
    apply biprod.hom_ext' _ _ hs
    have h : biprod.lift (𝟙 B) q = biprod.inl + q ≫ biprod.inr := by
      apply biprod.hom_ext <;> simp [Preadditive.add_comp]
    rw [h, Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc, hs] at ht
    exact (cancel_epi q).mp (add_left_cancel ht)
  · intro T s t h
    obtain ⟨d, hd : q ≫ d = t - s⟩ := CokernelCofork.IsColimit.desc' hq (t - s) (by simp [Preadditive.comp_sub, h])
    exact ⟨biprod.desc s d, by simp, by simp [biprod.lift_desc, hd]⟩

omit [HasZeroObject C] in
/-- With a fixed kernel, the quotient comparison is a retract of the double pushout comparison. -/
private theorem weak_quotient_fixed_kernel (E : IsQuillenExact I D)
    (H : IsSchlichtingWeakEquivalence I D W)
    {A B B' Q Q' : C} {i : A ⟶ B} {i' : A ⟶ B'} {q : B ⟶ Q} {q' : B' ⟶ Q'}
    {eq : i ≫ q = 0} {eq' : i' ≫ q' = 0}
    (hq : IsColimit (CokernelCofork.ofπ q eq))
    (hq' : IsColimit (CokernelCofork.ofπ q' eq'))
    {b : B ⟶ B'} {d : Q ⟶ Q'} (hi : I i) (hi' : I i')
    (hib : i ≫ b = i') (hqd : q ≫ d = b ≫ q') (hb : W b) : W d := by
  let := H.retracts
  have h₁ : biprod.inl ≫ biprod.map b d = b ≫ (biprod.inl : B' ⟶ B' ⊞ Q') := by simp
  have h₂ : biprod.lift (𝟙 B) q ≫ biprod.map b d = b ≫ biprod.lift (𝟙 B') q' := by
    apply biprod.hom_ext <;> simp [hqd]
  have h := weak_two_inflation_pushout E H (double_pushout hq) (double_pushout hq')
    hi hi' hib hib h₁ h₂ hb hb
  exact W.of_retract
    ⟨Arrow.homMk' biprod.inr biprod.inr (by simp),
      Arrow.homMk' biprod.snd biprod.snd (by simp),
      by apply Arrow.hom_ext <;> simp⟩ h

/-- Cokernels of a map and of a cobase change of that map have the same vertex. -/
private noncomputable def cokernel_after_pushout
    {A B A' M Q : C} {i : A ⟶ B} {a : A ⟶ A'}
    {v : B ⟶ M} {iM : A' ⟶ M} {q : B ⟶ Q} {eq : i ≫ q = 0}
    (s : IsPushout i a v iM) (hq : IsColimit (CokernelCofork.ofπ q eq)) :
    IsColimit (CokernelCofork.ofπ (f := iM) (s.desc q 0 (by simpa using eq))
      (s.inr_desc ..)) := by
  let qM := s.desc q 0 (by simpa using eq)
  have hv : v ≫ qM = q := s.inl_desc ..
  have hiM : iM ≫ qM = 0 := s.inr_desc ..
  change IsColimit (CokernelCofork.ofπ qM hiM)
  let : Epi q := epi_of_isColimit_cofork hq
  have : Epi qM := by
    have : Epi (v ≫ qM) := by rw [hv]; infer_instance
    exact epi_of_epi v qM
  refine CokernelCofork.IsColimit.ofπ' qM hiM (fun k hk => ?_)
  have h : i ≫ v ≫ k = 0 := by rw [← Category.assoc, s.w, Category.assoc, hk, comp_zero]
  obtain ⟨l, hl : q ≫ l = v ≫ k⟩ := CokernelCofork.IsColimit.desc' hq (v ≫ k) h
  refine ⟨l, s.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, hv, hl]
  · rw [← Category.assoc, hiM, zero_comp, hk]

omit [HasZeroObject C] in
private theorem weak_quotient (E : IsQuillenExact I D)
    (H : IsSchlichtingWeakEquivalence I D W)
    {A A' B B' Q Q' : C} {i : A ⟶ B} {i' : A' ⟶ B'} {q : B ⟶ Q} {q' : B' ⟶ Q'}
    {eq : i ≫ q = 0} {eq' : i' ≫ q' = 0}
    (hq : IsColimit (CokernelCofork.ofπ q eq))
    (hq' : IsColimit (CokernelCofork.ofπ q' eq'))
    {a : A ⟶ A'} {b : B ⟶ B'} {d : Q ⟶ Q'} (hi : I i) (hi' : I i')
    (hib : i ≫ b = a ≫ i') (hqd : q ≫ d = b ≫ q') (ha : W a) (hb : W b) : W d := by
  let := E.inflations_cobase_change
  let := H.two_out_of_three
  obtain ⟨M, v, iM, s⟩ := E.pushout_exists a hi
  let bM := s.desc b i' hib
  have hvb : v ≫ bM = b := s.inl_desc ..
  have hib' : iM ≫ bM = i' := s.inr_desc ..
  have hv := (H.pushouts hi).of_isPushout s ha
  have hbM : W bM := W.of_precomp v bM hv (by rwa [hvb])
  let qM := s.desc q 0 (by simpa using eq)
  have hvq : v ≫ qM = q := s.inl_desc ..
  have hiMq : iM ≫ qM = 0 := s.inr_desc ..
  have hqM : IsColimit (CokernelCofork.ofπ qM hiMq) := cokernel_after_pushout s hq
  have hd : qM ≫ d = bM ≫ q' := by
    apply s.hom_ext
    · rw [← Category.assoc, ← Category.assoc, hvq, hvb, hqd]
    · rw [← Category.assoc, ← Category.assoc, hiMq, hib', eq', zero_comp]
  exact weak_quotient_fixed_kernel E H hqM hq' (I.of_isPushout s.flip hi) hi' hib' hd hbM

/-- A span pushout in an additive category is the cokernel of the signed span map. -/
private noncomputable def pushout_is_cokernel
    {A B X P : C} {i : A ⟶ B} {j : A ⟶ X} {k : B ⟶ P} {l : X ⟶ P}
    (s : IsPushout i j k l) :
    IsColimit (CokernelCofork.ofπ (biprod.desc k l)
      (f := biprod.lift i (-j)) (by simp [biprod.lift_desc, s.w])) := by
  have hz : biprod.lift i (-j) ≫ biprod.desc k l = 0 := by simp [biprod.lift_desc, s.w]
  have hc {T : C} (r : B ⊞ X ⟶ T) (hr : biprod.lift i (-j) ≫ r = 0) :
      i ≫ biprod.inl ≫ r = j ≫ biprod.inr ≫ r := by
    have he : biprod.lift i (-j) = i ≫ biprod.inl - j ≫ biprod.inr := by
      apply biprod.hom_ext <;> simp [Preadditive.sub_comp]
    rwa [he, Preadditive.sub_comp, Category.assoc, Category.assoc, sub_eq_zero] at hr
  refine CokernelCofork.IsColimit.ofπ (biprod.desc k l) hz
    (fun r hr => s.desc (biprod.inl ≫ r) (biprod.inr ≫ r) (hc r hr)) ?_ ?_
  · intro T r hr
    apply biprod.hom_ext' <;> simp
  · intro T r hr m hm
    apply s.hom_ext
    · have h := congrArg (fun t => (biprod.inl : B ⟶ B ⊞ X) ≫ t) hm
      simpa using h
    · have h := congrArg (fun t => (biprod.inr : X ⟶ B ⊞ X) ≫ t) hm
      simpa using h

private theorem schlichting_gluing (E : IsQuillenExact I D)
    (H : IsSchlichtingWeakEquivalence I D W) : Gluing I W := by
  intro A B X P A' B' X' P' i j k l i' j' k' l' a b c p s t hi hi' hib hjc hkp hlp ha hb hc
  have hz : biprod.lift i (-j) ≫ biprod.desc k l = 0 := by simp [biprod.lift_desc, s.w]
  have hz' : biprod.lift i' (-j') ≫ biprod.desc k' l' = 0 := by simp [biprod.lift_desc, t.w]
  have hq : IsColimit (CokernelCofork.ofπ _ hz) := pushout_is_cokernel s
  have hq' : IsColimit (CokernelCofork.ofπ _ hz') := pushout_is_cokernel t
  have hom₁ : biprod.lift i (-j) ≫ biprod.map b c = a ≫ biprod.lift i' (-j') := by
    apply biprod.hom_ext <;> simp [hib, hjc]
  have hom₂ : biprod.desc k l ≫ p = biprod.map b c ≫ biprod.desc k' l' := by
    apply biprod.hom_ext' <;> simp [hkp, hlp]
  have hsum : W (biprod.map b c) := by
    apply weak_two_inflation_pushout E H (IsPushout.of_has_biproduct B X)
      (IsPushout.of_has_biproduct B' X')
      (inflation_from_zero E X) (inflation_from_zero E B') _ _ _ _ hb hc <;> simp
  exact weak_quotient E H hq hq' (inflation_biprod_graph E hi (-j))
    (inflation_biprod_graph E hi' (-j')) hom₁ hom₂ ha hsum

end OMA.S_mo_495082

open CategoryTheory CategoryTheory.Limits OMA.S_mo_495082

theorem OMA.solution : type_of% @OMA.S_mo_495082.main := by
  intro C _ _ _ _ I D W E H
  let := E.inflations_multiplicative
  let := E.inflations_respect_iso
  let := H.identities
  let := H.respects_iso
  let := H.two_out_of_three
  have hW : W.IsMultiplicative := by constructor
  exact ⟨E.inflations_multiplicative, I.isomorphisms_le_of_containsIdentities,
    inflation_from_zero E, E.pushout_exists, E.inflations_cobase_change,
    hW, W.isomorphisms_le_of_containsIdentities, schlichting_gluing E H⟩
