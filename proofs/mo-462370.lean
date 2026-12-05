import OMAStatements.S_mo_462370

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory OMA.S_mo_462370

namespace OMA_mo_462370_Proof

universe u v

section SemisimpleSplitting

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Given a retraction `s` of `u : A ⟶ B`, the cokernel projection `cokernel.π u` admits a
section `t : cokernel u ⟶ B` with `cokernel.π u ≫ t = 𝟙 B - s ≫ u`, `t ≫ cokernel.π u = 𝟙`,
and `t ≫ s = 0`. -/
private lemma splitEpi_cokernel_of_retraction {A B : C} (u : A ⟶ B) (s : B ⟶ A)
    (hus : u ≫ s = 𝟙 A) :
    ∃ t : cokernel u ⟶ B,
      cokernel.π u ≫ t = 𝟙 B - s ≫ u ∧
      t ≫ cokernel.π u = 𝟙 (cokernel u) ∧
      t ≫ s = 0 := by
  have hup : u ≫ (𝟙 B - s ≫ u) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hus, Category.id_comp, sub_self]
  let t : cokernel u ⟶ B := cokernel.desc u (𝟙 B - s ≫ u) hup
  have ht₁ : cokernel.π u ≫ t = 𝟙 B - s ≫ u := cokernel.π_desc _ _ _
  have ht₂ : t ≫ cokernel.π u = 𝟙 (cokernel u) := by
    apply (cancel_epi (cokernel.π u)).mp
    rw [← Category.assoc, ht₁, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      cokernel.condition, comp_zero, sub_zero, Category.comp_id]
  have ht₃ : t ≫ s = 0 := by
    apply (cancel_epi (cokernel.π u)).mp
    rw [← Category.assoc, ht₁, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      hus, Category.comp_id, sub_self, comp_zero]
  exact ⟨t, ht₁, ht₂, ht₃⟩

/-- Given a retraction `s` of `u : A ⟶ B`, `B` splits as `A ⊞ cokernel u`. -/
private noncomputable def isoBiprodOfRetraction {A B : C} (u : A ⟶ B) (s : B ⟶ A)
    (hus : u ≫ s = 𝟙 A) : B ≅ A ⊞ cokernel u := by
  let h := splitEpi_cokernel_of_retraction u s hus
  let t := h.choose
  have ht₁ : cokernel.π u ≫ t = 𝟙 B - s ≫ u := h.choose_spec.1
  have ht₂ : t ≫ cokernel.π u = 𝟙 (cokernel u) := h.choose_spec.2.1
  have ht₃ : t ≫ s = 0 := h.choose_spec.2.2
  exact
    { hom := biprod.lift s (cokernel.π u)
      inv := biprod.desc u t
      hom_inv_id := by
        rw [biprod.lift_desc, ht₁, add_sub_cancel]
      inv_hom_id := by
        ext <;> simp [hus, ht₂, ht₃] }

/-- In an abelian category, if the kernel of an epimorphism `e` admits a retraction, then `e`
admits a section. -/
private lemma exists_section_of_epi_kernel_retraction {A B : C} (e : A ⟶ B) [Epi e]
    (u : A ⟶ kernel e) (hku : kernel.ι e ≫ u = 𝟙 (kernel e)) :
    ∃ t : B ⟶ A, t ≫ e = 𝟙 B := by
  have hp : kernel.ι e ≫ (𝟙 A - u ≫ kernel.ι e) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hku, Category.id_comp, sub_self]
  let t : B ⟶ A := Abelian.epiDesc e (𝟙 A - u ≫ kernel.ι e) hp
  refine ⟨t, ?_⟩
  apply (cancel_epi e).mp
  rw [← Category.assoc, Abelian.comp_epiDesc, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, kernel.condition, comp_zero, sub_zero, Category.comp_id]

/-- Peel off the `0`-th summand of a finite biproduct indexed by `Fin (n + 1)`. -/
private noncomputable def biproductFinSuccIso [HasFiniteBiproducts C] {n : ℕ}
    (S : Fin (n + 1) → C) :
    (⨁ S) ≅ S 0 ⊞ ⨁ (fun j : Fin n => S j.succ) where
  hom := biprod.lift (biproduct.π S 0) (biproduct.lift fun j : Fin n => biproduct.π S j.succ)
  inv := biprod.desc (biproduct.ι S 0) (biproduct.desc fun j : Fin n => biproduct.ι S j.succ)
  hom_inv_id := by
    rw [biprod.lift_desc]
    apply biproduct.hom_ext'
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Preadditive.comp_add, biproduct.ι_π_self_assoc, Category.comp_id]
      have h0 : biproduct.ι S 0 ≫ biproduct.lift (fun k : Fin n => biproduct.π S k.succ) = 0 := by
        apply biproduct.hom_ext
        intro k
        simp [biproduct.ι_π_ne _ (Fin.succ_ne_zero k).symm]
      rw [← Category.assoc, h0, zero_comp, add_zero]
    · rw [Preadditive.comp_add, biproduct.ι_π_ne_assoc _ (Fin.succ_ne_zero j), zero_comp,
        zero_add, Category.comp_id]
      have hj : biproduct.ι S j.succ ≫ biproduct.lift (fun k : Fin n => biproduct.π S k.succ) =
          biproduct.ι (fun k : Fin n => S k.succ) j := by
        apply biproduct.hom_ext
        intro k
        simp only [Category.assoc, biproduct.lift_π]
        by_cases hjk : j = k
        · subst hjk
          simp
        · have hne : j.succ ≠ k.succ := fun h => hjk (Fin.succ_injective _ h)
          rw [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hjk]
      rw [← Category.assoc, hj, biproduct.ι_desc]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp
    · apply biproduct.hom_ext
      intro j
      simp [biproduct.ι_π_ne _ (Fin.succ_ne_zero j).symm]
    · apply biproduct.hom_ext'
      intro j
      simp [biproduct.ι_π_ne _ (Fin.succ_ne_zero j)]
    · apply biproduct.hom_ext'
      intro j
      apply biproduct.hom_ext
      intro k
      simp only [Category.assoc, biprod.inr_desc_assoc, biproduct.ι_desc_assoc, biprod.lift_snd,
        biproduct.lift_π, Category.id_comp, biprod.inr_snd_assoc]
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hne : j.succ ≠ k.succ := fun h => hjk (Fin.succ_injective _ h)
        rw [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hjk]

/-- Any monomorphism into a finite biproduct of simple objects admits a retraction. -/
private lemma exists_retraction_of_mono_to_biproduct_simple [HasFiniteBiproducts C] :
    ∀ (n : ℕ) (S : Fin n → C), (∀ i : Fin n, Simple (S i)) →
      ∀ {A : C} (f : A ⟶ ⨁ S) [Mono f], ∃ r : (⨁ S) ⟶ A, f ≫ r = 𝟙 A := by
  intro n
  induction n with
  | zero =>
    intro S _ A f _
    have hzero : IsZero (⨁ S) := by
      rw [IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext
      intro i
      exact Fin.elim0 i
    have hf0 : f = 0 := hzero.eq_of_tgt f 0
    have hid : 𝟙 A = 0 := by
      apply (cancel_mono f).mp
      rw [hf0, comp_zero, zero_comp]
    exact ⟨0, by rw [comp_zero, hid]⟩
  | succ n ih =>
    intro S hS A f _
    let e := biproductFinSuccIso S
    let Y := ⨁ (fun j : Fin n => S j.succ)
    let f₁ : A ⟶ S 0 ⊞ Y := f ≫ e.hom
    have : Mono f₁ := mono_comp f e.hom
    have : Simple (S 0) := hS 0
    let g : S 0 ⟶ cokernel f₁ := biprod.inl ≫ cokernel.π f₁
    by_cases hg : g = 0
    · let u : S 0 ⟶ A := Abelian.monoLift f₁ biprod.inl hg
      have hu : u ≫ f₁ = biprod.inl := Abelian.monoLift_comp f₁ biprod.inl hg
      let s : A ⟶ S 0 := f₁ ≫ biprod.fst
      have hus : u ≫ s = 𝟙 (S 0) := by
        dsimp only [s]
        rw [← Category.assoc, hu, biprod.inl_fst]
      obtain ⟨t, ht₁, ht₂, ht₃⟩ := splitEpi_cokernel_of_retraction u s hus
      have huf : u ≫ (f₁ ≫ biprod.snd) = 0 := by
        rw [← Category.assoc, hu, biprod.inl_snd]
      let f' : cokernel u ⟶ Y := cokernel.desc u (f₁ ≫ biprod.snd) huf
      have hf' : cokernel.π u ≫ f' = f₁ ≫ biprod.snd := cokernel.π_desc _ _ _
      have : Mono f' := by
        apply Preadditive.mono_of_cancel_zero
        intro T h hh
        have htf₁ : (h ≫ t) ≫ f₁ = 0 := by
          apply biprod.hom_ext
          · rw [Category.assoc, Category.assoc]
            change h ≫ t ≫ s = 0 ≫ biprod.fst
            rw [ht₃, comp_zero, zero_comp]
          · rw [Category.assoc, Category.assoc, ← hf', ← Category.assoc t, ht₂, Category.id_comp,
              hh, zero_comp]
        have ht0 : h ≫ t = 0 := (cancel_mono f₁).mp (by rw [htf₁, zero_comp])
        calc
          h = h ≫ 𝟙 (cokernel u) := (Category.comp_id h).symm
          _ = h ≫ (t ≫ cokernel.π u) := by rw [ht₂]
          _ = (h ≫ t) ≫ cokernel.π u := (Category.assoc _ _ _).symm
          _ = 0 := by rw [ht0, zero_comp]
      obtain ⟨r', hr'⟩ := ih (fun j => S j.succ) (fun j => hS j.succ) f'
      let r₁ : S 0 ⊞ Y ⟶ A := biprod.fst ≫ u + biprod.snd ≫ r' ≫ t
      refine ⟨e.hom ≫ r₁, ?_⟩
      calc
        f ≫ (e.hom ≫ r₁) = f₁ ≫ r₁ := (Category.assoc _ _ _).symm
        _ = (f₁ ≫ biprod.fst) ≫ u + (f₁ ≫ biprod.snd) ≫ (r' ≫ t) := by
          dsimp only [r₁]
          rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
        _ = s ≫ u + (cokernel.π u ≫ f') ≫ (r' ≫ t) := by rw [← hf']
        _ = s ≫ u + cokernel.π u ≫ (f' ≫ r') ≫ t := by simp only [Category.assoc]
        _ = s ≫ u + cokernel.π u ≫ t := by rw [hr', Category.id_comp]
        _ = 𝟙 A := by rw [ht₁, add_sub_cancel]
    · have : Mono g := mono_of_nonzero_from_simple hg
      have : Mono (f₁ ≫ biprod.snd) := by
        apply Preadditive.mono_of_cancel_zero
        intro T h hh
        have hdecomp : h ≫ f₁ = (h ≫ f₁ ≫ biprod.fst) ≫ biprod.inl := by
          calc
            h ≫ f₁ = (h ≫ f₁) ≫ 𝟙 (S 0 ⊞ Y) := (Category.comp_id _).symm
            _ = (h ≫ f₁) ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
              rw [biprod.total]
            _ = (h ≫ f₁ ≫ biprod.fst) ≫ biprod.inl + (h ≫ f₁ ≫ biprod.snd) ≫ biprod.inr := by
              simp only [Preadditive.comp_add, Category.assoc]
            _ = (h ≫ f₁ ≫ biprod.fst) ≫ biprod.inl := by
              rw [hh, zero_comp, add_zero]
        have hfst0 : h ≫ f₁ ≫ biprod.fst = 0 := by
          apply (cancel_mono g).mp
          calc
            (h ≫ f₁ ≫ biprod.fst) ≫ g = ((h ≫ f₁ ≫ biprod.fst) ≫ biprod.inl) ≫ cokernel.π f₁ := by
              simp only [g, Category.assoc]
            _ = (h ≫ f₁) ≫ cokernel.π f₁ := by rw [← hdecomp]
            _ = h ≫ (f₁ ≫ cokernel.π f₁) := Category.assoc _ _ _
            _ = 0 ≫ g := by rw [cokernel.condition, comp_zero, zero_comp]
        have hf₁0 : h ≫ f₁ = 0 := by rw [hdecomp, hfst0, zero_comp]
        exact (cancel_mono f₁).mp (by rw [hf₁0, zero_comp])
      obtain ⟨r', hr'⟩ := ih (fun j => S j.succ) (fun j => hS j.succ) (f₁ ≫ biprod.snd)
      refine ⟨e.hom ≫ biprod.snd ≫ r', ?_⟩
      simpa only [f₁, Category.assoc] using hr'

/-- In a semisimple abelian category, every monomorphism admits a retraction. -/
private lemma exists_retraction_of_mono (hss : IsSemisimple C) {A B : C} (f : A ⟶ B) [Mono f] :
    ∃ r : B ⟶ A, f ≫ r = 𝟙 A := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  rcases hss B with ⟨n, S, hS, ⟨e⟩⟩
  have : Mono (f ≫ e.hom) := mono_comp f e.hom
  obtain ⟨r', hr'⟩ := exists_retraction_of_mono_to_biproduct_simple n S hS (f ≫ e.hom)
  exact ⟨e.hom ≫ r', by simpa only [Category.assoc] using hr'⟩

end SemisimpleSplitting

section RigidAdditive

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C]

private lemma rightAdjointMate_zero {X Y : C} : (0 : X ⟶ Y)ᘁ = 0 := by
  simp [rightAdjointMate]

private lemma rightAdjointMate_add {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate]

private lemma rightAdjointMate_sum {ι : Type*} {X Y : C} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rightAdjointMate_zero]
  | insert a t hat ih => rw [Finset.sum_insert hat, rightAdjointMate_add, ih, Finset.sum_insert hat]

private lemma leftAdjointMate_zero {X Y : C} : (ᘁ(0 : X ⟶ Y)) = 0 := by
  simp [leftAdjointMate]

private lemma leftAdjointMate_add {X Y : C} (f g : X ⟶ Y) : (ᘁ(f + g)) = (ᘁf) + (ᘁg) := by
  simp [leftAdjointMate]

private lemma leftAdjointMate_sum {ι : Type*} {X Y : C} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (ᘁ(∑ i ∈ s, f i)) = ∑ i ∈ s, (ᘁ(f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leftAdjointMate_zero]
  | insert a t hat ih => rw [Finset.sum_insert hat, leftAdjointMate_add, ih, Finset.sum_insert hat]

private lemma isZero_rightDual_of_isZero {X : C} (hX : IsZero X) : IsZero (Xᘁ) := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  rw [← rightAdjointMate_id, hX, rightAdjointMate_zero]

private lemma isZero_leftDual_of_isZero {X : C} (hX : IsZero X) : IsZero (ᘁX) := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  rw [← leftAdjointMate_id, hX, leftAdjointMate_zero]

private noncomputable def leftDualRightDualIso (X : C) :
    @HasLeftDual.leftDual C _ _ (Xᘁ) (LeftRigidCategory.leftDual (Xᘁ)) ≅ X :=
  leftDualIso (@HasLeftDual.exact C _ _ (Xᘁ) (LeftRigidCategory.leftDual (Xᘁ)))
    (HasRightDual.exact (X := X))

private noncomputable def rightDualLeftDualIso (X : C) :
    @HasRightDual.rightDual C _ _ (ᘁX) (RightRigidCategory.rightDual (ᘁX)) ≅ X :=
  rightDualIso (@HasRightDual.exact C _ _ (ᘁX) (RightRigidCategory.rightDual (ᘁX)))
    (HasLeftDual.exact (Y := X))

private lemma isZero_of_isZero_rightDual {X : C} (hX : IsZero (Xᘁ)) : IsZero X :=
  (isZero_leftDual_of_isZero hX).of_iso (leftDualRightDualIso X).symm

private lemma isZero_of_isZero_leftDual {X : C} (hX : IsZero (ᘁX)) : IsZero X :=
  (isZero_rightDual_of_isZero hX).of_iso (rightDualLeftDualIso X).symm

private noncomputable def rightDualIsoOfIso {X Y : C} (e : X ≅ Y) : (Xᘁ) ≅ (Yᘁ) where
  hom := e.invᘁ
  inv := e.homᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]

private noncomputable def leftDualIsoOfIso {X Y : C} (e : X ≅ Y) : (ᘁX) ≅ (ᘁY) where
  hom := ᘁe.inv
  inv := ᘁe.hom
  hom_inv_id := by rw [← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id]
  inv_hom_id := by rw [← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id]

private noncomputable def rightDualBiprodIso [HasBinaryBiproducts C] (X Y : C) :
    ((X ⊞ Y)ᘁ) ≅ (Xᘁ) ⊞ (Yᘁ) where
  hom := biprod.lift (biprod.inlᘁ) (biprod.inrᘁ)
  inv := biprod.desc (biprod.fstᘁ) (biprod.sndᘁ)
  hom_inv_id := by
    rw [biprod.lift_desc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      ← rightAdjointMate_add, biprod.total, rightAdjointMate_id]
  inv_hom_id := by
    ext <;> simp [← comp_rightAdjointMate, rightAdjointMate_zero]

private noncomputable def leftDualBiprodIso [HasBinaryBiproducts C] (X Y : C) :
    (ᘁ(X ⊞ Y)) ≅ (ᘁX) ⊞ (ᘁY) where
  hom := biprod.lift (ᘁbiprod.inl) (ᘁbiprod.inr)
  inv := biprod.desc (ᘁbiprod.fst) (ᘁbiprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← comp_leftAdjointMate, ← comp_leftAdjointMate,
      ← leftAdjointMate_add, biprod.total, leftAdjointMate_id]
  inv_hom_id := by
    ext <;> simp [← comp_leftAdjointMate, leftAdjointMate_zero]

private noncomputable def rightDualBiproductIso [HasFiniteBiproducts C] {n : ℕ} (S : Fin n → C) :
    ((⨁ S)ᘁ) ≅ ⨁ (fun i : Fin n => (S i)ᘁ) where
  hom := biproduct.lift fun i => (biproduct.ι S i)ᘁ
  inv := biproduct.desc fun i => (biproduct.π S i)ᘁ
  hom_inv_id := by
    calc
      biproduct.lift (fun i => (biproduct.ι S i)ᘁ) ≫ biproduct.desc (fun i => (biproduct.π S i)ᘁ)
          = ∑ i : Fin n, (biproduct.ι S i)ᘁ ≫ (biproduct.π S i)ᘁ := by
            rw [biproduct.lift_desc]
      _ = ∑ i : Fin n, (biproduct.π S i ≫ biproduct.ι S i)ᘁ := by
            congr 1; ext i; exact (comp_rightAdjointMate (f := biproduct.π S i) (g := biproduct.ι S i)).symm
      _ = (∑ i : Fin n, biproduct.π S i ≫ biproduct.ι S i)ᘁ := (rightAdjointMate_sum _ _).symm
      _ = (𝟙 (⨁ S))ᘁ := by rw [biproduct.total]
      _ = 𝟙 ((⨁ S)ᘁ) := rightAdjointMate_id
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
    rw [← comp_rightAdjointMate]
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : i ≠ j := fun h => hij h.symm
      rw [biproduct.ι_π_ne _ hij, rightAdjointMate_zero, biproduct.ι_π_ne _ hji]

private noncomputable def leftDualBiproductIso [HasFiniteBiproducts C] {n : ℕ} (S : Fin n → C) :
    (ᘁ(⨁ S)) ≅ ⨁ (fun i : Fin n => ᘁ(S i)) where
  hom := biproduct.lift fun i => ᘁ(biproduct.ι S i)
  inv := biproduct.desc fun i => ᘁ(biproduct.π S i)
  hom_inv_id := by
    calc
      biproduct.lift (fun i => ᘁ(biproduct.ι S i)) ≫ biproduct.desc (fun i => ᘁ(biproduct.π S i))
          = ∑ i : Fin n, (ᘁ(biproduct.ι S i)) ≫ (ᘁ(biproduct.π S i)) := by
            rw [biproduct.lift_desc]
      _ = ∑ i : Fin n, (ᘁ(biproduct.π S i ≫ biproduct.ι S i)) := by
            congr 1; ext i; exact (comp_leftAdjointMate (f := biproduct.π S i) (g := biproduct.ι S i)).symm
      _ = (ᘁ(∑ i : Fin n, biproduct.π S i ≫ biproduct.ι S i)) := (leftAdjointMate_sum _ _).symm
      _ = (ᘁ(𝟙 (⨁ S))) := by rw [biproduct.total]
      _ = 𝟙 (ᘁ(⨁ S)) := leftAdjointMate_id
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
    rw [← comp_leftAdjointMate]
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : i ≠ j := fun h => hij h.symm
      rw [biproduct.ι_π_ne _ hij, leftAdjointMate_zero, biproduct.ι_π_ne _ hji]

end RigidAdditive

section SimpleDuals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C]

/-- In a semisimple rigid monoidal abelian category, the left dual of a simple object is simple. -/
private lemma simple_leftDual (hss : IsSemisimple C) (X : C) [Simple X] : Simple (ᘁX) := by
  refine ⟨fun {A} f _ => ⟨fun _ hf0 => ?_, fun hf0 => ?_⟩⟩
  · have hzero : IsZero (ᘁX) := by
      rw [IsZero.iff_id_eq_zero]
      calc
        𝟙 (ᘁX) = inv f ≫ f := (IsIso.inv_hom_id f).symm
        _ = 0 := (congrArg (inv f ≫ ·) hf0).trans comp_zero
    exact Simple.not_isZero X (isZero_of_isZero_leftDual hzero)
  · obtain ⟨s, hfs⟩ := exists_retraction_of_mono hss f
    let e : (ᘁX) ≅ A ⊞ cokernel f := isoBiprodOfRetraction f s hfs
    let eX : X ≅ (Aᘁ) ⊞ ((cokernel f)ᘁ) :=
      (rightDualLeftDualIso X).symm ≪≫ (rightDualIsoOfIso e) ≪≫ rightDualBiprodIso A (cokernel f)
    rcases (indecomposable_of_simple X).2 (Aᘁ) ((cokernel f)ᘁ) eX with hA | hB
    · exact absurd ((isZero_of_isZero_rightDual hA).eq_of_src f 0) hf0
    · have hBc : IsZero (cokernel f) := isZero_of_isZero_rightDual hB
      have : Epi f := Preadditive.epi_of_cokernel_zero (hBc.eq_of_tgt (cokernel.π f) 0)
      exact isIso_of_mono_of_epi f

/-- In a semisimple rigid monoidal abelian category, the right dual of a simple object is simple. -/
private lemma simple_rightDual (hss : IsSemisimple C) (X : C) [Simple X] : Simple (Xᘁ) := by
  refine ⟨fun {A} f _ => ⟨fun _ hf0 => ?_, fun hf0 => ?_⟩⟩
  · have hzero : IsZero (Xᘁ) := by
      rw [IsZero.iff_id_eq_zero]
      calc
        𝟙 (Xᘁ) = inv f ≫ f := (IsIso.inv_hom_id f).symm
        _ = 0 := (congrArg (inv f ≫ ·) hf0).trans comp_zero
    exact Simple.not_isZero X (isZero_of_isZero_rightDual hzero)
  · obtain ⟨s, hfs⟩ := exists_retraction_of_mono hss f
    let e : (Xᘁ) ≅ A ⊞ cokernel f := isoBiprodOfRetraction f s hfs
    let eX : X ≅ (ᘁA) ⊞ (ᘁ(cokernel f)) :=
      (leftDualRightDualIso X).symm ≪≫ (leftDualIsoOfIso e) ≪≫ leftDualBiprodIso A (cokernel f)
    rcases (indecomposable_of_simple X).2 (ᘁA) (ᘁ(cokernel f)) eX with hA | hB
    · exact absurd ((isZero_of_isZero_leftDual hA).eq_of_src f 0) hf0
    · have hBc : IsZero (cokernel f) := isZero_of_isZero_leftDual hB
      have : Epi f := Preadditive.epi_of_cokernel_zero (hBc.eq_of_tgt (cokernel.π f) 0)
      exact isIso_of_mono_of_epi f

/-- For a simple object `X`, the left dual `ᘁX` is isomorphic to the right dual `Xᘁ`. -/
private lemma simple_leftDual_iso_rightDual (hss : IsSemisimple C) (X : C) [Simple X] :
    Nonempty ((ᘁX) ≅ (Xᘁ)) := by
  have : Simple (ᘁX) := simple_leftDual hss X
  have : Simple (Xᘁ) := simple_rightDual hss X
  -- The left-dual coevaluation `η : 𝟙_ C ⟶ (ᘁX) ⊗ X` is nonzero.
  let η : 𝟙_ C ⟶ (ᘁX) ⊗ X := η_ (ᘁX) X
  have hη : η ≠ 0 := by
    intro h0
    have htri := ExactPairing.coevaluation_evaluation (ᘁX) X
    change X ◁ η ≫ (α_ X (ᘁX) X).inv ≫ ε_ (ᘁX) X ▷ X = (ρ_ X).hom ≫ (λ_ X).inv at htri
    simp only [h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at htri
    have hid : 𝟙 X = 0 := by
      calc
        𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
        _ = (ρ_ X).inv ≫ 0 ≫ (λ_ X).hom := by rw [htri]
        _ = 0 := by simp
    exact id_nonzero X hid
  -- Split the epi-mono image factorization of `η` to obtain a nonzero map `r : (ᘁX) ⊗ X ⟶ 𝟙_ C`.
  obtain ⟨s, hs⟩ := exists_retraction_of_mono hss (image.ι η)
  obtain ⟨u, hu⟩ := exists_retraction_of_mono hss (kernel.ι (factorThruImage η))
  obtain ⟨t, ht⟩ := exists_section_of_epi_kernel_retraction (factorThruImage η) u hu
  let r : (ᘁX) ⊗ X ⟶ 𝟙_ C := s ≫ t
  have hr : r ≠ 0 := by
    intro hr0
    have hid_im : 𝟙 (image η) = 0 := by
      calc
        𝟙 (image η) = 𝟙 (image η) ≫ 𝟙 (image η) := (Category.id_comp _).symm
        _ = (image.ι η ≫ s) ≫ (t ≫ factorThruImage η) := by rw [hs, ht]
        _ = image.ι η ≫ r ≫ factorThruImage η := by simp only [r, Category.assoc]
        _ = 0 := by rw [hr0, zero_comp, comp_zero]
    apply hη
    calc
      η = factorThruImage η ≫ image.ι η := (image.fac η).symm
      _ = factorThruImage η ≫ 𝟙 (image η) ≫ image.ι η := by rw [Category.id_comp]
      _ = 0 := by rw [hid_im, zero_comp, comp_zero]
  -- Apply Frobenius reciprocity `Hom((ᘁX) ⊗ X, 𝟙_ C) ≃ Hom(ᘁX, 𝟙_ C ⊗ Xᘁ)` to obtain a nonzero map.
  let φ : (ᘁX) ⟶ (Xᘁ) := (tensorRightHomEquiv (ᘁX) X (Xᘁ) (𝟙_ C) r) ≫ (λ_ (Xᘁ)).hom
  have hφ : φ ≠ 0 := by
    intro hφ0
    have htr0 : tensorRightHomEquiv (ᘁX) X (Xᘁ) (𝟙_ C) r = 0 := by
      apply (cancel_mono (λ_ (Xᘁ)).hom).mp
      simpa only [φ, zero_comp] using hφ0
    have hzero_map : tensorRightHomEquiv (ᘁX) X (Xᘁ) (𝟙_ C) (0 : (ᘁX) ⊗ X ⟶ 𝟙_ C) = 0 := by
      simp [tensorRightHomEquiv]
    exact hr ((tensorRightHomEquiv (ᘁX) X (Xᘁ) (𝟙_ C)).injective (htr0.trans hzero_map.symm))
  have : IsIso φ := isIso_of_hom_simple hφ
  exact ⟨asIso φ⟩

end SimpleDuals

end OMA_mo_462370_Proof

theorem OMA.solution : type_of% @OMA.S_mo_462370.main := by
  intro C _ _ _ _ _ hss X
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  rcases hss X with ⟨n, S, hS, ⟨e⟩⟩
  have hd : ∀ i : Fin n, Nonempty ((ᘁ(S i)) ≅ ((S i)ᘁ)) := fun i => by
    have : Simple (S i) := hS i
    exact OMA_mo_462370_Proof.simple_leftDual_iso_rightDual hss (S i)
  let d : ∀ i : Fin n, (ᘁ(S i)) ≅ ((S i)ᘁ) := fun i => Classical.choice (hd i)
  let iso : (ᘁX) ≅ (Xᘁ) :=
    (OMA_mo_462370_Proof.leftDualIsoOfIso e) ≪≫
    OMA_mo_462370_Proof.leftDualBiproductIso S ≪≫
    biproduct.mapIso d ≪≫
    (OMA_mo_462370_Proof.rightDualBiproductIso S).symm ≪≫
    (OMA_mo_462370_Proof.rightDualIsoOfIso e).symm
  exact ⟨⟨iso⟩, ⟨exactPairingCongrRight iso⟩⟩
