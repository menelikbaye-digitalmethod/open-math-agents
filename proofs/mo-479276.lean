import OMAStatements.S_mo_479276

open scoped TensorProduct DirectSum

namespace OMA.P_mo_479276

open OMA.S_mo_479276

/-- Degree-`i` homogeneous submodule of `SymmetricAlgebra R M`. -/
abbrev symSub (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (i : ℕ) :
    Submodule R (SymmetricAlgebra R M) :=
  LinearMap.range (SymmetricAlgebra.ι R M : M →ₗ[R] SymmetricAlgebra R M) ^ i

instance (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    SetLike.GradedMonoid (symSub R M) :=
  Submodule.nat_power_gradedMonoid
    (LinearMap.range (SymmetricAlgebra.ι R M : M →ₗ[R] SymmetricAlgebra R M))

instance (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    GradedMonoid.GCommMonoid (fun i : ℕ => ↥(symSub R M i)) where
  mul_comm a b := Sigma.subtype_ext (add_comm a.1 b.1) (mul_comm a.2.1 b.2.1)

instance (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    DirectSum.GCommSemiring (fun i : ℕ => ↥(symSub R M i)) where

/-- Canonical degree-`1` inclusion into the direct sum of symmetric powers. -/
noncomputable def gradedIota (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    M →ₗ[R] ⨁ i : ℕ, ↥(symSub R M i) :=
  DirectSum.lof R ℕ (fun i => ↥(symSub R M i)) 1 ∘ₗ
    (SymmetricAlgebra.ι R M).codRestrict _ fun m => by
      simpa only [pow_one] using LinearMap.mem_range_self _ m

lemma gradedIota_apply (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (m : M) :
    gradedIota R M m =
      DirectSum.of (fun i : ℕ => ↥(symSub R M i)) 1
        ⟨SymmetricAlgebra.ι R M m, by simpa only [pow_one] using LinearMap.mem_range_self _ m⟩ :=
  rfl

noncomputable instance symmetricAlgebraGradedAlgebra (R M : Type) [CommRing R]
    [AddCommGroup M] [Module R M] : GradedAlgebra (symSub R M) :=
  GradedAlgebra.ofAlgHom _ (SymmetricAlgebra.lift (gradedIota R M))
    (by
      apply SymmetricAlgebra.algHom_ext
      ext m
      change (DirectSum.coeAlgHom (symSub R M))
        ((SymmetricAlgebra.lift (gradedIota R M)) (SymmetricAlgebra.ι R M m)) =
          SymmetricAlgebra.ι R M m
      rw [SymmetricAlgebra.lift_ι_apply, gradedIota_apply, DirectSum.coeAlgHom_of, Subtype.coe_mk])
    fun i x => by
      obtain ⟨x, hx⟩ := x
      dsimp only [Subtype.coe_mk, DirectSum.lof_eq_of]
      induction hx using Submodule.pow_induction_on_left' with
      | algebraMap r =>
        rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
      | add x y i hx hy ihx ihy =>
        rw [map_add, ihx, ihy, ← map_add]; rfl
      | mem_mul m hm i x hx ih =>
        obtain ⟨_, rfl⟩ := hm
        rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply, gradedIota_apply, DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

/-- Functorial map on `SymPow R M k` induced by a linear map `f : M →ₗ[R] N`. -/
noncomputable def symPowMap {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (k : ℕ) : SymPow R M k →ₗ[R] SymPow R N k where
  toFun x := ⟨SymmetricAlgebra.lift (SymmetricAlgebra.ι R N ∘ₗ f) x.1, by
    rcases x with ⟨y, hy⟩
    dsimp
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [pow_zero, AlgHom.commutes]
      exact Submodule.algebraMap_mem r
    | add a b i ha hb iha ihb =>
      rw [map_add]
      exact Submodule.add_mem _ iha ihb
    | mem_mul m hm i a ha iha =>
      obtain ⟨z, rfl⟩ := hm
      rw [map_mul, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ (f z)) iha⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

lemma symPowMap_comp {R M N P : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (k : ℕ) :
    (symPowMap g k).comp (symPowMap f k) = symPowMap (g.comp f) k := by
  ext x
  have h : (SymmetricAlgebra.lift (SymmetricAlgebra.ι R P ∘ₗ g)).comp
      (SymmetricAlgebra.lift (SymmetricAlgebra.ι R N ∘ₗ f)) =
      SymmetricAlgebra.lift (SymmetricAlgebra.ι R P ∘ₗ (g.comp f)) := by
    apply SymmetricAlgebra.algHom_ext
    ext m
    simp
  exact congrArg (fun F : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R P => F x.1) h

lemma symPowMap_id {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) :
    symPowMap (LinearMap.id : M →ₗ[R] M) k = LinearMap.id := by
  ext x
  have h : SymmetricAlgebra.lift (SymmetricAlgebra.ι R M ∘ₗ LinearMap.id) =
      AlgHom.id R (SymmetricAlgebra R M) := by
    apply SymmetricAlgebra.algHom_ext
    ext m
    simp
  exact congrArg (fun F : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M => F x.1) h

/-- Linear equivalence on `SymPow R _ k` induced by a linear equivalence `M ≃ₗ[R] N`. -/
noncomputable def symPowEquiv {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (k : ℕ) : SymPow R M k ≃ₗ[R] SymPow R N k :=
  LinearEquiv.ofLinearMap (symPowMap e.toLinearMap k) (symPowMap e.symm.toLinearMap k)
    (by rw [symPowMap_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, symPowMap_id])
    (by rw [symPowMap_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, symPowMap_id])

lemma k0_of_eq_of_equiv (R : Type) [CommRing R] (M N : ProjMod R) (e : M ≃ₗ[R] N) :
    K0.of R M = K0.of R N :=
  congrArg Algebra.GrothendieckAddGroup.of (Quotient.sound ⟨e⟩)

lemma symPowClass_eq_of_equiv (R : Type) [CommRing R] (M N : ProjMod R) (e : M ≃ₗ[R] N) (k : ℕ) :
    symPowClass R M k = symPowClass R N k :=
  k0_of_eq_of_equiv R (ProjMod.of R (SymPow R M k)) (ProjMod.of R (SymPow R N k))
    (symPowEquiv e k)

/-- `SymPow R M 0 ≃ₗ[R] R`. -/
noncomputable def symPowZeroEquiv (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    SymPow R M 0 ≃ₗ[R] R where
  toFun x := SymmetricAlgebra.algebraMapInv x.1
  invFun r := ⟨algebraMap R (SymmetricAlgebra R M) r, by
    rw [pow_zero]
    exact Submodule.algebraMap_mem r⟩
  map_add' x y := map_add _ x.1 y.1
  map_smul' r x := map_smul _ r x.1
  left_inv x := by
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp (by simpa only [pow_zero] using x.2)
    apply Subtype.ext
    dsimp only
    rw [← hr, SymmetricAlgebra.algebraMap_leftInverse M r]
  right_inv r := SymmetricAlgebra.algebraMap_leftInverse M r

/-- `SymPow R PUnit (k + 1) ≃ₗ[R] PUnit`. -/
noncomputable def symPowPUnitSuccEquiv (R : Type) [CommRing R] (k : ℕ) :
    SymPow R PUnit (k + 1) ≃ₗ[R] PUnit :=
  have hsub : Subsingleton (SymPow R PUnit (k + 1)) := by
    have hrange : LinearMap.range (SymmetricAlgebra.ι R PUnit : PUnit →ₗ[R] _) = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨⟩, rfl⟩
      have hz : (0 : PUnit) = ⟨⟩ := rfl
      rw [← hz, map_zero]
      exact Submodule.zero_mem _
    have hpow : symSub R PUnit (k + 1) = ⊥ := by
      rw [symSub, hrange, pow_succ, Submodule.mul_bot]
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx : x.1 = 0 := by simpa [hpow] using x.2
    have hy : y.1 = 0 := by simpa [hpow] using y.2
    rw [hx, hy]
  { toFun := fun _ => ⟨⟩
    invFun := fun _ => 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun x => Subsingleton.elim 0 x
    right_inv := fun ⟨⟩ => rfl }

noncomputable def expToFun (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] :
    SymmetricAlgebra R (A × C) →ₐ[R] SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C :=
  let incL : SymmetricAlgebra R A →ₐ[R] SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C :=
    Algebra.TensorProduct.includeLeft
  let incR : SymmetricAlgebra R C →ₐ[R] SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C :=
    Algebra.TensorProduct.includeRight
  SymmetricAlgebra.lift (LinearMap.coprod
    (incL.toLinearMap ∘ₗ SymmetricAlgebra.ι R A)
    (incR.toLinearMap ∘ₗ SymmetricAlgebra.ι R C))

noncomputable def expInvFun (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] :
    SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C →ₐ[R] SymmetricAlgebra R (A × C) :=
  Algebra.TensorProduct.lift
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι R (A × C) ∘ₗ LinearMap.inl R A C))
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι R (A × C) ∘ₗ LinearMap.inr R A C))
    fun _ _ => Commute.all _ _

/-- Exponential algebra isomorphism `S(A × C) ≃ₐ[R] S(A) ⊗[R] S(C)`. -/
noncomputable def expEquiv (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] :
    SymmetricAlgebra R (A × C) ≃ₐ[R] SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C :=
  AlgEquiv.ofAlgHom (expToFun R A C) (expInvFun R A C)
    (by
      have ha : (expToFun R A C).comp
          (SymmetricAlgebra.lift (SymmetricAlgebra.ι R (A × C) ∘ₗ LinearMap.inl R A C)) =
          (Algebra.TensorProduct.includeLeft :
            SymmetricAlgebra R A →ₐ[R] SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C) := by
        apply SymmetricAlgebra.algHom_ext
        ext u
        simp [expToFun]
      have hc : (expToFun R A C).comp
          (SymmetricAlgebra.lift (SymmetricAlgebra.ι R (A × C) ∘ₗ LinearMap.inr R A C)) =
          (Algebra.TensorProduct.includeRight :
            SymmetricAlgebra R C →ₐ[R] SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C) := by
        apply SymmetricAlgebra.algHom_ext
        ext v
        simp [expToFun]
      apply Algebra.TensorProduct.ext'
      intro a c
      change expToFun R A C (expInvFun R A C (a ⊗ₜ[R] c)) = a ⊗ₜ[R] c
      dsimp only [expInvFun]
      rw [Algebra.TensorProduct.lift_tmul, map_mul]
      have ha_a := AlgHom.congr_fun ha a
      have hc_c := AlgHom.congr_fun hc c
      dsimp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply] at ha_a hc_c
      rw [ha_a, hc_c, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      rintro ⟨a, c⟩
      change expInvFun R A C (expToFun R A C (SymmetricAlgebra.ι R (A × C) (a, c))) =
        SymmetricAlgebra.ι R (A × C) (a, c)
      dsimp only [expToFun, expInvFun]
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.coprod_apply]
      have hsplit : (a, c) = LinearMap.inl R A C a + LinearMap.inr R A C c := by
        ext <;> simp
      dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
      rw [map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      simp only [map_one, mul_one, one_mul, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
      rw [← map_add, ← hsplit])

lemma expEquiv_mem_span (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    (k : ℕ) (x : SymmetricAlgebra R (A × C)) (hx : x ∈ symSub R (A × C) k) :
    expEquiv R A C x ∈ Submodule.span R
      {t : SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C |
        ∃ i j : ℕ, i + j = k ∧ ∃ u ∈ symSub R A i, ∃ v ∈ symSub R C j, t = u ⊗ₜ[R] v} := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one (A := SymmetricAlgebra R A), TensorProduct.smul_tmul,
      TensorProduct.tmul_smul]
    refine Submodule.smul_mem _ r (Submodule.subset_span ?_)
    exact ⟨0, 0, rfl,
      1, by rw [symSub, pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩,
      1, by rw [symSub, pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩, rfl⟩
  | add a b i ha hb iha ihb =>
    rw [map_add]
    exact Submodule.add_mem _ iha ihb
  | mem_mul m hm i a ha iha =>
    obtain ⟨⟨u₀, v₀⟩, rfl⟩ := hm
    rw [map_mul]
    have hm_exp : expEquiv R A C (SymmetricAlgebra.ι R (A × C) (u₀, v₀)) =
        SymmetricAlgebra.ι R A u₀ ⊗ₜ[R] 1 + 1 ⊗ₜ[R] SymmetricAlgebra.ι R C v₀ := by
      change (SymmetricAlgebra.lift _) (SymmetricAlgebra.ι R (A × C) (u₀, v₀)) = _
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.coprod_apply]
      rfl
    rw [hm_exp]
    have hmul_mem : ∀ z ∈ Submodule.span R
        {t : SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C |
          ∃ p q : ℕ, p + q = i ∧ ∃ u ∈ symSub R A p, ∃ v ∈ symSub R C q, t = u ⊗ₜ[R] v},
        (SymmetricAlgebra.ι R A u₀ ⊗ₜ[R] 1 + 1 ⊗ₜ[R] SymmetricAlgebra.ι R C v₀) * z ∈
          Submodule.span R {t : SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C |
            ∃ p q : ℕ, p + q = i + 1 ∧ ∃ u ∈ symSub R A p, ∃ v ∈ symSub R C q, t = u ⊗ₜ[R] v} := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem t ht =>
        rcases ht with ⟨p, q, hpq, u, hu, v, hv, rfl⟩
        rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
        · refine ⟨p + 1, q, by omega, SymmetricAlgebra.ι R A u₀ * u, ?_, v, hv, rfl⟩
          rw [symSub, pow_succ']
          exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ u₀) hu
        · refine ⟨p, q + 1, by omega, u, hu, SymmetricAlgebra.ι R C v₀ * v, ?_, rfl⟩
          rw [symSub, pow_succ']
          exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v₀) hv
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
    exact hmul_mem (expEquiv R A C a) iha

lemma expEquiv_symm_tmul_mem (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    (i j : ℕ) (u : SymPow R A i) (v : SymPow R C j) :
    (expEquiv R A C).symm (u.1 ⊗ₜ[R] v.1) ∈ symSub R (A × C) (i + j) := by
  dsimp only [expEquiv]
  change Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _) (u.1 ⊗ₜ[R] v.1) ∈
    symSub R (A × C) (i + j)
  rw [Algebra.TensorProduct.lift_tmul, symSub, pow_add]
  have hu : (SymmetricAlgebra.lift (SymmetricAlgebra.ι R (A × C) ∘ₗ LinearMap.inl R A C)) u.1 ∈
      symSub R (A × C) i := (symPowMap (LinearMap.inl R A C) i u).2
  have hv : (SymmetricAlgebra.lift (SymmetricAlgebra.ι R (A × C) ∘ₗ LinearMap.inr R A C)) v.1 ∈
      symSub R (A × C) j := (symPowMap (LinearMap.inr R A C) j v).2
  exact Submodule.mul_mem_mul hu hv

/-- Grading equivalence on `S(A) ⊗[R] S(C)`. -/
noncomputable def gradEquiv (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] :
    SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C ≃ₗ[R]
      ⨁ p : ℕ × ℕ, SymPow R A p.1 ⊗[R] SymPow R C p.2 :=
  (TensorProduct.congr (DirectSum.decomposeAlgEquiv (symSub R A)).toLinearEquiv
      (DirectSum.decomposeAlgEquiv (symSub R C)).toLinearEquiv).trans
    (TensorProduct.directSum R R (fun i => SymPow R A i) (fun j => SymPow R C j))

lemma gradEquiv_tmul_mem (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    (i j : ℕ) (u : SymmetricAlgebra R A) (hu : u ∈ symSub R A i)
    (v : SymmetricAlgebra R C) (hv : v ∈ symSub R C j) :
    gradEquiv R A C (u ⊗ₜ[R] v) =
      DirectSum.lof R (ℕ × ℕ) (fun p => SymPow R A p.1 ⊗[R] SymPow R C p.2) (i, j)
        (⟨u, hu⟩ ⊗ₜ[R] ⟨v, hv⟩) := by
  dsimp [gradEquiv]
  rw [DirectSum.decompose_of_mem _ hu, DirectSum.decompose_of_mem _ hv]
  exact TensorProduct.directSum_lof_tmul_lof (M₁ := fun i => SymPow R A i)
    (M₂ := fun j => SymPow R C j) R R i ⟨u, hu⟩ j ⟨v, hv⟩

lemma totalEquiv_apply_ne (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    (k : ℕ) (x : SymmetricAlgebra R (A × C)) (hx : x ∈ symSub R (A × C) k)
    (p : ℕ × ℕ) (hp : p.1 + p.2 ≠ k) :
    (gradEquiv R A C (expEquiv R A C x)) p = 0 := by
  have h_ind : ∀ z ∈ Submodule.span R
      {t : SymmetricAlgebra R A ⊗[R] SymmetricAlgebra R C |
        ∃ i j : ℕ, i + j = k ∧ ∃ u ∈ symSub R A i, ∃ v ∈ symSub R C j, t = u ⊗ₜ[R] v},
      (gradEquiv R A C z) p = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem t ht =>
      rcases ht with ⟨i, j, hij, u, hu, v, hv, rfl⟩
      rw [gradEquiv_tmul_mem R A C i j u hu v hv, DirectSum.lof_eq_of]
      have hne : (i, j) ≠ p := fun h => hp (by rw [← h]; exact hij)
      rw [DirectSum.of_apply, dif_neg hne]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => rw [map_smul, DirectSum.smul_apply, ha, smul_zero]
  exact h_ind (expEquiv R A C x) (expEquiv_mem_span R A C k x hx)

/-- Cast `SymPow R C i` along `i = j`. -/
noncomputable def symPowCast (R C : Type) [CommRing R] [AddCommGroup C] [Module R C]
    {i j : ℕ} (h : i = j) : SymPow R C i ≃ₗ[R] SymPow R C j := by
  subst h
  exact LinearEquiv.refl R _

@[simp]
lemma symPowCast_apply_val (R C : Type) [CommRing R] [AddCommGroup C] [Module R C]
    {i j : ℕ} (h : i = j) (v : SymPow R C i) :
    (symPowCast R C h v).1 = v.1 := by
  subst h
  rfl

noncomputable def symPowProdProj (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] (k : ℕ) :
    (⨁ p : ℕ × ℕ, SymPow R A p.1 ⊗[R] SymPow R C p.2) →ₗ[R]
      ⨁ i : Fin (k + 1), SymPow R A i.1 ⊗[R] SymPow R C (k - i.1) :=
  DirectSum.toModule R (ℕ × ℕ)
    (⨁ i : Fin (k + 1), SymPow R A i.1 ⊗[R] SymPow R C (k - i.1)) fun p =>
    if h : p.1 + p.2 = k then
      DirectSum.lof R (Fin (k + 1)) (fun i => SymPow R A i.1 ⊗[R] SymPow R C (k - i.1))
        ⟨p.1, Nat.lt_succ_of_le (Nat.le.intro h)⟩ ∘ₗ
      TensorProduct.map LinearMap.id (symPowCast R C (Nat.eq_sub_of_add_eq' h)).toLinearMap
    else 0

noncomputable def symPowProdInv (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] (k : ℕ) :
    (⨁ i : Fin (k + 1), SymPow R A i.1 ⊗[R] SymPow R C (k - i.1)) →ₗ[R] SymPow R (A × C) k :=
  DirectSum.toModule R (Fin (k + 1)) (SymPow R (A × C) k) fun i =>
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v => ⟨(expEquiv R A C).symm (u.1 ⊗ₜ[R] v.1), by
              have hk : i.1 + (k - i.1) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
              simpa [hk] using expEquiv_symm_tmul_mem R A C i.1 (k - i.1) u v⟩
            map_add' := fun v₁ v₂ => Subtype.ext (by
              simp only [Submodule.coe_add, TensorProduct.tmul_add, map_add])
            map_smul' := fun r v => Subtype.ext (by
              simp only [Submodule.coe_smul, RingHom.id_apply, TensorProduct.tmul_smul, map_smul]) }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
          rw [LinearMap.add_apply]
          apply Subtype.ext
          change (expEquiv R A C).symm ((u₁.1 + u₂.1) ⊗ₜ[R] v.1) =
            (expEquiv R A C).symm (u₁.1 ⊗ₜ[R] v.1) + (expEquiv R A C).symm (u₂.1 ⊗ₜ[R] v.1)
          rw [TensorProduct.add_tmul, map_add]
        map_smul' := fun r u => LinearMap.ext fun v => by
          rw [RingHom.id_apply, LinearMap.smul_apply]
          apply Subtype.ext
          change (expEquiv R A C).symm ((r • u.1) ⊗ₜ[R] v.1) =
            r • (expEquiv R A C).symm (u.1 ⊗ₜ[R] v.1)
          rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul] }

lemma symPowProdInv_lof_tmul (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] (k : ℕ)
    (i : Fin (k + 1)) (u : SymPow R A i.1) (v : SymPow R C (k - i.1)) :
    (symPowProdInv R A C k
      (DirectSum.lof R (Fin (k + 1)) (fun j => SymPow R A j.1 ⊗[R] SymPow R C (k - j.1))
        i (u ⊗ₜ[R] v))).1 = (expEquiv R A C).symm (u.1 ⊗ₜ[R] v.1) := by
  dsimp only [symPowProdInv]
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

lemma symPowProd_right_step (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] (k : ℕ)
    (p : ℕ × ℕ) (hp : p.1 + p.2 = k) (t : SymPow R A p.1 ⊗[R] SymPow R C p.2) :
    gradEquiv R A C (expEquiv R A C (symPowProdInv R A C k (symPowProdProj R A C k
      (DirectSum.of (fun q : ℕ × ℕ => SymPow R A q.1 ⊗[R] SymPow R C q.2) p t))).1) =
      DirectSum.of (fun q : ℕ × ℕ => SymPow R A q.1 ⊗[R] SymPow R C q.2) p t := by
  dsimp only [symPowProdProj]
  rw [← DirectSum.lof_eq_of R (ℕ × ℕ) (fun q : ℕ × ℕ => SymPow R A q.1 ⊗[R] SymPow R C q.2) p t,
    DirectSum.toModule_lof, dif_pos hp, LinearMap.comp_apply]
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero, ZeroMemClass.coe_zero, map_zero, map_zero, map_zero]
  | tmul u v =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, symPowProdInv_lof_tmul,
      AlgEquiv.apply_symm_apply, gradEquiv_tmul_mem R A C p.1 p.2 u.1 u.2 _ (by
        rw [symPowCast_apply_val]; exact v.2)]
    congr 1
    apply congrArg (u ⊗ₜ[R] ·)
    apply Subtype.ext
    rw [symPowCast_apply_val]
  | add t₁ t₂ ht₁ ht₂ =>
    rw [map_add, map_add, map_add, Submodule.coe_add, map_add, map_add, ht₁, ht₂, map_add]

/-- Binomial decomposition `Sym^k (A × C) ≃ₗ[R] ⨁ i : Fin (k + 1), Sym^i A ⊗ Sym^{k - i} C`. -/
noncomputable def symPowProdEquiv (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] (k : ℕ) :
    SymPow R (A × C) k ≃ₗ[R]
      ⨁ i : Fin (k + 1), SymPow R A i.1 ⊗[R] SymPow R C (k - i.1) := by
  let toFun : SymPow R (A × C) k →ₗ[R]
      ⨁ i : Fin (k + 1), SymPow R A i.1 ⊗[R] SymPow R C (k - i.1) :=
    (symPowProdProj R A C k).comp
      (((expEquiv R A C).toLinearEquiv.trans (gradEquiv R A C)).toLinearMap.comp
        (symSub R (A × C) k).subtype)
  refine LinearEquiv.ofLinearMap toFun (symPowProdInv R A C k) ?_ ?_
  · apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro u v
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, toFun]
    have hinv : (symPowProdInv R A C k
        ((DirectSum.lof R (Fin (k + 1)) (fun j => SymPow R A j.1 ⊗[R] SymPow R C (k - j.1)) i)
          (u ⊗ₜ[R] v))).1 = (expEquiv R A C).symm (u.1 ⊗ₜ[R] v.1) :=
      symPowProdInv_lof_tmul R A C k i u v
    change symPowProdProj R A C k (gradEquiv R A C (expEquiv R A C
      ((symPowProdInv R A C k
        ((DirectSum.lof R (Fin (k + 1)) (fun j => SymPow R A j.1 ⊗[R] SymPow R C (k - j.1)) i)
          (u ⊗ₜ[R] v))).1))) = _
    rw [hinv, AlgEquiv.apply_symm_apply, gradEquiv_tmul_mem R A C i.1 (k - i.1) u.1 u.2 v.1 v.2]
    dsimp only [symPowProdProj]
    rw [DirectSum.toModule_lof]
    have hi : i.1 + (k - i.1) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
    rw [dif_pos hi, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe]
    have hv_eq : symPowCast R C (Nat.eq_sub_of_add_eq' hi) ⟨v.1, v.2⟩ = v := by
      apply Subtype.ext
      rw [symPowCast_apply_val]
    rw [hv_eq]
  · ext x
    classical
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, toFun]
    apply (expEquiv R A C).injective
    apply (gradEquiv R A C).injective
    let z := gradEquiv R A C (expEquiv R A C x.1)
    have hx_supp : ∀ p ∈ z.support, p.1 + p.2 = k := by
      intro p hp
      by_contra hne
      exact (DFinsupp.mem_support_iff.mp hp) (totalEquiv_apply_ne R A C k x.1 x.2 p hne)
    have hsum : z = ∑ p ∈ z.support,
        DirectSum.of (fun p : ℕ × ℕ => SymPow R A p.1 ⊗[R] SymPow R C p.2) p (z p) :=
      (DirectSum.sum_support_of z).symm
    change gradEquiv R A C (expEquiv R A C (symPowProdInv R A C k (symPowProdProj R A C k z)).1) = z
    conv_rhs => rw [hsum]
    conv_lhs => rw [hsum]
    rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun p hp => symPowProd_right_step R A C k p (hx_supp p hp) (z p)

lemma k0_directSum_fin (R : Type) [CommRing R] :
    ∀ (m : ℕ) (F : Fin m → Type)
      [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
      [∀ i, Module.Finite R (F i)] [∀ i, Module.Projective R (F i)],
      ∃ M : ProjMod R, Nonempty (M ≃ₗ[R] ⨁ i : Fin m, F i) ∧
        K0.of R M = ∑ i : Fin m, K0.of R (ProjMod.of R (F i)) := by
  intro m
  induction m with
  | zero =>
    intro F _ _ _ _
    have e : (⨁ i : Fin 0, F i) ≃ₗ[R] PUnit :=
      { toFun := fun _ => ⟨⟩
        invFun := fun _ => 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by
          dsimp only
          induction x using DirectSum.induction_on with
          | zero => rfl
          | of i _ => exact Fin.elim0 i
          | add _ _ hx hy => rw [← hx, ← hy, add_zero]
        right_inv := fun ⟨⟩ => rfl }
    refine ⟨ProjMod.of R PUnit, ⟨e.symm⟩, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact map_zero Algebra.GrothendieckAddGroup.of
  | succ m ih =>
    intro F _ _ _ _
    let F' : Fin m → Type := fun i => F i.castSucc
    obtain ⟨M', ⟨e'⟩, hM'eq⟩ := ih F'
    let e : (⨁ i : Fin (m + 1), F i) ≃ₗ[R] (⨁ i : Fin m, F' i) × F (Fin.last m) :=
      LinearEquiv.ofLinearMap
        (DirectSum.toModule R (Fin (m + 1)) ((⨁ i : Fin m, F' i) × F (Fin.last m))
          (Fin.lastCases (LinearMap.inr R _ _)
            fun i => (LinearMap.inl R _ _).comp (DirectSum.lof R (Fin m) (fun j => F' j) i)))
        (LinearMap.coprod
          (DirectSum.toModule R (Fin m) (⨁ i : Fin (m + 1), F i)
            fun i => DirectSum.lof R (Fin (m + 1)) (fun j => F j) i.castSucc)
          (DirectSum.lof R (Fin (m + 1)) (fun j => F j) (Fin.last m)))
        (by
          apply LinearMap.ext
          rintro ⟨x, y⟩
          have h1 : ∀ z : ⨁ i : Fin m, F' i,
              (DirectSum.toModule R (Fin (m + 1)) ((⨁ i : Fin m, F' i) × F (Fin.last m))
                (Fin.lastCases (LinearMap.inr R _ _)
                  (fun i => (LinearMap.inl R _ _).comp (DirectSum.lof R (Fin m) F' i))))
                (DirectSum.toModule R (Fin m) (⨁ i : Fin (m + 1), F i)
                  (fun i => DirectSum.lof R (Fin (m + 1)) F i.castSucc) z) = (z, 0) := by
            intro z
            induction z using DirectSum.induction_on with
            | zero => rw [map_zero, map_zero]; rfl
            | of i a =>
              rw [← DirectSum.lof_eq_of R (Fin m) F' i a, DirectSum.toModule_lof,
                DirectSum.toModule_lof, Fin.lastCases_castSucc, LinearMap.comp_apply,
                DirectSum.lof_eq_of, LinearMap.inl_apply]
            | add a b ha hb => rw [map_add, map_add, ha, hb, Prod.mk_add_mk, add_zero]
          dsimp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.id_apply]
          rw [map_add, h1 x]
          simp [DirectSum.toModule_lof])
        (by
          apply DirectSum.linearMap_ext
          intro i
          apply LinearMap.ext
          intro a
          induction i using Fin.lastCases with
          | last => simp [DirectSum.toModule_lof]
          | cast j => simp [DirectSum.toModule_lof])
    refine ⟨ProjMod.of R (M' × F (Fin.last m)),
      ⟨(e'.prodCongr (LinearEquiv.refl R (F (Fin.last m)))).trans e.symm⟩, ?_⟩
    change Algebra.GrothendieckAddGroup.of
      (Quotient.mk (isoSetoid R) M' +
       Quotient.mk (isoSetoid R) (ProjMod.of R (F (Fin.last m)))) = _
    rw [map_add]
    change K0.of R M' + K0.of R (ProjMod.of R (F (Fin.last m))) = _
    rw [hM'eq, Fin.sum_univ_castSucc]

lemma symPow_prod_class_raw (R A C : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
    [AddCommGroup C] [Module R C] [Module.Finite R C] [Module.Projective R C] (k : ℕ) :
    symPowClass R (A × C) k =
      ∑ i ∈ Finset.range (k + 1), symPowClass R A i * symPowClass R C (k - i) := by
  obtain ⟨M, ⟨eM⟩, hMeq⟩ :=
    k0_directSum_fin R (k + 1) (fun i : Fin (k + 1) => SymPow R A i.1 ⊗[R] SymPow R C (k - i.1))
  have heq1 : symPowClass R (A × C) k = K0.of R M :=
    k0_of_eq_of_equiv R (ProjMod.of R (SymPow R (A × C) k)) M
      ((symPowProdEquiv R A C k).trans eM.symm)
  rw [heq1, hMeq]
  rw [← Fin.sum_univ_eq_sum_range (fun i => symPowClass R A i * symPowClass R C (k - i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [symPowClass, K0.of]
  change Algebra.GrothendieckAddGroup.of (Quotient.mk (isoSetoid R) (ProjMod.of R (SymPow R A i.1)) *
      Quotient.mk (isoSetoid R) (ProjMod.of R (SymPow R C (k - i.1)))) = _
  have hmul : ∀ a b : IsoClass R,
      Algebra.GrothendieckAddGroup.of (a * b) =
        Algebra.GrothendieckAddGroup.of a * Algebra.GrothendieckAddGroup.of b := fun a b => by
    have glift : ∀ {H : Type 1} [AddCommGroup H] (f : IsoClass R →+ H) (m : IsoClass R),
        Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m :=
      fun f m => DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.left_inv f) m
    change Algebra.GrothendieckAddGroup.of (a * b) =
      K0.mulAddHom R (Algebra.GrothendieckAddGroup.of a) (Algebra.GrothendieckAddGroup.of b)
    have h1 : K0.mulAddHom R (Algebra.GrothendieckAddGroup.of a) = K0.mulLeftAddHom R a := by
      unfold K0.mulAddHom
      exact glift _ a
    have h2 : K0.mulLeftAddHom R a (Algebra.GrothendieckAddGroup.of b) =
        Algebra.GrothendieckAddGroup.of (a * b) := by
      unfold K0.mulLeftAddHom
      exact glift ({ toFun := fun c => Algebra.GrothendieckAddGroup.of (a * c)
                     map_zero' := by simp [Algebra.GrothendieckAddGroup.of]
                     map_add' := fun c₁ c₂ => by simp [mul_add] } : IsoClass R →+ K0 R) b
    rw [h1, h2]
  exact hmul _ _

lemma symPow_prod_class (R : Type) [CommRing R] (A C : ProjMod R) (k : ℕ) :
    symPowClass R (ProjMod.of R (A × C)) k =
      ∑ i ∈ Finset.range (k + 1), symPowClass R A i * symPowClass R C (k - i) :=
  symPow_prod_class_raw R A C k

lemma ses_split_equiv (R : Type) [CommRing R] (A B C : ProjMod R)
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g) :
    Nonempty (B ≃ₗ[R] A × C) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  let e_f : A ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hmem : ∀ b : B, b - s (g b) ∈ LinearMap.range f := fun b => by
    rw [hfg, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply g s, hs, LinearMap.id_apply, sub_self]
  let q : B →ₗ[R] LinearMap.range f :=
    { toFun := fun b => ⟨b - s (g b), hmem b⟩
      map_add' := fun b₁ b₂ => Subtype.ext (by
        change b₁ + b₂ - s (g (b₁ + b₂)) = (b₁ - s (g b₁)) + (b₂ - s (g b₂))
        rw [map_add, map_add]
        abel)
      map_smul' := fun r b => Subtype.ext (by
        simp only [SetLike.val_smul, map_smul, RingHom.id_apply, smul_sub]) }
  let p : B →ₗ[R] A := e_f.symm.toLinearMap.comp q
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.prod p g) (LinearMap.coprod f s) ?_ ?_⟩
  · apply LinearMap.ext
    rintro ⟨a, c⟩
    dsimp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply, LinearMap.id_apply]
    apply Prod.ext
    · have h1 : q (f a + s c) = e_f a := by
        apply Subtype.ext
        change f a + s c - s (g (f a + s c)) = f a
        have hgfa : g (f a) = 0 := by
          rw [← LinearMap.mem_ker, ← hfg]
          exact LinearMap.mem_range_self f a
        have hgs : g (s c) = c := LinearMap.congr_fun hs c
        rw [map_add, hgfa, hgs, zero_add, add_sub_cancel_right]
      change e_f.symm (q (f a + s c)) = a
      rw [h1, LinearEquiv.symm_apply_apply]
    · have hgfa : g (f a) = 0 := by
        rw [← LinearMap.mem_ker, ← hfg]
        exact LinearMap.mem_range_self f a
      have hgs : g (s c) = c := LinearMap.congr_fun hs c
      change g (f a + s c) = c
      rw [map_add, hgfa, hgs, zero_add]
  · ext b
    dsimp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, LinearMap.id_apply]
    have hfq : f (p b) = b - s (g b) := by
      change (e_f (e_f.symm (q b))).1 = b - s (g b)
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change f (p b) + s (g b) = b
    rw [hfq, sub_add_cancel]

/-- Total symmetric power series `σ_t(M) ∈ (PowerSeries (K0 R))ˣ`. -/
noncomputable def sigmaSeries (R : Type) [CommRing R] (M : ProjMod R) : PowerSeries (K0 R) :=
  PowerSeries.mk fun k => symPowClass R M k

lemma sigmaSeries_constantCoeff (R : Type) [CommRing R] (M : ProjMod R) :
    PowerSeries.constantCoeff (sigmaSeries R M) = 1 := by
  change symPowClass R M 0 = 1
  exact k0_of_eq_of_equiv R (ProjMod.of R (SymPow R M 0)) (ProjMod.of R R) (symPowZeroEquiv R M)

lemma sigmaSeries_isUnit (R : Type) [CommRing R] (M : ProjMod R) :
    IsUnit (sigmaSeries R M) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [sigmaSeries_constantCoeff]; exact isUnit_one)

noncomputable def sigmaUnit (R : Type) [CommRing R] (M : ProjMod R) : (PowerSeries (K0 R))ˣ :=
  (sigmaSeries_isUnit R M).unit

lemma sigmaUnit_eq_of_equiv (R : Type) [CommRing R] (M N : ProjMod R) (e : M ≃ₗ[R] N) :
    sigmaUnit R M = sigmaUnit R N := by
  apply Units.ext
  ext k
  simp only [sigmaUnit, IsUnit.unit_spec, sigmaSeries, PowerSeries.coeff_mk]
  exact symPowClass_eq_of_equiv R M N e k

noncomputable def sigmaAddHom (R : Type) [CommRing R] :
    K0 R →+ Additive (PowerSeries (K0 R))ˣ :=
  Algebra.GrothendieckAddGroup.lift
    { toFun := Quotient.lift (fun M => Additive.ofMul (sigmaUnit R M))
        fun M N ⟨e⟩ => congrArg Additive.ofMul (sigmaUnit_eq_of_equiv R M N e)
      map_zero' := by
        change Additive.ofMul (sigmaUnit R (ProjMod.of R PUnit)) = 0
        rw [← ofMul_one]
        congr 1
        apply Units.ext
        ext k
        simp only [sigmaUnit, IsUnit.unit_spec, Units.val_one, sigmaSeries, PowerSeries.coeff_mk,
          PowerSeries.coeff_one]
        cases k with
        | zero =>
          simp only [↓reduceIte]
          exact k0_of_eq_of_equiv R (ProjMod.of R (SymPow R PUnit 0)) (ProjMod.of R R)
            (symPowZeroEquiv R PUnit)
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          exact (k0_of_eq_of_equiv R (ProjMod.of R (SymPow R PUnit (k + 1))) (ProjMod.of R PUnit)
            (symPowPUnitSuccEquiv R k)).trans (map_zero Algebra.GrothendieckAddGroup.of)
      map_add' := fun a b => Quotient.inductionOn₂ a b fun A C => by
        change Additive.ofMul (sigmaUnit R (ProjMod.of R (A × C))) =
          Additive.ofMul (sigmaUnit R A) + Additive.ofMul (sigmaUnit R C)
        rw [← ofMul_mul]
        congr 1
        apply Units.ext
        ext k
        simp only [sigmaUnit, IsUnit.unit_spec, Units.val_mul]
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [sigmaSeries, PowerSeries.coeff_mk]
        exact symPow_prod_class R A C k }

end OMA.P_mo_479276

open OMA.S_mo_479276 OMA.P_mo_479276 in
theorem OMA.solution : type_of% @OMA.S_mo_479276.main := by
  intro R _
  refine ⟨?_, ?_⟩
  · intro A B C f g hf hg hfg k
    obtain ⟨e⟩ := ses_split_equiv R A B C f g hf hg hfg
    rw [symPowClass_eq_of_equiv R B (ProjMod.of R (A × C)) e k]
    exact symPow_prod_class R A C k
  · refine ⟨fun k x => PowerSeries.coeff k ((Additive.toMul (sigmaAddHom R x) :
        (PowerSeries (K0 R))ˣ) : PowerSeries (K0 R)), ?_, ?_⟩
    · intro k M
      dsimp only
      have h : sigmaAddHom R (K0.of R M) = Additive.ofMul (sigmaUnit R M) :=
        DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.left_inv _)
          (Quotient.mk (isoSetoid R) M)
      rw [h]
      simp [sigmaUnit, sigmaSeries]
    · intro k x y
      dsimp only
      rw [map_add, toMul_add, Units.val_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
