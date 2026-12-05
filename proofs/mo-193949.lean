import OMAStatements.S_mo_193949
import Mathlib

open scoped TensorProduct

namespace OMA.P_mo_193949

section Descent

variable {k : Type} [Field k]

private noncomputable def incl (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Algebra k C] :
    K ⊗[k] C →ₐ[k] AlgebraicClosure k ⊗[k] C :=
  Algebra.TensorProduct.map K.val (AlgHom.id k C)

private lemma incl_smul (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Algebra k C] (c : K) (x : K ⊗[k] C) :
    incl K C (c • x) = K.val c • incl K C x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul c' a =>
    simp only [TensorProduct.smul_tmul', incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      smul_eq_mul, map_mul]
  | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

private lemma incl_injective (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Algebra k C] :
    Function.Injective (incl K C) := by
  have hinj : Function.Injective (K.val.toLinearMap : K →ₗ[k] AlgebraicClosure k) :=
    Subtype.val_injective
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective K.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  have hcomp : (p.rTensor C).comp (K.val.toLinearMap.rTensor C) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hp, LinearMap.rTensor_id]
  have hr : Function.Injective (K.val.toLinearMap.rTensor C) :=
    Function.LeftInverse.injective (fun x => by
      have := LinearMap.congr_fun hcomp x
      simpa using this)
  have heq : (incl K C : K ⊗[k] C → AlgebraicClosure k ⊗[k] C) =
      (K.val.toLinearMap.rTensor C) := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a c => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [heq]
  exact hr

private lemma incl_mono {K₁ K₂ : IntermediateField k (AlgebraicClosure k)} (h : K₁ ≤ K₂)
    (C : Type) [CommRing C] [Algebra k C] :
    Set.range (incl K₁ C) ⊆ Set.range (incl K₂ C) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id k C) x, ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a c => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private lemma exists_finset_mem_range_incl {C : Type} [CommRing C] [Algebra k C]
    (z : AlgebraicClosure k ⊗[k] C) :
    ∃ S : Finset (AlgebraicClosure k),
      z ∈ Set.range (incl (IntermediateField.adjoin k (S : Set (AlgebraicClosure k))) C) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ⟨∅, 0, map_zero _⟩
  | tmul c x =>
    let hc : c ∈ IntermediateField.adjoin k (({c} : Finset (AlgebraicClosure k)) : Set (AlgebraicClosure k)) :=
      IntermediateField.subset_adjoin k _ (by simp)
    exact ⟨{c}, ⟨c, hc⟩ ⊗ₜ[k] x, rfl⟩
  | add x y hx hy =>
    obtain ⟨S₁, hx₁⟩ := hx
    obtain ⟨S₂, hy₂⟩ := hy
    have h₁ : IntermediateField.adjoin k (S₁ : Set (AlgebraicClosure k)) ≤
        IntermediateField.adjoin k ((S₁ ∪ S₂ : Finset (AlgebraicClosure k)) : Set (AlgebraicClosure k)) :=
      IntermediateField.adjoin.mono _ _ _ (by simp)
    have h₂ : IntermediateField.adjoin k (S₂ : Set (AlgebraicClosure k)) ≤
        IntermediateField.adjoin k ((S₁ ∪ S₂ : Finset (AlgebraicClosure k)) : Set (AlgebraicClosure k)) :=
      IntermediateField.adjoin.mono _ _ _ (by simp)
    obtain ⟨x', hx'⟩ := incl_mono h₁ C hx₁
    obtain ⟨y', hy'⟩ := incl_mono h₂ C hy₂
    exact ⟨S₁ ∪ S₂, x' + y', by rw [map_add, hx', hy']⟩

private lemma incl_counit (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Bialgebra k C] (x : K ⊗[k] C) :
    Coalgebra.counit (R := AlgebraicClosure k) (incl K C x) =
      K.val (Coalgebra.counit (R := K) x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero (incl K C), LinearMap.map_zero, LinearMap.map_zero, map_zero]
  | tmul c a =>
    simp only [incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.counit_tmul]
    rw [map_smul]
    rfl
  | add x y hx hy => rw [map_add (incl K C), LinearMap.map_add, LinearMap.map_add, map_add, hx, hy]

private noncomputable def sqEquiv (R : Type) [CommRing R] [Algebra k R]
    (C : Type) [CommRing C] [Algebra k C] :
    (R ⊗[k] C) ⊗[R] (R ⊗[k] C) ≃ₗ[R] R ⊗[k] (C ⊗[k] C) :=
  (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k R k R R R C C).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (TensorProduct.lid R R) (LinearEquiv.refl k (C ⊗[k] C)))

private lemma sqEquiv_tmul (R : Type) [CommRing R] [Algebra k R]
    (C : Type) [CommRing C] [Algebra k C] (r₁ r₂ : R) (a₁ a₂ : C) :
    sqEquiv R C ((r₁ ⊗ₜ[k] a₁) ⊗ₜ[R] (r₂ ⊗ₜ[k] a₂)) = (r₁ * r₂) ⊗ₜ[k] (a₁ ⊗ₜ[k] a₂) := rfl

private noncomputable def doubleMap (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Algebra k C] :
    (K ⊗[k] C) ⊗[K] (K ⊗[k] C) →ₗ[k]
      (AlgebraicClosure k ⊗[k] C) ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] C) :=
  ((sqEquiv (AlgebraicClosure k) C).symm.restrictScalars k).toLinearMap.comp
    ((K.val.toLinearMap.rTensor (C ⊗[k] C)).comp ((sqEquiv K C).restrictScalars k).toLinearMap)

private lemma doubleMap_tmul (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Algebra k C] (c₁ c₂ : K) (a₁ a₂ : C) :
    doubleMap K C ((c₁ ⊗ₜ[k] a₁) ⊗ₜ[K] (c₂ ⊗ₜ[k] a₂)) =
      (incl K C (c₁ ⊗ₜ[k] a₁)) ⊗ₜ[AlgebraicClosure k] (incl K C (c₂ ⊗ₜ[k] a₂)) := by
  apply (sqEquiv (AlgebraicClosure k) C).injective
  simp only [doubleMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply]
  rw [sqEquiv_tmul]
  simp only [incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [sqEquiv_tmul]
  simp [map_mul]

private lemma doubleMap_tmul_general (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Algebra k C] (x y : K ⊗[k] C) :
    doubleMap K C (x ⊗ₜ[K] y) = (incl K C x) ⊗ₜ[AlgebraicClosure k] (incl K C y) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.zero_tmul, LinearMap.map_zero, map_zero (incl K C), TensorProduct.zero_tmul]
  | tmul c₁ a₁ =>
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.tmul_zero, LinearMap.map_zero, map_zero (incl K C), TensorProduct.tmul_zero]
    | tmul c₂ a₂ => exact doubleMap_tmul K C c₁ c₂ a₁ a₂
    | add y₁ y₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, LinearMap.map_add, h₁, h₂, map_add (incl K C), TensorProduct.tmul_add]
  | add x₁ x₂ h₁ h₂ =>
    rw [TensorProduct.add_tmul, LinearMap.map_add, h₁, h₂, map_add (incl K C), TensorProduct.add_tmul]

private lemma doubleMap_injective (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Algebra k C] :
    Function.Injective (doubleMap K C) := by
  dsimp only [doubleMap]
  have hinj : Function.Injective (K.val.toLinearMap.rTensor (C ⊗[k] C)) := by
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective K.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hcomp : (p.rTensor (C ⊗[k] C)).comp (K.val.toLinearMap.rTensor (C ⊗[k] C)) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, hp, LinearMap.rTensor_id]
    exact Function.LeftInverse.injective (fun x => by
      have := LinearMap.congr_fun hcomp x
      simpa using this)
  exact ((sqEquiv (AlgebraicClosure k) C).symm.restrictScalars k).injective.comp
    (hinj.comp ((sqEquiv K C).restrictScalars k).injective)

private lemma doubleMap_comul (K : IntermediateField k (AlgebraicClosure k))
    (C : Type) [CommRing C] [Bialgebra k C] (x : K ⊗[k] C) :
    doubleMap K C (Coalgebra.comul (R := K) x) =
      Coalgebra.comul (R := AlgebraicClosure k) (incl K C x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero, LinearMap.map_zero, map_zero (incl K C), LinearMap.map_zero]
  | tmul c a =>
    simp only [incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.comul_tmul]
    generalize Coalgebra.comul (R := k) a = u
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero,
        TensorProduct.tmul_zero, LinearEquiv.map_zero]
    | tmul a₁ a₂ =>
      change doubleMap K C (((1 : K) ⊗ₜ[k] a₁) ⊗ₜ[K] (c ⊗ₜ[k] a₂)) =
        ((1 : AlgebraicClosure k) ⊗ₜ[k] a₁) ⊗ₜ[AlgebraicClosure k] (K.val c ⊗ₜ[k] a₂)
      rw [doubleMap_tmul]
      simp [incl]
    | add y₁ y₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, h₁, h₂,
        TensorProduct.tmul_add, LinearEquiv.map_add]
  | add x y hx hy =>
    rw [LinearMap.map_add, LinearMap.map_add, hx, hy, map_add (incl K C), LinearMap.map_add]

private lemma descend_mem {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (K : IntermediateField k (AlgebraicClosure k))
    (φ : (AlgebraicClosure k ⊗[k] A) →ₐ[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] B))
    (sA : Finset A) (hsA : Algebra.adjoin k (sA : Set A) = ⊤)
    (hgen : ∀ a ∈ sA, φ (1 ⊗ₜ[k] a) ∈ Set.range (incl K B)) :
    ∀ x : K ⊗[k] A, φ (incl K A x) ∈ Set.range (incl K B) := by
  have ha_mem : ∀ a : A, φ (1 ⊗ₜ[k] a) ∈ Set.range (incl K B) := by
    let sub : Subalgebra k A :=
      { carrier := {a : A | φ (1 ⊗ₜ[k] a) ∈ Set.range (incl K B)}
        mul_mem' := by
          intro a₁ a₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
          refine ⟨y₁ * y₂, ?_⟩
          rw [map_mul (incl K B), hy₁, hy₂, ← map_mul φ]
          congr 1
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        one_mem' := ⟨1, (incl K B).map_one.trans φ.map_one.symm⟩
        add_mem' := by
          intro a₁ a₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
          refine ⟨y₁ + y₂, ?_⟩
          rw [map_add (incl K B), hy₁, hy₂, ← map_add φ, ← TensorProduct.tmul_add]
        zero_mem' := ⟨0, by rw [TensorProduct.tmul_zero, map_zero (incl K B), map_zero φ]⟩
        algebraMap_mem' := by
          intro r
          refine ⟨algebraMap k K r ⊗ₜ[k] 1, ?_⟩
          have h1 : (1 : AlgebraicClosure k) ⊗ₜ[k] algebraMap k A r =
              algebraMap k (AlgebraicClosure k) r ⊗ₜ[k] (1 : A) := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
              TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
          rw [h1]
          have h2 : algebraMap k (AlgebraicClosure k) r ⊗ₜ[k] (1 : A) =
              algebraMap k (AlgebraicClosure k) r • (1 : AlgebraicClosure k ⊗[k] A) := by
            change algebraMap k (AlgebraicClosure k) r ⊗ₜ[k] (1 : A) =
              algebraMap k (AlgebraicClosure k) r • ((1 : AlgebraicClosure k) ⊗ₜ[k] (1 : A))
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h2, map_smul, map_one φ]
          change (K.val (algebraMap k K r) ⊗ₜ[k] (1 : B)) =
            algebraMap k (AlgebraicClosure k) r • ((1 : AlgebraicClosure k) ⊗ₜ[k] (1 : B))
          rw [AlgHom.commutes, TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
    have htop : sub = ⊤ := by
      rw [eq_top_iff, ← hsA, Algebra.adjoin_le_iff]
      exact hgen
    intro a
    have : a ∈ sub := by rw [htop]; trivial
    exact this
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero (incl K B), map_zero (incl K A), map_zero φ]⟩
  | tmul c a =>
    obtain ⟨y, hy⟩ := ha_mem a
    refine ⟨c • y, ?_⟩
    rw [incl_smul K B c y, hy]
    have hca : incl K A (c ⊗ₜ[k] a) = K.val c • ((1 : AlgebraicClosure k) ⊗ₜ[k] a) := by
      simp [incl, TensorProduct.smul_tmul']
    rw [hca, map_smul]
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨y₁, hy₁⟩ := h₁
    obtain ⟨y₂, hy₂⟩ := h₂
    exact ⟨y₁ + y₂, by rw [map_add (incl K B), hy₁, hy₂, map_add (incl K A), map_add φ]⟩

private noncomputable def buildBialgEquiv {A B : Type} [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B]
    (K : IntermediateField k (AlgebraicClosure k))
    (e : (AlgebraicClosure k ⊗[k] A) ≃ₐc[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] B))
    (he_mem : ∀ x : K ⊗[k] A, e (incl K A x) ∈ Set.range (incl K B))
    (he_symm_mem : ∀ y : K ⊗[k] B, e.symm (incl K B y) ∈ Set.range (incl K A)) :
    (K ⊗[k] A) ≃ₐc[K] (K ⊗[k] B) := by
  let f : K ⊗[k] A → K ⊗[k] B := fun x => Classical.choose (he_mem x)
  have hf : ∀ x, incl K B (f x) = e (incl K A x) := fun x => Classical.choose_spec (he_mem x)
  let g : K ⊗[k] B → K ⊗[k] A := fun y => Classical.choose (he_symm_mem y)
  have hg : ∀ y, incl K A (g y) = e.symm (incl K B y) := fun y => Classical.choose_spec (he_symm_mem y)
  have hfg : ∀ y : K ⊗[k] B, f (g y) = y := fun y =>
    incl_injective K B (by rw [hf, hg, e.apply_symm_apply])
  have hgf : ∀ x : K ⊗[k] A, g (f x) = x := fun x =>
    incl_injective K A (by rw [hg, hf, e.symm_apply_apply])
  have hf_add : ∀ x₁ x₂ : K ⊗[k] A, f (x₁ + x₂) = f x₁ + f x₂ := fun x₁ x₂ =>
    incl_injective K B (by rw [map_add (incl K B), hf, hf, hf, map_add (incl K A), map_add])
  have hf_mul : ∀ x₁ x₂ : K ⊗[k] A, f (x₁ * x₂) = f x₁ * f x₂ := fun x₁ x₂ =>
    incl_injective K B (by rw [map_mul (incl K B), hf, hf, hf, map_mul (incl K A), map_mul])
  have hf_smul : ∀ (c : K) (x : K ⊗[k] A), f (c • x) = c • f x := fun c x =>
    incl_injective K B (by rw [hf, incl_smul K A, map_smul, incl_smul K B, hf])
  let fLin : (K ⊗[k] A) →ₗ[K] (K ⊗[k] B) :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  have hf_counit : (Coalgebra.counit (R := K)).comp fLin = Coalgebra.counit (R := K) := by
    apply LinearMap.ext
    intro x
    apply Subtype.val_injective
    change K.val (Coalgebra.counit (R := K) (f x)) = K.val (Coalgebra.counit (R := K) x)
    rw [← incl_counit K B, hf, ← incl_counit K A]
    exact LinearMap.congr_fun (CoalgHomClass.counit_comp e) (incl K A x)
  have hf_comul : (TensorProduct.map fLin fLin).comp (Coalgebra.comul (R := K)) =
      (Coalgebra.comul (R := K)).comp fLin := by
    apply LinearMap.ext
    intro x
    apply doubleMap_injective K B
    change doubleMap K B (TensorProduct.map fLin fLin (Coalgebra.comul (R := K) x)) =
      doubleMap K B (Coalgebra.comul (R := K) (f x))
    rw [doubleMap_comul K B, hf]
    have hcm := LinearMap.congr_fun (CoalgHomClass.map_comp_comul e) (incl K A x)
    simp only [LinearMap.comp_apply] at hcm
    refine Eq.trans ?_ hcm
    rw [← doubleMap_comul K A]
    generalize Coalgebra.comul (R := K) x = t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
    | tmul x₁ x₂ =>
      rw [TensorProduct.map_tmul, doubleMap_tmul_general, doubleMap_tmul_general,
        TensorProduct.map_tmul]
      change (incl K B (f x₁)) ⊗ₜ[AlgebraicClosure k] (incl K B (f x₂)) =
        (e (incl K A x₁)) ⊗ₜ[AlgebraicClosure k] (e (incl K A x₂))
      rw [hf, hf]
    | add t₁ t₂ h₁ h₂ =>
      rw [LinearMap.map_add, LinearMap.map_add, h₁, h₂, LinearMap.map_add, LinearMap.map_add]
  exact
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_add' := hf_add
      map_smul' := hf_smul
      map_mul' := hf_mul
      counit_comp := hf_counit
      map_comp_comul := hf_comul }

end Descent

end OMA.P_mo_193949

open OMA.P_mo_193949 in
theorem OMA.solution : type_of% @OMA.S_mo_193949.main := by
  intro k _ A B _ _ _ _ hA hB ⟨e⟩
  classical
  let L := AlgebraicClosure k
  obtain ⟨sA, hsA⟩ := hA.out
  obtain ⟨sB, hsB⟩ := hB.out
  choose SA hSA using fun a : A => exists_finset_mem_range_incl (e (1 ⊗ₜ[k] a))
  choose SB hSB using fun b : B => exists_finset_mem_range_incl (e.symm (1 ⊗ₜ[k] b))
  let S : Finset L := sA.biUnion SA ∪ sB.biUnion SB
  let K : IntermediateField k L := IntermediateField.adjoin k (S : Set L)
  have hfin : Module.Finite k K :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have he_mem : ∀ x : K ⊗[k] A, e (incl K A x) ∈ Set.range (incl K B) :=
    descend_mem K e.toAlgEquiv.toAlgHom sA hsA fun a ha =>
      incl_mono (IntermediateField.adjoin.mono _ _ _ fun z hz => by
        simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inl ⟨a, ha, hz⟩) B (hSA a)
  have he_symm_mem : ∀ y : K ⊗[k] B, e.symm (incl K B y) ∈ Set.range (incl K A) :=
    descend_mem K e.symm.toAlgEquiv.toAlgHom sB hsB fun b hb =>
      incl_mono (IntermediateField.adjoin.mono _ _ _ fun z hz => by
        simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨b, hb, hz⟩) A (hSB b)
  exact ⟨K, hfin, ⟨buildBialgEquiv K e he_mem he_symm_mem⟩⟩
