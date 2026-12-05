import OMAStatements.S_mo_272196
import Mathlib

namespace MO272196Proof

open scoped TensorProduct
open OMA.S_mo_272196

section BaseChange

variable {R S Λ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring Λ] [Algebra R Λ]

private lemma smul_comm_R_Λ {X : Type*} [AddCommGroup X] [Module Λ X] [Module R X]
    [IsScalarTower R Λ X] (r : R) (a : Λ) (x : X) : r • a • x = a • r • x := by
  rw [← algebraMap_smul Λ r (a • x), ← algebraMap_smul Λ r x, smul_smul, smul_smul,
    Algebra.commutes]

private lemma instSMulCommClass_R_Λ (X : Type*) [AddCommGroup X] [Module Λ X] [Module R X]
    [IsScalarTower R Λ X] : SMulCommClass R Λ X :=
  ⟨smul_comm_R_Λ⟩

private lemma instSMulCommClass_Λ_R (X : Type*) [AddCommGroup X] [Module Λ X] [Module R X]
    [IsScalarTower R Λ X] : SMulCommClass Λ R X :=
  haveI := instSMulCommClass_R_Λ (R := R) (Λ := Λ) X
  SMulCommClass.symm R Λ X

private lemma baseChangeModule_tmul_smul {X : Type*} [AddCommGroup X] [Module Λ X] [Module R X]
    [IsScalarTower R Λ X] (a : Λ) (s : S) (x : X) (t : S) :
    let _ := baseChangeModule R S Λ X
    (a ⊗ₜ[R] s) • (x ⊗ₜ[R] t) = (a • x) ⊗ₜ[R] (s * t) :=
  rfl

private lemma instSMulCommClass_baseChange_R (X : Type*) [AddCommGroup X] [Module Λ X] [Module R X]
    [IsScalarTower R Λ X] :
    let _ := baseChangeModule R S Λ X
    SMulCommClass (Λ ⊗[R] S) R (X ⊗[R] S) := by
  let _ := baseChangeModule R S Λ X
  refine ⟨fun u r v => ?_⟩
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ => simp [add_smul, smul_add, hu₁, hu₂]
  | tmul a s =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ hv₁ hv₂ => simp [smul_add, hv₁, hv₂]
    | tmul x t =>
      rw [TensorProduct.smul_tmul', baseChangeModule_tmul_smul, baseChangeModule_tmul_smul,
        TensorProduct.smul_tmul', smul_comm_R_Λ]

private def rTensorBaseChange {X Y : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module R Y] [IsScalarTower R Λ Y]
    (f : X →ₗ[Λ] Y) :
    @LinearMap (Λ ⊗[R] S) (Λ ⊗[R] S) _ _ (RingHom.id _) (X ⊗[R] S) (Y ⊗[R] S) _ _
      (baseChangeModule R S Λ X) (baseChangeModule R S Λ Y) :=
  letI := baseChangeModule R S Λ X
  letI := baseChangeModule R S Λ Y
  { toFun := (f.restrictScalars R).rTensor S
    map_add' := map_add _
    map_smul' := fun u v => by
      simp only [RingHom.id_apply]
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ => rw [add_smul, map_add, hu₁, hu₂, add_smul]
      | tmul a s =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v₁ v₂ hv₁ hv₂ => rw [smul_add, map_add, hv₁, hv₂, map_add, smul_add]
        | tmul x t =>
          rw [baseChangeModule_tmul_smul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
            LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
            map_smul, baseChangeModule_tmul_smul] }

private lemma rTensorBaseChange_tmul {X Y : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module R Y] [IsScalarTower R Λ Y]
    (f : X →ₗ[Λ] Y) (x : X) (t : S) :
    rTensorBaseChange (R := R) (S := S) f (x ⊗ₜ[R] t) = f x ⊗ₜ[R] t :=
  rfl

private lemma rTensorBaseChange_surjective {X Y : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module R Y] [IsScalarTower R Λ Y]
    (f : X →ₗ[Λ] Y) (hf : Function.Surjective f) :
    Function.Surjective (rTensorBaseChange (R := R) (S := S) f) :=
  LinearMap.rTensor_surjective S hf

private def homBaseChangePure {X N : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    (f : X →ₗ[Λ] N) (s : S) :
    @LinearMap (Λ ⊗[R] S) (Λ ⊗[R] S) _ _ (RingHom.id _) (X ⊗[R] S) (N ⊗[R] S) _ _
      (baseChangeModule R S Λ X) (baseChangeModule R S Λ N) :=
  letI := baseChangeModule R S Λ X
  letI := baseChangeModule R S Λ N
  { toFun := TensorProduct.map (f.restrictScalars R) (Algebra.lmul R S s)
    map_add' := map_add _
    map_smul' := fun u v => by
      simp only [RingHom.id_apply]
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ => rw [add_smul, map_add, hu₁, hu₂, add_smul]
      | tmul a s' =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v₁ v₂ hv₁ hv₂ => rw [smul_add, map_add, hv₁, hv₂, map_add, smul_add]
        | tmul x t =>
          rw [baseChangeModule_tmul_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
            LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
            map_smul, baseChangeModule_tmul_smul]
          change (a • f x) ⊗ₜ[R] (s * (s' * t)) = (a • f x) ⊗ₜ[R] (s' * (s * t))
          rw [mul_left_comm] }

private lemma homBaseChangePure_tmul {X N : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    (f : X →ₗ[Λ] N) (s : S) (x : X) (t : S) :
    homBaseChangePure (R := R) (S := S) f s (x ⊗ₜ[R] t) = f x ⊗ₜ[R] (s * t) :=
  rfl

private def homBaseChange (X N : Type*)
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N] :
    haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
    letI := baseChangeModule R S Λ X
    letI := baseChangeModule R S Λ N
    haveI := instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) N
    ((X →ₗ[Λ] N) ⊗[R] S) →ₗ[R] ((X ⊗[R] S) →ₗ[Λ ⊗[R] S] (N ⊗[R] S)) :=
  haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
  letI := baseChangeModule R S Λ X
  letI := baseChangeModule R S Λ N
  haveI := instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) N
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun s => homBaseChangePure (R := R) (S := S) f s
          map_add' := fun s₁ s₂ => by
            apply LinearMap.ext
            intro v
            induction v using TensorProduct.induction_on with
            | zero => simp
            | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
            | tmul x t =>
              simp only [LinearMap.add_apply, homBaseChangePure_tmul, add_mul, TensorProduct.tmul_add]
          map_smul' := fun r s => by
            apply LinearMap.ext
            intro v
            induction v using TensorProduct.induction_on with
            | zero => simp
            | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
            | tmul x t =>
              simp only [RingHom.id_apply, LinearMap.smul_apply, homBaseChangePure_tmul,
                smul_mul_assoc, TensorProduct.tmul_smul] }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext
        intro s
        apply LinearMap.ext
        intro v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v₁ v₂ hv₁ hv₂ =>
          simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk] at hv₁ hv₂ ⊢
          rw [map_add, map_add, map_add, hv₁, hv₂, add_add_add_comm]
        | tmul x t =>
          simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            homBaseChangePure_tmul, TensorProduct.add_tmul]
      map_smul' := fun r f => by
        apply LinearMap.ext
        intro s
        apply LinearMap.ext
        intro v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v₁ v₂ hv₁ hv₂ =>
          simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk] at hv₁ hv₂ ⊢
          rw [map_add, map_add, smul_add, hv₁, hv₂]
        | tmul x t =>
          simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
            homBaseChangePure_tmul, TensorProduct.smul_tmul'] }

private lemma homBaseChange_tmul_tmul {X N : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    (f : X →ₗ[Λ] N) (s : S) (x : X) (t : S) :
    homBaseChange (R := R) (S := S) (Λ := Λ) X N (f ⊗ₜ[R] s) (x ⊗ₜ[R] t) =
      f x ⊗ₜ[R] (s * t) :=
  rfl

private def precompR {X Y N : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module R Y] [IsScalarTower R Λ Y]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    (u : X →ₗ[Λ] Y) :
    haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
    (Y →ₗ[Λ] N) →ₗ[R] (X →ₗ[Λ] N) :=
  haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
  { toFun := fun f => f.comp u
    map_add' := fun f₁ f₂ => by ext x; simp
    map_smul' := fun r f => by ext x; simp }

private def postcompR {X N₁ N₂ : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup N₁] [Module Λ N₁] [Module R N₁] [IsScalarTower R Λ N₁]
    [AddCommGroup N₂] [Module Λ N₂] [Module R N₂] [IsScalarTower R Λ N₂]
    (v : N₁ →ₗ[Λ] N₂) :
    haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N₁
    haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N₂
    (X →ₗ[Λ] N₁) →ₗ[R] (X →ₗ[Λ] N₂) :=
  haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N₁
  haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N₂
  { toFun := fun f => v.comp f
    map_add' := fun f₁ f₂ => by ext x; simp
    map_smul' := fun r f => by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
      rw [← algebraMap_smul Λ r (f x), ← algebraMap_smul Λ r (v (f x)), map_smul] }

private lemma homBaseChange_natural_left {X Y N : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module R Y] [IsScalarTower R Λ Y]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    (u : X →ₗ[Λ] Y)
    (z : (Y →ₗ[Λ] N) ⊗[R] S) :
    have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
    let _ := baseChangeModule R S Λ X
    let _ := baseChangeModule R S Λ Y
    let _ := baseChangeModule R S Λ N
    (homBaseChange (R := R) (S := S) (Λ := Λ) Y N z).comp
      (rTensorBaseChange (R := R) (S := S) u) =
      homBaseChange (R := R) (S := S) (Λ := Λ) X N
        ((precompR (R := R) (Λ := Λ) (N := N) u).rTensor S z) := by
  have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
  let _ := baseChangeModule R S Λ X
  let _ := baseChangeModule R S Λ Y
  let _ := baseChangeModule R S Λ N
  have := instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) N
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_comp, hz₁, hz₂]
  | tmul f s =>
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
    | tmul x t =>
      simp only [LinearMap.comp_apply, rTensorBaseChange_tmul, LinearMap.rTensor_tmul,
        homBaseChange_tmul_tmul]
      rfl

private lemma homBaseChange_natural_right {X N₁ N₂ : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup N₁] [Module Λ N₁] [Module R N₁] [IsScalarTower R Λ N₁]
    [AddCommGroup N₂] [Module Λ N₂] [Module R N₂] [IsScalarTower R Λ N₂]
    (v : N₁ →ₗ[Λ] N₂)
    (z : (X →ₗ[Λ] N₁) ⊗[R] S) :
    have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N₁
    have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N₂
    let _ := baseChangeModule R S Λ X
    let _ := baseChangeModule R S Λ N₁
    let _ := baseChangeModule R S Λ N₂
    (rTensorBaseChange (R := R) (S := S) v).comp
      (homBaseChange (R := R) (S := S) (Λ := Λ) X N₁ z) =
      homBaseChange (R := R) (S := S) (Λ := Λ) X N₂
        ((postcompR (R := R) (Λ := Λ) (X := X) v).rTensor S z) := by
  have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N₁
  have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N₂
  let _ := baseChangeModule R S Λ X
  let _ := baseChangeModule R S Λ N₁
  let _ := baseChangeModule R S Λ N₂
  have := instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) N₁
  have := instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) N₂
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.comp_add, hz₁, hz₂]
  | tmul f s =>
    apply LinearMap.ext
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    | tmul x t =>
      simp only [LinearMap.comp_apply, homBaseChange_tmul_tmul, rTensorBaseChange_tmul,
        LinearMap.rTensor_tmul]
      rfl

private def coordHom {k : ℕ} (N : Type*) [AddCommGroup N] [Module Λ N] [Module R N]
    [IsScalarTower R Λ N] (i : Fin k) :
    haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
    N →ₗ[R] ((Fin k → Λ) →ₗ[Λ] N) :=
  haveI := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
  { toFun := fun n =>
      { toFun := fun v => v i • n
        map_add' := fun v w => by simp [add_smul]
        map_smul' := fun a v => by simp [mul_smul] }
    map_add' := fun n₁ n₂ => by
      apply LinearMap.ext
      intro v
      simp [smul_add]
    map_smul' := fun r n => by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
      exact (smul_comm_R_Λ (R := R) (Λ := Λ) r (v i) n).symm }

private lemma sum_coordHom {k : ℕ} {N : Type*} [AddCommGroup N] [Module Λ N] [Module R N]
    [IsScalarTower R Λ N] (f : (Fin k → Λ) →ₗ[Λ] N) :
    (∑ i : Fin k, coordHom (R := R) (Λ := Λ) N i (f (Pi.single i 1))) = f := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply, coordHom, LinearMap.coe_mk, AddHom.coe_mk]
  have hv : v = ∑ i : Fin k, v i • (Pi.single i (1 : Λ) : Fin k → Λ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

private lemma homBaseChange_coordHom_rTensor {k : ℕ} {N : Type*} [AddCommGroup N] [Module Λ N]
    [Module R N] [IsScalarTower R Λ N] (i : Fin k) (y : N ⊗[R] S) (v : Fin k → Λ) (t : S) :
    have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
    let _ := baseChangeModule R S Λ N
    homBaseChange (R := R) (S := S) (Λ := Λ) (Fin k → Λ) N
      ((coordHom (R := R) (Λ := Λ) N i).rTensor S y) (v ⊗ₜ[R] t) =
      (v i ⊗ₜ[R] t) • y := by
  have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
  let _ := baseChangeModule R S Λ (Fin k → Λ)
  let _ := baseChangeModule R S Λ N
  have := instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) N
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => simp [map_add, smul_add, hy₁, hy₂]
  | tmul n s =>
    rw [LinearMap.rTensor_tmul, homBaseChange_tmul_tmul]
    change (v i • n) ⊗ₜ[R] (s * t) = (v i • n) ⊗ₜ[R] (t * s)
    rw [mul_comm]

private lemma homBaseChange_bijective_fin (k : ℕ) (N : Type*) [AddCommGroup N] [Module Λ N]
    [Module R N] [IsScalarTower R Λ N] :
    Function.Bijective (homBaseChange (R := R) (S := S) (Λ := Λ) (Fin k → Λ) N) := by
  have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
  let _ := baseChangeModule R S Λ (Fin k → Λ)
  let _ := baseChangeModule R S Λ N
  have := instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) N
  let inv : (((Fin k → Λ) ⊗[R] S) →ₗ[Λ ⊗[R] S] (N ⊗[R] S)) →
      (((Fin k → Λ) →ₗ[Λ] N) ⊗[R] S) :=
    fun φ => ∑ i : Fin k, (coordHom (R := R) (Λ := Λ) N i).rTensor S (φ (Pi.single i 1 ⊗ₜ[R] 1))
  refine ⟨Function.LeftInverse.injective (g := inv) ?_,
    Function.RightInverse.surjective (g := inv) ?_⟩
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [inv]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [inv, map_add, LinearMap.add_apply, Finset.sum_add_distrib] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂]
    | tmul f s =>
      simp only [inv, homBaseChange_tmul_tmul, mul_one, LinearMap.rTensor_tmul,
        ← TensorProduct.sum_tmul, sum_coordHom]
  · intro φ
    apply LinearMap.ext
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    | tmul v t =>
      simp only [inv, map_sum, LinearMap.sum_apply]
      have hterm : ∀ i : Fin k,
          homBaseChange (R := R) (S := S) (Λ := Λ) (Fin k → Λ) N
            ((coordHom (R := R) (Λ := Λ) N i).rTensor S
              (φ (Pi.single i (1 : Λ) ⊗ₜ[R] (1 : S)))) (v ⊗ₜ[R] t) =
            φ ((v i • (Pi.single i (1 : Λ) : Fin k → Λ)) ⊗ₜ[R] t) := fun i => by
        rw [homBaseChange_coordHom_rTensor, ← map_smul, baseChangeModule_tmul_smul, mul_one]
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, ← TensorProduct.sum_tmul]
      congr 2
      ext j
      simp [Finset.sum_apply, Pi.single_apply]

private lemma precompR_injective {X Y N : Type*}
    [AddCommGroup X] [Module Λ X] [Module R X] [IsScalarTower R Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module R Y] [IsScalarTower R Λ Y]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    {π : X →ₗ[Λ] Y} (hπ : Function.Surjective π) :
    Function.Injective (precompR (R := R) (Λ := Λ) (N := N) π) := by
  intro f₁ f₂ hf
  ext y
  obtain ⟨x, rfl⟩ := hπ y
  exact DFunLike.congr_fun hf x

private lemma precompR_exact {F₁ F₀ M N : Type*}
    [AddCommGroup F₁] [Module Λ F₁] [Module R F₁] [IsScalarTower R Λ F₁]
    [AddCommGroup F₀] [Module Λ F₀] [Module R F₀] [IsScalarTower R Λ F₀]
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    {g : F₁ →ₗ[Λ] F₀} {π : F₀ →ₗ[Λ] M}
    (hπ : Function.Surjective π) (hEx : Function.Exact g π) :
    Function.Exact (precompR (R := R) (Λ := Λ) (N := N) π)
      (precompR (R := R) (Λ := Λ) (N := N) g) := by
  have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
  intro h
  constructor
  · intro hh
    have hle : LinearMap.ker π ≤ LinearMap.ker h := by
      intro x hx
      obtain ⟨z, rfl⟩ := (hEx x).mp hx
      exact DFunLike.congr_fun hh z
    refine ⟨(Submodule.liftQ (LinearMap.ker π) h hle).comp
      (LinearMap.quotKerEquivOfSurjective π hπ).symm.toLinearMap, ?_⟩
    ext x
    change Submodule.liftQ (LinearMap.ker π) h hle
      ((LinearMap.quotKerEquivOfSurjective π hπ).symm (π x)) = h x
    have hq : (LinearMap.quotKerEquivOfSurjective π hπ).symm (π x) =
        Submodule.Quotient.mk x :=
      (LinearMap.quotKerEquivOfSurjective π hπ).symm_apply_eq.mpr rfl
    rw [hq, Submodule.liftQ_apply]
  · rintro ⟨f, rfl⟩
    ext z
    change f (π (g z)) = 0
    rw [hEx.apply_apply_eq_zero z, map_zero]

private lemma homBaseChange_bijective_of_presentation [Module.Flat R S]
    {M N : Type*}
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    {a b : ℕ} {g : (Fin b → Λ) →ₗ[Λ] (Fin a → Λ)} {π : (Fin a → Λ) →ₗ[Λ] M}
    (hπ : Function.Surjective π) (hEx : Function.Exact g π) :
    Function.Bijective (homBaseChange (R := R) (S := S) (Λ := Λ) M N) := by
  have := instSMulCommClass_Λ_R (R := R) (Λ := Λ) N
  let _ := baseChangeModule R S Λ M
  let _ := baseChangeModule R S Λ (Fin a → Λ)
  let _ := baseChangeModule R S Λ (Fin b → Λ)
  let _ := baseChangeModule R S Λ N
  have := instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) N
  have hbij₀ := homBaseChange_bijective_fin (R := R) (S := S) (Λ := Λ) a N
  have hbij₁ := homBaseChange_bijective_fin (R := R) (S := S) (Λ := Λ) b N
  have hπ_rT_inj : Function.Injective ((precompR (R := R) (Λ := Λ) (N := N) π).rTensor S) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (precompR_injective hπ)
  have htop_exact : Function.Exact
      ((precompR (R := R) (Λ := Λ) (N := N) π).rTensor S)
      ((precompR (R := R) (Λ := Λ) (N := N) g).rTensor S) :=
    Module.Flat.rTensor_exact S (precompR_exact hπ hEx)
  have hπS_surj : Function.Surjective (rTensorBaseChange (R := R) (S := S) π) :=
    rTensorBaseChange_surjective π hπ
  have hπgS : (rTensorBaseChange (R := R) (S := S) π).comp
      (rTensorBaseChange (R := R) (S := S) g) = 0 := by
    apply LinearMap.ext
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    | tmul z t =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, rTensorBaseChange_tmul,
        hEx.apply_apply_eq_zero z, TensorProduct.zero_tmul]
  constructor
  · intro x₁ x₂ hx
    apply hπ_rT_inj
    apply hbij₀.1
    rw [← homBaseChange_natural_left π x₁, ← homBaseChange_natural_left π x₂, hx]
  · intro φ
    obtain ⟨y, hy⟩ := hbij₀.2 (φ.comp (rTensorBaseChange (R := R) (S := S) π))
    have hgy : ((precompR (R := R) (Λ := Λ) (N := N) g).rTensor S) y = 0 := by
      apply hbij₁.1
      rw [map_zero, ← homBaseChange_natural_left g y, hy, LinearMap.comp_assoc, hπgS,
        LinearMap.comp_zero]
    obtain ⟨x, hx⟩ := (htop_exact y).mp hgy
    refine ⟨x, ?_⟩
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hπS_surj w
    have hcomp : (homBaseChange (R := R) (S := S) (Λ := Λ) M N x).comp
        (rTensorBaseChange (R := R) (S := S) π) =
        φ.comp (rTensorBaseChange (R := R) (S := S) π) := by
      rw [homBaseChange_natural_left π x, hx, hy]
    exact DFunLike.congr_fun hcomp v

private lemma rTensor_surjective_reflect {P Q : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.FaithfullyFlat R S] (f : P →ₗ[R] Q)
    (hf : Function.Surjective (f.rTensor S)) : Function.Surjective f := by
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S f]
  have hcomm : f.lTensor S =
      (TensorProduct.comm R Q S).toLinearMap.comp
        ((f.rTensor S).comp (TensorProduct.comm R S P).toLinearMap) := by
    ext s p
    rfl
  rw [hcomm]
  exact (TensorProduct.comm R Q S).surjective.comp
    (hf.comp (TensorProduct.comm R S P).surjective)

end BaseChange

end MO272196Proof

theorem OMA.solution : type_of% @OMA.S_mo_272196.main := by
  intro R S Λ M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hProj
  have : IsNoetherianRing Λ := IsNoetherianRing.of_finite R Λ
  obtain ⟨a, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  have : Module.Finite Λ (LinearMap.ker π) := Module.Finite.of_fg (IsNoetherian.noetherian _)
  obtain ⟨b, g₀, hg₀⟩ := Module.Finite.exists_fin' Λ (LinearMap.ker π)
  let g : (Fin b → Λ) →ₗ[Λ] (Fin a → Λ) := (LinearMap.ker π).subtype.comp g₀
  have hEx : Function.Exact g π := by
    rw [LinearMap.exact_iff]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, g, LinearMap.comp_apply,
      Submodule.coe_subtype]
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := hg₀ ⟨x, hx⟩
      exact ⟨z, congrArg Subtype.val hz⟩
    · rintro ⟨z, rfl⟩
      exact (g₀ z).2
  have := MO272196Proof.instSMulCommClass_Λ_R (R := R) (Λ := Λ) (Fin a → Λ)
  have := MO272196Proof.instSMulCommClass_Λ_R (R := R) (Λ := Λ) M
  let _ := OMA.S_mo_272196.baseChangeModule R S Λ (Fin a → Λ)
  let _ := OMA.S_mo_272196.baseChangeModule R S Λ M
  have := MO272196Proof.instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) (Fin a → Λ)
  have := MO272196Proof.instSMulCommClass_baseChange_R (R := R) (S := S) (Λ := Λ) M
  have hbij₁ := MO272196Proof.homBaseChange_bijective_of_presentation
    (R := R) (S := S) (Λ := Λ) (N := Fin a → Λ) hπ hEx
  have hbij₂ := MO272196Proof.homBaseChange_bijective_of_presentation
    (R := R) (S := S) (Λ := Λ) (N := M) hπ hEx
  have hpostS_surj : Function.Surjective
      ((MO272196Proof.postcompR (R := R) (Λ := Λ) (X := M) π).rTensor S) := by
    intro w
    have hπS_surj := MO272196Proof.rTensorBaseChange_surjective (R := R) (S := S) π hπ
    obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property
      (MO272196Proof.rTensorBaseChange (R := R) (S := S) π)
      (MO272196Proof.homBaseChange (R := R) (S := S) (Λ := Λ) M M w) hπS_surj
    obtain ⟨u, hu⟩ := hbij₁.2 ψ
    refine ⟨u, hbij₂.1 ?_⟩
    rw [← MO272196Proof.homBaseChange_natural_right π u, hu, hψ]
  have hpost_surj : Function.Surjective
      (MO272196Proof.postcompR (R := R) (Λ := Λ) (X := M) π) :=
    MO272196Proof.rTensor_surjective_reflect (R := R) (S := S) _ hpostS_surj
  obtain ⟨s, hs⟩ := hpost_surj LinearMap.id
  exact Module.Projective.of_split s π hs
