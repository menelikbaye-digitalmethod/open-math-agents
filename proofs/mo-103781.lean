import OMAStatements.S_mo_103781
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

open scoped TensorProduct
open TensorProduct LinearMap

namespace OMA.MittagLefflerDescent

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

private theorem project (x : M ⊗[R] (∀ i, N i)) (i : ι) :
    piRightHom R R M N x i = (LinearMap.proj i).lTensor M x := by
  induction x with
  | zero => simp
  | tmul m n => rfl
  | add x y hx hy => simp [hx, hy]

private theorem tensor_maps_commute {F G P Q : Type*}
    [AddCommGroup F] [AddCommGroup G] [AddCommGroup P] [AddCommGroup Q]
    [Module R F] [Module R G] [Module R P] [Module R Q]
    (f : F →ₗ[R] G) (g : P →ₗ[R] Q) (x : F ⊗[R] P) :
    g.lTensor G (f.rTensor P x) = f.rTensor Q (g.lTensor F x) := by
  simp only [← LinearMap.comp_apply, lTensor_comp_rTensor, rTensor_comp_lTensor]

private theorem free_project {J : Type*} [DecidableEq J] (x : (J →₀ R) ⊗[R] (∀ i, N i)) (i : ι) (j : J) :
    finsuppScalarLeft R (N i) J (piRightHom R R (J →₀ R) N x i) j =
      finsuppScalarLeft R (∀ i, N i) J x j i := by
  induction x with
  | zero => simp
  | tmul f n => simp
  | add x y hx hy => simp [hx, hy]

private theorem free_comparison_injective (J : Type*) [DecidableEq J] :
    Function.Injective (piRightHom R R (J →₀ R) N) := by
  intro x y h
  apply (finsuppScalarLeft R (∀ i, N i) J).injective
  ext j i
  rw [← free_project x i j, ← free_project y i j, h]

private theorem free_comparison_surjective (J : Type*) [DecidableEq J] [Finite J] :
    Function.Surjective (piRightHom R R (J →₀ R) N) := by
  intro y
  let g := (Finsupp.linearEquivFunOnFinite R (∀ i, N i) J).symm
    (fun j i ↦ finsuppScalarLeft R (N i) J (y i) j)
  refine ⟨(finsuppScalarLeft R (∀ i, N i) J).symm g, ?_⟩
  funext i
  apply (finsuppScalarLeft R (N i) J).injective
  ext j
  simp [free_project, g]

private theorem tensor_unit_injective [Module.FaithfullyFlat R S]
    (P Q : Type*) [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q] :
    Function.Injective ((TensorProduct.mk R S Q 1).lTensor P) := by
  have h : (TensorProduct.leftComm R P S Q).toLinearMap.comp
      ((TensorProduct.mk R S Q 1).lTensor P) = TensorProduct.mk R S (P ⊗[R] Q) 1 := by
    apply TensorProduct.ext'
    intro p q
    rfl
  have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) (P ⊗[R] Q)
  rw [← h] at hinj
  intro x y hxy
  apply hinj
  exact congrArg (TensorProduct.leftComm R P S Q) hxy

/-- A finite list of relations witnessing vanishing after extension of scalars can
be solved in each original coordinate and then assembled in the product. -/
private theorem product_tensor_unit_injective [Module.FaithfullyFlat R S] :
    Function.Injective ((LinearMap.pi (fun i ↦
      (TensorProduct.mk R S (N i) 1).comp (LinearMap.proj i))).lTensor M) := by
  classical
  let B (i : ι) := S ⊗[R] N i
  let unit : (∀ i, N i) →ₗ[R] (∀ i, B i) := LinearMap.pi fun i ↦
    (TensorProduct.mk R S (N i) 1).comp (LinearMap.proj i)
  change Function.Injective (unit.lTensor M)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let F := M →₀ R
  let f : F →ₗ[R] M := Finsupp.linearCombination R id
  have hf : Function.Surjective f := Finsupp.linearCombination_id_surjective R M
  obtain ⟨z, rfl⟩ := f.rTensor_surjective (∀ i, N i) hf x
  have hz : f.rTensor (∀ i, B i) (unit.lTensor F z) = 0 := by
    rw [← tensor_maps_commute, hx]
  obtain ⟨t, ht⟩ := (rTensor_exact (M := ↥(LinearMap.ker f)) (∀ i, B i)
    f.exact_subtype_ker_map hf (unit.lTensor F z)).mp hz
  obtain ⟨k, a, b, hab⟩ := TensorProduct.exists_sum_tmul_eq t
  let g : (Fin k →₀ R) →ₗ[R] F :=
    Finsupp.linearCombination R (fun j ↦ (a j : F))
  have hg : f.comp g = 0 := by
    have ha : (⇑f ∘ fun j ↦ (a j : F)) = 0 := by
      funext j
      exact (a j).property
    change f.comp (Finsupp.linearCombination R (fun j : Fin k ↦ (a j : F))) = 0
    rw [← Finsupp.linearCombination_linear_comp, ha, Finsupp.linearCombination_zero]
  let v : (Fin k →₀ R) ⊗[R] (∀ i, B i) := ∑ j, Finsupp.single j 1 ⊗ₜ[R] b j
  have hv : g.rTensor (∀ i, B i) v = unit.lTensor F z := by
    rw [← ht, hab]
    simp [v, g]
  have hlocal (i : ι) : ∃ w, g.rTensor (N i) w = piRightHom R R F N z i := by
    let q := (LinearMap.range g).mkQ
    have hgq := g.exact_map_mkQ_range
    apply (rTensor_exact (N i) hgq (Submodule.mkQ_surjective _) _).mp
    let u := TensorProduct.mk R S (N i) 1
    apply (injective_iff_map_eq_zero _).mp (tensor_unit_injective (R := R) (S := S) _ _)
    have hi : u.lTensor F (piRightHom R R F N z i) =
        g.rTensor (B i) (piRightHom R R (Fin k →₀ R) B v i) := by
      rw [project, project, ← tensor_maps_commute, hv]
      simp only [← LinearMap.lTensor_comp_apply]
      rfl
    rw [tensor_maps_commute, hi, ← LinearMap.rTensor_comp_apply,
      hgq.linearMap_comp_eq_zero, LinearMap.rTensor_zero, LinearMap.zero_apply]
  choose w hw using hlocal
  obtain ⟨y, hy⟩ := free_comparison_surjective (R := R) (N := N) (Fin k) w
  have hyz : g.rTensor (∀ i, N i) y = z := by
    apply free_comparison_injective (R := R) (N := N) M
    funext i
    rw [project, tensor_maps_commute, ← project, hy, hw]
  rw [← hyz, ← LinearMap.rTensor_comp_apply, hg, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- Tensoring with `M` over `R` on an `S`-module agrees with tensoring with
`S ⊗[R] M` over `S`. -/
private noncomputable def extendTensor (P : Type*) [AddCommGroup P]
    [Module R P] [Module S P] [IsScalarTower R S P] :
    M ⊗[R] P ≃ₗ[R] (S ⊗[R] M) ⊗[S] P :=
  TensorProduct.comm R M P ≪≫ₗ
    ((AlgebraTensorModule.cancelBaseChange R S S P M).symm ≪≫ₗ
      TensorProduct.comm S P (S ⊗[R] M)).restrictScalars R

private theorem descent [Module.FaithfullyFlat R S]
    (h : Function.Injective (piRightHom S S (S ⊗[R] M) (fun i ↦ S ⊗[R] N i))) :
    Function.Injective (piRightHom R R M N) := by
  let B (i : ι) := S ⊗[R] N i
  let M' := S ⊗[R] M
  let u (i : ι) := TensorProduct.mk R S (N i) 1
  let unit : (∀ i, N i) →ₗ[R] (∀ i, B i) := LinearMap.pi fun i ↦
    (u i).comp (LinearMap.proj i)
  let e := extendTensor (R := R) (S := S) (M := M) (∀ i, B i)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply (injective_iff_map_eq_zero _).mp
    (product_tensor_unit_injective (R := R) (S := S) (N := N) (M := M))
  change unit.lTensor M x = 0
  apply (injective_iff_map_eq_zero e.toLinearMap).mp e.injective
  apply (injective_iff_map_eq_zero _).mp h
  change piRightHom S S M' B (e (unit.lTensor M x)) = 0
  funext i
  let ei := extendTensor (R := R) (S := S) (M := M) (B i)
  have hcomm : (((LinearMap.proj i).comp (piRightHom S S M' B)).restrictScalars R).comp
        (e.toLinearMap.comp (unit.lTensor M)) =
      (ei.toLinearMap.comp ((u i).lTensor M)).comp
        ((LinearMap.proj i).comp (piRightHom R R M N)) := by
    apply TensorProduct.ext'
    intro m n
    rfl
  have he := LinearMap.congr_fun hcomm x
  change piRightHom S S M' B (e (unit.lTensor M x)) i =
    ei ((u i).lTensor M (piRightHom R R M N x i)) at he
  simpa only [congrFun hx i, Pi.zero_apply, map_zero] using he

end OMA.MittagLefflerDescent

theorem OMA.solution : type_of% @OMA.S_mo_103781.main := by
  intro R S _ _ _ _ M _ _ h ι N _ _
  exact OMA.MittagLefflerDescent.descent (h ι (fun i ↦ S ⊗[R] N i))
