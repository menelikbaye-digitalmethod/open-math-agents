import OMAStatements.S_mo_511022
import Mathlib
open CategoryTheory
open scoped TensorProduct
open TensorProduct
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511022.main) := by
  intro h
  let e : GaussianInt ≃ₗ[ℤ] ℤ × ℤ := AddEquiv.toIntLinearEquiv {
    toFun := fun z => (z.re, z.im)
    invFun := fun p => ⟨p.1,p.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  letI : Module (ℤ × ℤ) ℤ := Module.compHom ℤ (RingHom.fst ℤ ℤ)
  obtain ⟨G, ⟨η⟩⟩ := h (ℤ × ℤ) GaussianInt ⟨fun X _ => TensorProduct.congr e (LinearEquiv.refl ℤ X), by
    intro X Y _ _ f t
    change TensorProduct.map e.toLinearMap (LinearMap.id : Y →ₗ[ℤ] Y) (TensorProduct.map LinearMap.id f t) = TensorProduct.map LinearMap.id f (TensorProduct.map e.toLinearMap (LinearMap.id : X →ₗ[ℤ] X) t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]⟩
  let M := ModuleCat.of (ℤ × ℤ) ℤ
  let q : ℤ ≃+ G.obj M := (η.symm.app M).addCommGroupIsoToAddEquiv
  letI := q.module GaussianInt
  let i : GaussianInt := ⟨0,1⟩
  have hi : i * i = -1 := by decide
  let n : ℤ := i • (1 : ℤ)
  have eq : i • n = n * n := by
    calc
      i • n = i • (n • (1 : ℤ)) := by simp
      _ = n • (i • (1 : ℤ)) := smul_comm _ _ _
      _ = n * n := by simp [n]
  have hh : i • n = -(1 : ℤ) := by change i • (i • (1 : ℤ)) = _; rw [← mul_smul, hi]; simp
  nlinarith [sq_nonneg n]
