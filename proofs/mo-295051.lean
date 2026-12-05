import OMAStatements.S_mo_295051
import Mathlib

open OMA.S_mo_295051
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_295051.main := by
  let r : ℂ →ₗ[ℤ] ℝ := Complex.reAddGroupHom.toIntLinearMap
  let f : TensorProduct ℤ ℂ ℂ →ₗ[ℤ] ℝ :=
    (TensorProduct.lift (LinearMap.mul ℤ ℝ)).comp (TensorProduct.map r r)
  have hf (a b : ℂ) : f (a ⊗ₜ[ℤ] b) = r a * r b := by
    change TensorProduct.lift (LinearMap.mul ℤ ℝ) (TensorProduct.map r r (a ⊗ₜ[ℤ] b)) = _
    rw [TensorProduct.map_tmul, TensorProduct.lift.tmul]
    <;> rfl
  have hr (n : ℤ) : r (lattice 1 n) = 0 := by
    simp [r, lattice, Complex.mul_re]
  have h₁ (x : TensorProduct ℤ ℤ ℂ) :
      f (TensorProduct.map (lattice 1) LinearMap.id x) = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hf, hr]
    | add a b ha hb => simp [ha, hb]
  have h₂ (x : TensorProduct ℤ ℂ ℤ) :
      f (TensorProduct.map LinearMap.id (lattice 1) x) = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hf, hr]
    | add a b ha hb => simp [ha, hb]
  rintro ⟨⟨x,y⟩, h⟩
  have hh := congrArg f h
  change f (TensorProduct.map (lattice 1) LinearMap.id x + -(TensorProduct.map LinearMap.id (lattice 1) y)) = f (1 ⊗ₜ[ℤ] 1) at hh
  simpa [h₁, h₂, hf, r] using hh
