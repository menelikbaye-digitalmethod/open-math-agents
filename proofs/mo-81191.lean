import OMAStatements.S_mo_81191
import Mathlib
open OMA.S_mo_81191
private noncomputable def ev (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] : Forms K V ≃ₗ[K] K := by
  let b := Module.finBasis K V
  exact { toFun := fun w => w b, invFun := fun c => c • b.det, left_inv := fun w => (AlternatingMap.eq_smul_basis_det b w).symm, right_inv := fun c => by simp [b.det_self], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private theorem pull {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (w : Forms K V) (f : V →ₗ[K] V) : w.compLinearMap f = LinearMap.det f • w := by
  let b := Module.finBasis K V
  conv_lhs => rw [AlternatingMap.eq_smul_basis_det b w]
  conv_rhs => rw [AlternatingMap.eq_smul_basis_det b w]
  ext v
  change w b * b.det (f ∘ v) = LinearMap.det f * (w b * b.det v)
  rw [b.det_comp]
  ring
theorem OMA.solution : type_of% @OMA.S_mo_81191.main := by
  intro K _ V _ _ _
  constructor
  · rw [((ev K (V 0)).arrowCongr (ev K (V 1))).finrank_eq, Module.finrank_linearMap]
    simp
  · intro f h L ω
    rw [pull ω (f 0), pull, map_smul, smul_smul, LinearEquiv.det_coe_symm, berezinian, div_eq_mul_inv, mul_comm]
    rfl
