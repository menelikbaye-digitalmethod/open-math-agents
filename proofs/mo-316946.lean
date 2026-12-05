import OMAStatements.S_mo_316946
import Mathlib

open scoped InnerProductSpace ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_316946.main := by
  intro H _ _ _ T k mu hmu
  obtain ⟨lam, ⟨f, hf, h⟩, rfl⟩ := hmu
  refine ⟨f, hf, fun j r => ?_⟩
  have h2 : ⟪f r, ContinuousLinearMap.adjoint T (f j)⟫_ℂ = conj ⟪f j, T (f r)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  rw [ContinuousLinearMap.add_apply, inner_add_right, h2, h j r, h r j]
  by_cases hjr : j = r
  · subst hjr
    simp
  · have hrj : r ≠ j := Ne.symm hjr
    simp [hjr, hrj]
