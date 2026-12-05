import OMAStatements.S_mo_110025
import Mathlib

-- Problem: MO 110025, an isometric automorphism of c₀ that is not a permutation of coordinates.
-- Upstream: formal-conjectures statements/mo-110025.lean:0 (declaration OMA.S_mo_110025.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Take `T = -id`, a linear isometric automorphism. If `-f(n) = f(σ n)` for all `f` and `n`,
then for the unit vector `e₀` and `n = σ⁻¹ 0` we get `-e₀(σ⁻¹ 0) = e₀(0) = 1`, impossible since
`e₀(σ⁻¹ 0) ∈ {0, 1}`. -/


open OMA.S_mo_110025 Filter Topology

def e0 : ZeroAtInftyContinuousMap ℕ ℝ where
  toFun := fun n => if n = 0 then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Nat.pos_iff_ne_zero.mp hn]

theorem e0_apply (n : ℕ) : e0 n = if n = 0 then 1 else 0 := rfl

theorem solve : ∃ T : ZeroAtInftyContinuousMap ℕ ℝ ≃ₗᵢ[ℝ] ZeroAtInftyContinuousMap ℕ ℝ,
    ¬ ∃ σ : Equiv.Perm ℕ, ∀ (f : ZeroAtInftyContinuousMap ℕ ℝ) (n : ℕ), T f n = f (σ n) := by
  refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
  rintro ⟨σ, h⟩
  have h1 := h e0 (σ.symm 0)
  rw [Equiv.apply_symm_apply] at h1
  have h2 : (LinearIsometryEquiv.neg ℝ) e0 (σ.symm 0) = -(e0 (σ.symm 0)) := rfl
  have h3 : e0 0 = 1 := rfl
  rw [h2, h3, e0_apply] at h1
  split_ifs at h1 <;> norm_num at h1


theorem OMA.solution : type_of% @OMA.S_mo_110025.main := solve
