import Mathlib

namespace OMA.S_mo_105906

/-- Finitely supported complex sequences with the subspace topology of all sequences. -/
def sequenceSpace : Submodule ℂ (ℤ → ℂ) where
  carrier := {v | (Function.support v).Finite}
  zero_mem' := by simp
  add_mem' := fun hx hy => (hx.union hy).subset (Function.support_add _ _)
  smul_mem' := by
    intro c v hv
    change (Function.support v).Finite at hv
    refine hv.subset ?_
    intro i hi
    change c * v i ≠ 0 at hi
    exact fun h => hi (by rw [h, mul_zero])

abbrev V := ↥sequenceSpace

/-- A continuous complex-linear automorphism without any eigenvalue, on an
infinite-dimensional locally convex space admitting no continuous complex norm. -/
theorem main :
    LocallyConvexSpace ℝ V ∧ ¬ Module.Finite ℂ V ∧
    (¬ ∃ F : V → ℝ, Continuous F ∧
      (∀ v : V, v ≠ 0 → 0 < F v) ∧
      ∀ (c : ℂ) (v : V), F (c • v) = ‖c‖ * F v) ∧
    ∃ A : V ≃L[ℂ] V, ∀ (z : ℂ) (v : V), A v = z • v → v = 0 := by
  sorry

end OMA.S_mo_105906
