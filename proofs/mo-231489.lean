import OMAStatements.S_mo_231489
import Mathlib

open OMA.S_mo_231489

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231489.main) := by
  intro h
  let fiber : ℝ → TensorCylinder := fun t => WithLp.toLp 2 ((0 : AddCircle (1 : ℝ)), t)
  have hc : Continuous fiber := (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id)
  have hp : IsClosed (Set.Ioi (0 : ℝ)) := h.isClosed.preimage hc
  have he := hp.closure_eq
  rw [closure_Ioi] at he
  have hz : (0 : ℝ) ∈ Set.Ici 0 := by
    show (0 : ℝ) ≤ 0
    exact le_rfl
  rw [he] at hz
  exact (lt_irrefl 0) (show (0 : ℝ) < 0 from hz)
