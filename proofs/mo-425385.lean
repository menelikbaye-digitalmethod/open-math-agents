import OMAStatements.S_mo_425385
import Mathlib
open OMA.S_mo_425385
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem OMA.solution : type_of% @OMA.S_mo_425385.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Metric
    decide +kernel
  · unfold Metric
    decide +kernel
  · have hc : ∀ k, Fintype.card {x : A // qA x = k} = Fintype.card {x : B // qB x = k} := by decide +kernel
    let f := fun k => Fintype.equivOfCardEq (hc k)
    let e := (Equiv.sigmaFiberEquiv qA).symm.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv qB))
    exact ⟨e, fun x => (f (qA x) ⟨x, rfl⟩).property⟩
  · rintro ⟨e, he⟩
    have h : ∀ x y : B, b qB x y ≠ 1 := by decide +kernel
    exact h _ _ (he (1,0,0) (0,1,0))
