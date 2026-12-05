import OMAStatements.S_mo_454906
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_454906.main := by
  intro Ω _ ℱ σ τ hσ hτ
  have h : MeasurableSet[hσ.measurableSpace] {ω | τ ω ≤ σ ω} :=
    hτ.measurableSet_stopping_time_le hσ
  have heq : {ω : Ω | σ ω < τ ω} = {ω : Ω | τ ω ≤ σ ω}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [heq]
  exact h.compl
