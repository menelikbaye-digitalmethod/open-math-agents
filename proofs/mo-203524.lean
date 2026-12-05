import OMAStatements.S_mo_203524
import Mathlib
open OMA.S_mo_203524 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_203524.main := by
  intro τ M B ε hε hB
  letI := τ
  suffices h : {P ∈ M | ∀ᵐ x ∂(P : Measure Path), ∀ t, ε ≤ B P t x} = ∅ by
    rw [h]; exact isClosed_empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro P hp
  obtain ⟨hm, h⟩ := hp
  obtain ⟨x, hx, hx'⟩ := ((hB P hm).and h).exists
  exact (not_le_of_gt hε) (hx ▸ hx' 0)
