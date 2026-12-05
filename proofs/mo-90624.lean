import OMAStatements.S_mo_90624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_90624.main := by
  intro D _ ι R L h hclosed x hx
  rcases hx with ⟨n, hn, a, ha, heq⟩
  rw [← h, Subring.mem_iInf]
  intro i
  apply hclosed i x
  refine ⟨n, hn, a, ?_, heq⟩
  intro k
  have hk := ha k
  rw [← h, Subring.mem_iInf] at hk
  exact hk i
