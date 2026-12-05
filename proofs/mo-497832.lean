import OMAStatements.S_mo_497832
import Mathlib
open OMA.S_mo_497832
theorem OMA.solution : type_of% @OMA.S_mo_497832.main := by
  intro B G F _ _ T m n i b u x
  apply (chart T (B.res (face i) b) u).injective
  rw [Equiv.apply_symm_apply]
  change T.c ((face i).comp u) b • x = T.c u (B.res (face i) b) • _
  rw [T.compc, mul_smul, T.fc]
  split <;> simp_all [T.gc]
