import OMAStatements.S_oeis_a377727
import Mathlib

-- Note: the fixed statement defines `a` as a hard-coded lookup table, including the
-- values at 14, 15 and 16. This proof therefore only checks those table entries.
-- It does not establish the OEIS conjecture about primonumerophobic digit patterns.

theorem OMA.solution : type_of% @OMA.S_oeis_a377727.main := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl
