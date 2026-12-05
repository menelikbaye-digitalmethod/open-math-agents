import OMAStatements.S_mo_286057
import Mathlib

-- Credit: https://mathoverflow.net/questions/286057
-- The hypothesis "every vertex has a neighbour" is unsatisfiable at n = 1,
-- since a simple graph on `Fin 1` has no edges. So the statement holds vacuously.

theorem OMA.solution : type_of% @OMA.S_mo_286057.main := by
  intro ε _ _ Γ w hΓ
  exfalso
  obtain ⟨u, hu⟩ := hΓ 1 0
  exact (Γ 1).ne_of_adj hu (Subsingleton.elim _ _)
