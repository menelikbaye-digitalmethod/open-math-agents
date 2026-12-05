import OMAStatements.S_mo_365623

-- Original counterexample by @cclyles; the interior index set at i = 1 is empty.
open OMA.S_mo_365623

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365623.main) := by
  intro h
  simpa [AdmitsOne, signedSum] using h 1 (by decide)
