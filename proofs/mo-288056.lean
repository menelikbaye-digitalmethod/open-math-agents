import OMAStatements.S_mo_288056
import Mathlib

-- Problem: random up-walk on Young's lattice (MathOverflow 288056), landing probabilities n ≤ 4
-- Direct evaluation of the walk: every value is a finite rational computation.

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_288056.main := by
  decide +kernel
