import OMAStatements.S_mo_86546
import Mathlib

-- Problem: 2-residue generating function for partitions (MathOverflow 86546), a + b ≤ 12
-- Finite check: both sides are computed for all a, b < 13 with a + b ≤ 12.

namespace OMA.P86546

open OMA.S_mo_86546

set_option maxRecDepth 100000 in
theorem check : ∀ a < 13, ∀ b < 13, a + b ≤ 12 →
    ((((partitions (a + b)).filter (fun t => cRes 0 t = a ∧ cRes 1 t = b)).map a0).sum : ℤ)
      = rhsCoeff a b := by
  unfold rhsCoeff
  decide +kernel

end OMA.P86546

open OMA.S_mo_86546 OMA.P86546 in
theorem OMA.solution : type_of% @OMA.S_mo_86546.main := by
  intro a b h
  exact check a (by omega) b (by omega) h
