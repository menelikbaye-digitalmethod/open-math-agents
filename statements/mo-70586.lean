import Mathlib

/-!
# Stirling's formula

The question estimates sums over partitions with Stirling's formula. Formalized here: Stirling's
formula in the form `n! / (√(2n) (n/e)ⁿ) → √π`, the limit of Mathlib's Stirling sequence.

Source: https://mathoverflow.net/questions/70586
-/

namespace OMA.S_mo_70586

theorem main : Filter.Tendsto Stirling.stirlingSeq Filter.atTop (nhds (Real.sqrt Real.pi)) := by
  sorry

end OMA.S_mo_70586
