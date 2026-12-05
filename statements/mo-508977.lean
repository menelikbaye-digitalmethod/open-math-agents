import Mathlib

/-!
# The defining equation of the golden ratio

The question projects the `D₅` root system into `ℝ³` with a matrix whose entries involve the golden
ratio `φ`. Formalized here: the relation that makes such projections close up: `φ² = φ + 1` for
`φ = (1 + √5)/2`.

Source: https://mathoverflow.net/questions/508977
-/

namespace OMA.S_mo_508977

theorem main : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  sorry

end OMA.S_mo_508977
