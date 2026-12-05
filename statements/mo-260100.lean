import Mathlib

/-!
# The golden ratio is irrational

The question computes special values of the Heine `q`-continued fraction, which are expressed through the
golden ratio `φ = (1 + √5)/2`. Formalized here: the irrationality of that constant.

Source: https://mathoverflow.net/questions/260100
-/

namespace OMA.S_mo_260100

theorem main : Irrational ((1 + Real.sqrt 5) / 2) := by
  sorry

end OMA.S_mo_260100
